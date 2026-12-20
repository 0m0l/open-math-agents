import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H3_R1
import Mathlib
open Bool renaming and_eq_true → 𝒥,or_eq_true → 𝓆
open Finset renaming range → 𝒢,Ico → 𝒨,mul_sum → 𝒬,sum_congr → 𝒱,sum_Ico_consecutive → 𝒴,sum_le_sum → 𝓀,mem_Ico → 𝓅,sum_singleton → 𝓑,sum_range_succ' → 𝓒,sum_add_distrib → 𝓓,sum_Ico_succ_top → 𝓔,range_eq_Ico → 𝓖
open Int renaming ofNat → 𝒜,negSucc → 𝒝,ediv_mul_le → 𝒪,toNat_of_nonneg → 𝒭
open List renaming all_eq_true → 𝒤,length_cons → 𝒦,range → 𝒩,mem_cons_of_mem → 𝒼,mem_append_left → 𝒽,mem_cons_self → 𝓁,not_mem_nil → 𝓃,mem_flatMap → 𝓄,replicate → 𝓇,mem_range → 𝓈,mem_cons → 𝓍,sum_cons → 𝓥,mem_map → 𝓦,mem_append_right → 𝓧,length_nil → 𝓨,getLastD_cons → 𝓩
open MeasureTheory renaming volume → 𝒡
open Nat renaming succ_le_of_lt → 𝒲,not_lt_zero → 𝒵,cast_nonneg → 𝒶,lt_floor_add_one → 𝒿,cast_ofNat → 𝓌,cast_zero → 𝓎,floor_le → 𝓏,zero_le → 𝓐
open Option renaming bind_eq_some_iff → 𝒸,bind_eq_bind → 𝒻,pure_def → 𝓂
open Option.some renaming injEq → 𝒺
open Real renaming cos → 𝒞,sin → 𝒠,sqrt → 𝒣,cos_le_one → 𝒧,mul_self_sqrt → 𝒯,sqrt_le_sqrt → 𝒰,sqrt_pos → 𝒹,sin_zero → 𝓉,cos_zero → 𝓊,sqrt_le_left → 𝓗,sin_sq_add_cos_sq → 𝓘,sin_bound → 𝓙,sin_add → 𝓚,le_sqrt → 𝓛,cos_two_mul → 𝓜,cos_neg → 𝓠,cos_add → 𝓡,abs_sin_le_one → 𝓢,abs_cos_le_one → 𝓣
open Set renaming mem_Ici → 𝒳,uIcc_of_le → 𝒷,uIcc → 𝒾


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H1 (Huber band B, 31 / 50 ≤ a ≤ 2129 / 3000) ⇐ 2 a-ranges (FALLBACK split, 2 subcells per leaf; wDG run 14, draft, scratch only) -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 31 / 50 ≤ a → a ≤ 3989 / 6000 →
    let g : ℝ → ℝ := fun t =>
      (𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * 𝒞 (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 3989 / 6000 ≤ a → a ≤ 2129 / 3000 →
    let g : ℝ → ℝ := fun t =>
      (𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * 𝒞 (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 m hm a hlo hhi
  rcases le_total a (3989 / 6000) with ha | ha
  · exact h1 m hm a hlo ha
  exact h2 m hm a ha hhi

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H1_R1



/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H1.R1.H1 — the Huber lemma on a ∈ [31 / 50, 3989 / 6000] (R1 data, wDB run 15), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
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
  (𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

/-- `F(t) = (1 − (m/(m+1)) t) g(t)²` -/
noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

/-- cosine form of Lemma C at one `(m, a, ξ)` -/
def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * 𝒞 (ξ * t)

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
  have h : (fun t => Fprof m a t * 𝒞 (-ξ * t)) = (fun t => Fprof m a t * 𝒞 (ξ * t)) := by
    funext t; rw [neg_mul, 𝓠]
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
  have hU1 : 𝒣 (a ^ 2 + s ^ 2) ≤ 𝒣 (a ^ 2 + u ^ 2) := 𝒰 (by linarith)
  have hU2 : 𝒣 (a ^ 2 + u ^ 2) ≤ 𝒣 (1 + a ^ 2) := 𝒰 (by linarith)
  have hUu : 0 ≤ 𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + u ^ 2) := by linarith
  have hUle : 𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + u ^ 2) ≤ 𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + s ^ 2) := by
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
  have h := 𝒪 p (ne_of_gt D_posZ)
  have h' : ((p / D : ℤ) : ℝ) * (D : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ D_pos (pow_pos D_pos 2)]
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma le_cd (p : ℤ) : (p : ℝ) / (D : ℝ) ^ 2 ≤ vz (cd p) := by
  unfold vz cd
  have h := 𝒪 (-p) (ne_of_gt D_posZ)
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
  have h := 𝒪 P (ne_of_gt hq)
  have h' : ((P / q : ℤ) : ℝ) * (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ D_pos (mul_pos hq' D_pos)]
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma le_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (-((-P) / q)) := by
  unfold vz
  have h := 𝒪 (-P) (ne_of_gt hq)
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

lemma mem_sqrt {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.sqrt = some J) : J.mem (𝒣 x) := by
  unfold Iz.sqrt at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hDp := D_pos
  have hD : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast 𝒭 D_posZ.le
  have hlo : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast 𝒭 hc
  have hlo0 : (0 : ℝ) ≤ I.lo := by exact_mod_cast hc
  have hx0 : 0 ≤ x := le_trans (div_nonneg hlo0 hDp.le) h1
  have hhi0 : 0 ≤ I.hi := by
    by_contra hh
    push_neg at hh
    have : vz I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) hDp
    linarith
  have hhi : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by exact_mod_cast 𝒭 hhi0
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
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (𝒶 _) hDp.le
    rw [𝓛 hr0 hx0, div_pow, div_le_iff₀ (pow_pos hDp 2)]
    nlinarith
  · set r := sqHi (I.hi.toNat * D.toNat)
    have hs : ((I.hi.toNat * D.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast isqrt_any_hi _
    push_cast at hs
    rw [hhi, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (𝒶 _) hDp.le
    rw [𝓗 hr0, div_pow, le_div_iff₀ (pow_pos hDp 2)]
    nlinarith

/-! ## The profile, its closed-form derivatives, and the IBP identity -/

noncomputable def Rr (a t : ℝ) : ℝ := 𝒣 (a * a + t * t)
noncomputable def cc (a : ℝ) : ℝ := 𝒣 (1 + a * a)
noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  𝒹.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])
lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t := 𝒯 (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))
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
  have hs : 𝒣 (a * a + t * t) ≠ 0 := (𝒹.2 hu).ne'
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
    ξ ^ 2 * ∫ t in (0:ℝ)..1, f t * 𝒞 (ξ * t) = -(f1 0) - ∫ t in (0:ℝ)..1, f2 t * 𝒞 (ξ * t) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => 𝒞 (ξ * t)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t => f t * 𝒞 (ξ * t)) 𝒡 0 1 :=
    (hcf.mul hcc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f2 t * 𝒞 (ξ * t) / ξ ^ 2) 𝒡 0 1 :=
    ((hc2.mul hcc).div_const _).intervalIntegrable 0 1
  have hG : ∀ t ∈ 𝒾 (0:ℝ) 1, HasDerivAt
      (fun t => f t * 𝒠 (ξ * t) / ξ + f1 t * 𝒞 (ξ * t) / ξ ^ 2)
      (f t * 𝒞 (ξ * t) + f2 t * 𝒞 (ξ * t) / ξ ^ 2) t := by
    intro t _
    have hs : HasDerivAt (fun t => 𝒠 (ξ * t)) (𝒞 (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => 𝒞 (ξ * t)) (-𝒠 (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).fun_mul hs).div_const ξ).fun_add (((hf1 t).fun_mul hc).div_const (ξ ^ 2))
    refine h.congr_deriv ?_
    field_simp <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hFTC
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, 𝓉, 𝓊,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * 𝒞 (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * 𝒞 (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

/-- `ξ² ∫₀¹ F cos ξt = ∫₀¹ F'' (1 − cos ξt)` for the profile -/
lemma ibp_main {a : ℝ} (ha : 0 < a) (e b : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * 𝒞 (ξ * t)
      = ∫ t in (0:ℝ)..1, F2f a e b t * (1 - 𝒞 (ξ * t)) := by
  rw [ibp_cos2 (fun t => FFf a e b t) (fun t => F1f a e b t) (fun t => F2f a e b t) hξ
    (hd_F ha e b) (hd_F1 ha e b) (cont_F2 ha e b) (FF_one a e b) (F1_one a e b)]
  have hc2 := cont_F2 ha e b
  have hcc : Continuous (fun t : ℝ => 𝒞 (ξ * t)) := by fun_prop
  have hftc : ∫ t in (0:ℝ)..1, F2f a e b t = F1f a e b 1 - F1f a e b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_F1 ha e b t) (hc2.intervalIntegrable 0 1)
  have hi1 : IntervalIntegrable (fun t => F2f a e b t) 𝒡 0 1 := hc2.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => F2f a e b t * 𝒞 (ξ * t)) 𝒡 0 1 :=
    (hc2.mul hcc).intervalIntegrable 0 1
  have e2 : ∫ t in (0:ℝ)..1, F2f a e b t * (1 - 𝒞 (ξ * t))
      = (∫ t in (0:ℝ)..1, F2f a e b t) - ∫ t in (0:ℝ)..1, F2f a e b t * 𝒞 (ξ * t) := by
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
      have h := h1 (𝒳.2 le_rfl) (𝒳.2 hy'.le) hy'.le
      simp only [sub_self, mul_zero, add_zero] at h
      exact h
  have h := h2 (𝒳.2 le_rfl) (𝒳.2 hd) hd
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
    |𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t)| ≤ t ^ 2 * d ^ 2 / 2 := by
  have hf : ∀ y, HasDerivAt (fun y => 𝒞 ((x + y) * t)) (-(t * 𝒠 ((x + y) * t))) y := by
    intro y
    have := (((hasDerivAt_id y).const_add x).mul_const t).cos
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hf' : ∀ y, HasDerivAt (fun y => -(t * 𝒠 ((x + y) * t))) (-(t ^ 2 * 𝒞 ((x + y) * t))) y := by
    intro y
    have := ((((hasDerivAt_id y).const_add x).mul_const t).sin.const_mul t).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hM : ∀ y, |-(t ^ 2 * 𝒞 ((x + y) * t))| ≤ t ^ 2 := by
    intro y
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (𝓣 _)
  have h := taylor2_abs hf hf' hM d
  simp only [add_zero] at h
  have e : 𝒞 ((x + d) * t) - 𝒞 (x * t) - d * -(t * 𝒠 (x * t))
      = 𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t) := by ring
  rw [e] at h
  exact h

/-! ## Soundness of the `F''` enclosure and of the piecewise lower bounds -/

lemma nn_eq {a : ℝ} (ha : 0 < a) (t : ℝ) : (1 - t * t) * (cc a + Rr a t)⁻¹ = nnf a t := by
  have hc : 0 < cc a := 𝒹.2 (by nlinarith [mul_self_nonneg a])
  have hR := Rr_pos ha t
  have hcs : cc a * cc a = 1 + a * a := 𝒯 (by nlinarith [mul_self_nonneg a])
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
  simp only [𝒻, 𝒸, 𝓂, 𝒺] at h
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
  simp only [𝓌] at h1 h2 ⊢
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
    simp only [losOK, 𝒥] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒦]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-! ## Trigonometric enclosures: rotations -/

lemma mem_zero : (Iz.pt 0).mem 0 := by simpa [vz] using mem_pt 0

lemma rot_sound {C S c s : Iz} {α β : ℝ} (hC : C.mem (𝒞 α)) (hS : S.mem (𝒠 α))
    (hc : c.mem (𝒞 β)) (hs : s.mem (𝒠 β)) :
    (rot C S c s).1.mem (𝒞 (α + β)) ∧ (rot C S c s).2.mem (𝒠 (α + β)) := by
  rw [𝓡, 𝓚]
  exact ⟨mem_sub (mem_mul hC hc) (mem_mul hS hs), mem_add (mem_mul hS hc) (mem_mul hC hs)⟩

lemma zpow_sound {c s : Iz} {θ : ℝ} (hc : c.mem (𝒞 θ)) (hs : s.mem (𝒠 θ)) :
    ∀ k : ℕ, (zpow c s k).1.mem (𝒞 (k * θ)) ∧ (zpow c s k).2.mem (𝒠 (k * θ))
  | 0 => by
    simp only [zpow, 𝓎, zero_mul, 𝓊, 𝓉]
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
  | j, r :: rs => r.1.mem (𝒞 (x * ((j : ℝ) / N))) ∧ r.2.mem (𝒠 (x * ((j : ℝ) / N))) ∧
      rowGood x N (j + 1) rs

lemma rowAux_sound {c s : Iz} {x : ℝ} {N : ℕ} (hc : c.mem (𝒞 (x / N))) (hs : s.mem (𝒠 (x / N))) :
    ∀ (k j : ℕ) (C S : Iz), C.mem (𝒞 (x * ((j : ℝ) / N))) → S.mem (𝒠 (x * ((j : ℝ) / N))) →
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
    (accT j ds row).1.mem (sumZ (fun k => 𝒠 (x * ((k : ℝ) / N))) j ds) ∧
    (accT j ds row).2.mem (sumZ (fun k => (k : ℝ) * 𝒞 (x * ((k : ℝ) / N))) j ds)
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
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - 𝒞 (ξ * t))) + wsum ξ N (i + 1) ls

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} t sin ξt` -/
noncomputable def usum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * 𝒠 (ξ * t)) + usum ξ N (i + 1) ls

/-- `Σ_i |vz(l_i)| (t_{i+1}³ − t_i³)/3` -/
noncomputable def lsum (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => |vz l| * (((((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3) / 3) + lsum N (i + 1) ls

lemma w_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, (1 - 𝒞 (x * t)) = (t1 - t0) - (𝒠 (x * t1) - 𝒠 (x * t0)) / x := by
  have hd : ∀ t ∈ 𝒾 t0 t1, HasDerivAt (fun t => t - 𝒠 (x * t) / x) (1 - 𝒞 (x * t)) t := by
    intro t _
    have h := ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).const_mul x).sin).div_const x))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma u_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, t * 𝒠 (x * t) =
      -(t1 * 𝒞 (x * t1) - t0 * 𝒞 (x * t0)) / x + (𝒠 (x * t1) - 𝒠 (x * t0)) / x ^ 2 := by
  have hd : ∀ t ∈ 𝒾 t0 t1, HasDerivAt (fun t => -(t * 𝒞 (x * t)) / x + 𝒠 (x * t) / x ^ 2)
      (t * 𝒠 (x * t)) t := by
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
    |(∫ t in t0..t1, (1 - 𝒞 ((x + d) * t))) - ((∫ t in t0..t1, (1 - 𝒞 (x * t))) +
        d * ∫ t in t0..t1, t * 𝒠 (x * t))| ≤ d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
  have c1 : Continuous (fun t : ℝ => 1 - 𝒞 ((x + d) * t)) := by fun_prop
  have c2 : Continuous (fun t : ℝ => 1 - 𝒞 (x * t)) := by fun_prop
  have c3 : Continuous (fun t : ℝ => t * 𝒠 (x * t)) := by fun_prop
  have i1 : IntervalIntegrable (fun t : ℝ => 1 - 𝒞 ((x + d) * t)) 𝒡 t0 t1 :=
    c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 1 - 𝒞 (x * t)) 𝒡 t0 t1 := c2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => d * (t * 𝒠 (x * t))) 𝒡 t0 t1 :=
    (c3.const_mul d).intervalIntegrable _ _
  have i23 : IntervalIntegrable (fun t : ℝ => (1 - 𝒞 (x * t)) + d * (t * 𝒠 (x * t)))
      𝒡 t0 t1 := ((c2.add (c3.const_mul d))).intervalIntegrable _ _
  have hf : (fun t : ℝ => -(𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t))) =
      (fun t : ℝ => (1 - 𝒞 ((x + d) * t)) - ((1 - 𝒞 (x * t)) + d * (t * 𝒠 (x * t)))) := by
    funext t; ring
  have hsub := intervalIntegral.integral_sub i1 i23
  have hadd := intervalIntegral.integral_add i2 i3
  have hcm : ∫ t in t0..t1, d * (t * 𝒠 (x * t)) = d * ∫ t in t0..t1, t * 𝒠 (x * t) :=
    intervalIntegral.integral_const_mul _ _
  have e : (∫ t in t0..t1, (1 - 𝒞 ((x + d) * t))) - ((∫ t in t0..t1, (1 - 𝒞 (x * t))) +
        d * ∫ t in t0..t1, t * 𝒠 (x * t)) =
      ∫ t in t0..t1, -(𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t)) := by
    rw [hf, hsub, hadd, hcm]
  rw [e]
  have hcs : Continuous (fun t : ℝ => -(𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t))) := by
    fun_prop
  calc |∫ t in t0..t1, -(𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t))|
      ≤ ∫ t in t0..t1, |-(𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t))| :=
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
    set W1 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - 𝒞 ((x + d) * t))
    set W0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - 𝒞 (x * t))
    set U0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * 𝒠 (x * t)
    set E0 := (((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3
    have key : vz l * (W0 + d * U0) - |vz l| * (d ^ 2 / 2 * (E0 / 3)) ≤ vz l * W1 := by
      have h1 : |vz l * (W1 - (W0 + d * U0))| ≤ |vz l| * (d ^ 2 / 2 * (E0 / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le (vz l * (W1 - (W0 + d * U0)))
      nlinarith [h1, h2]
    nlinarith [key, ih]

/-- QUADRATURE: piecewise lower bounds give a lower bound of `∫ f (1 − cos ξt)` -/
lemma quad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) : ∀ (ls : List ℤ) (i : ℕ), i + ls.length = 64 →
    losBound f 64 i ls → wsum ξ 64 i ls ≤ ∫ t in ((i : ℝ) / 64)..1, f t * (1 - 𝒞 (ξ * t))
  | [], i, hl, _ => by
    simp only [𝓨, add_zero] at hl
    subst hl
    simp [wsum]
  | l :: ls, i, hl, hb => by
    obtain ⟨hb1, hb2⟩ := hb
    simp only [𝒦] at hl
    have ih := quad f hf ξ ls (i + 1) (by omega) hb2
    simp only [wsum]
    have hc : Continuous (fun t => f t * (1 - 𝒞 (ξ * t))) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((i : ℝ) + 1) / 64))
      (hc.intervalIntegrable _ _)]
    have e : ((i + 1 : ℕ) : ℝ) / 64 = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e] at ih
    have h01 : (i : ℝ) / 64 ≤ ((i : ℝ) + 1) / 64 := by linarith
    have hp : vz l * (∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - 𝒞 (ξ * t))) ≤
        ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), f t * (1 - 𝒞 (ξ * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      have h1 : 0 ≤ 1 - 𝒞 (ξ * t) := by linarith [𝒧 (ξ * t)]
      have h2 := hb1 t (by simpa using ht)
      exact mul_le_mul_of_nonneg_right h2 h1
    linarith

/-! ## Closed forms of the sums in terms of the kernel accumulations -/

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => 𝒠 (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma usum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    usum x 64 i ls = -(sumW (fun k => (k : ℝ) / 64 * 𝒞 (x * ((k : ℝ) / 64))) i ls) / x +
      sumW (fun k => 𝒠 (x * ((k : ℝ) / 64))) i ls / x ^ 2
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
  | l :: l' :: ls => by simp only [diffs, 𝒦, diffs_length (l' :: ls)]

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
    (hhi : y - y ^ 3 / 6 + y ^ 5 / 100 ≤ hi) : lo ≤ 𝒠 y ∧ 𝒠 y ≤ hi := by
  have h := 𝓙 (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  rw [abs_le, abs_of_pos hy0] at h
  constructor <;> linarith [h.1, h.2]

lemma cos_enc (y lo hi slo shi : ℝ) (hs : slo ≤ 𝒠 (y / 2) ∧ 𝒠 (y / 2) ≤ shi) (hslo : 0 ≤ slo)
    (hlo : lo ≤ 1 - 2 * shi ^ 2) (hhi : 1 - 2 * slo ^ 2 ≤ hi) : lo ≤ 𝒞 y ∧ 𝒞 y ≤ hi := by
  have hc : 𝒞 y = 1 - 2 * 𝒠 (y / 2) ^ 2 := by
    have h1 := 𝓜 (y / 2)
    have h2 := 𝓘 (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h1
    linarith
  rw [hc]
  have hs0 : 0 ≤ 𝒠 (y / 2) := le_trans hslo hs.1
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
      have hi : (0 : ℤ) ≤ i := 𝒶 i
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
  2 * min (lo1.getD j 0) (-M) :: 𝓇 (N - 1 - j) (-2 * M)

/-- one centre, one cell: all splits `k = 0..N−KS` and the scaled last pieces -/
def cellCentreOK (N KS : ℕ) (lo1 lo2 : List ℤ) (zs : List (ℤ × ℤ)) (Ms : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  let pre := prefWU lo1 wu 0 (Iz.pt 0, Iz.pt 0, 0)
  (match zs with
   | z0 :: _ => splitsOK N (N - KS + 1) pre (sufWU lo2 wu 0) z0 zs
   | [] => false) &&
  (𝒩 KS).all (fun r =>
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
  lo1.take j ++ (min (lo1.getD j 0) (-M) :: 𝓇 (N - 1 - j) (-M))

def tailOK (N KS G : ℕ) (cl : BCell) : Bool :=
  (𝒩 (N - KS + 1)).all (fun k =>
    tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).1 && tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).2) &&
  (𝒩 KS).all (fun r =>
    decide (0 < (6 + (G : ℤ)) * (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).sum
      - 2 * (N : ℤ) * (tvL (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0))
        + |(sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).getLastD 0|)))

/-- per-cell checks: the three enclosure lists, the `M`'s, the tails -/
def bcellPre (N KS G : ℕ) (cl : BCell) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (𝒩 KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) && tailOK N KS G cl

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
  simp only [𝒻, 𝒸, 𝓂, 𝒺,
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
    simp only [los1OK, 𝒥] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒦]; omega, ?_, hb'⟩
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
    simp only [zsOK, 𝒥] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒦]; omega, ?_, hb'⟩
    cases hJ : gIv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, 𝒥, decide_eq_true_eq] at h1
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
      try simp only [𝓌]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

/-! ## Soundness, part 2 (wDG run 12, DRAFT — not compiled yet): prefix quadrature and the `t_z`-split lower bound -/

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - 𝒞 (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [𝒧 (ξ * t)])

/-! ## Soundness, part 3 (wDG run 12, DRAFT): real-coefficient sums over the 64 pieces — ξ-step and Abel/total-variation tail
(design-independent: whatever the kernel layout, a configuration is a real coefficient vector `c` on the pieces) -/

/-- `w_i(ξ) = ∫_{i/64}^{(i+1)/64} (1 − cos ξt)` -/
noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - 𝒞 (ξ * t))
/-- `u_i(ξ) = ∫_{i/64}^{(i+1)/64} t sin ξt` -/
noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * 𝒠 (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (𝒠 (ξ * (((i : ℝ) + 1) / 64)) - 𝒠 (ξ * ((i : ℝ) / 64))) / ξ := by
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
    ξ ^ 2 * ∫ t in a..b, f t * 𝒞 (ξ * t) =
      (ξ * f b * 𝒠 (ξ * b) + f1 b * (𝒞 (ξ * b) - 1)) - (ξ * f a * 𝒠 (ξ * a) + f1 a * (𝒞 (ξ * a) - 1))
        + ∫ t in a..b, f2 t * (1 - 𝒞 (ξ * t)) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => 𝒞 (ξ * t)) := by fun_prop
  -- antiderivative of  ξ² f cos − f2 (1 − cos)  is  ξ f sin + f1 (cos − 1)
  have hG : ∀ t ∈ 𝒾 a b, HasDerivAt (fun t => ξ * f t * 𝒠 (ξ * t) + f1 t * (𝒞 (ξ * t) - 1))
      (ξ ^ 2 * (f t * 𝒞 (ξ * t)) - f2 t * (1 - 𝒞 (ξ * t))) t := by
    intro t _
    have hs : HasDerivAt (fun t => 𝒠 (ξ * t)) (𝒞 (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => 𝒞 (ξ * t)) (-𝒠 (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).const_mul ξ).fun_mul hs).fun_add ((hf1 t).fun_mul (hc.sub_const 1))
    refine h.congr_deriv ?_
    try simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun t => ξ ^ 2 * (f t * 𝒞 (ξ * t)) - f2 t * (1 - 𝒞 (ξ * t)))
      𝒡 a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have i1 : IntervalIntegrable (fun t => ξ ^ 2 * (f t * 𝒞 (ξ * t))) 𝒡 a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun t => f2 t * (1 - 𝒞 (ξ * t))) 𝒡 a b := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hF
  linarith

/-- the Huber profile -/
noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

/-- S1: two IBPs on `[0,T]` and `[T,1]` -/
theorem huber_I (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (b z T ξ : ℝ) (hξ : ξ ≠ 0) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hgT : g T = z)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t) (hge : ∀ t ∈ Set.Icc T 1, g t ≤ z) (hg1z : g 1 = 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * 𝒞 (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - 𝒞 (ξ * t))) +
        ∫ t in T..1, ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) * (1 - 𝒞 (ξ * t)) := by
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
  have hcF : Continuous (fun t => (1 - b * t) * hub z (g t) * 𝒞 (ξ * t)) := by
    simp only [hhub]
    fun_prop
  have split : (∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * 𝒞 (ξ * t)) =
      (∫ t in (0 : ℝ)..T, F1 t * 𝒞 (ξ * t)) + ∫ t in T..1, F2 t * 𝒞 (ξ * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcF.intervalIntegrable 0 T) (hcF.intervalIntegrable T 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [𝒷 hT0] at ht
      have hz := hle t ht
      simp only [hF1, hub]
      split_ifs with h
      · have : g t = z := le_antisymm h hz
        rw [this]; ring
      · ring
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [𝒷 hT1] at ht
      have hz := hge t ht
      simp only [hF2, hub, if_pos hz]
  -- boundary terms
  have m0 : F1 T = F2 T := by simp only [hF1, hF2, hgT]; ring
  have m1 : (-b * (z * g T - z ^ 2 / 2) + (1 - b * T) * (z * g1 T)) = (-b * (g T ^ 2 / 2) + (1 - b * T) * (g T * g1 T)) := by
    rw [hgT]; ring
  have e1 : F2 1 = 0 := by simp only [hF2, hg1z]; ring
  have e1' : (-b * (g 1 ^ 2 / 2) + (1 - b * 1) * (g 1 * g1 1)) = 0 := by rw [hg1z]; ring
  rw [split, mul_add, I1, I2]
  have hz_int : (∫ t in (0 : ℝ)..T, z * ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - 𝒞 (ξ * t))) =
      z * ∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - 𝒞 (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [hz_int]
  have s0 : 𝒠 (ξ * 0) = 0 := by simp
  have c0 : 𝒞 (ξ * 0) - 1 = 0 := by simp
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
  (𝒩 KS).map (fun r => (sclC2 N (N - KS + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0))

/-- per-cell checks: enclosures, `M`'s, block coverage, the data vectors are the expected ones, every tail -/
def bcell2Pre (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (𝒩 KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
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
      C0.mem (𝒞 (x * ((i : ℝ) / 64))) → S0.mem (𝒠 (x * ((i : ℝ) / 64))) →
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
    · have hC1' : C1.mem (𝒞 (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hC1
      have hS1' : S1.mem (𝒠 (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hS1
      exact wuRow_sound hx hix hix2 rs (i + 1) C1 S1 hC1' hS1' hrest

lemma wuRow_length (ix ix2 : Iz) : ∀ (row : List (Iz × Iz)) (i : ℕ) (C0 S0 : Iz),
    (wuRow 64 ix ix2 i (C0, S0) row).length = row.length
  | [], _, _, _ => rfl
  | (C1, S1) :: rs, i, C0, S0 => by
    simp only [wuRow, 𝒦, wuRow_length ix ix2 rs (i + 1) C1 S1]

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
  | l :: ls => by rw [𝓥, ← sumL_eq ls]; rfl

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
    have e : (l :: l' :: ls).getLastD 0 = (l' :: ls).getLastD 0 := by simp [𝓩]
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
    rw [wsum_closed ξ hξ0.ne' c 0, abel0 (fun j : ℕ => 𝒠 (ξ * ((j : ℝ) / 64))) (by simp) c]
    have hab := sumZ_abs (fun j : ℕ => 𝒠 (ξ * ((j : ℝ) / 64))) (fun j => 𝓢 _) (diffs c) 1
    have h1 : sumZ (fun j : ℕ => 𝒠 (ξ * ((j : ℝ) / 64))) 1 (diffs c) / D / ξ ≤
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
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := 𝓏 h2ξ
    have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := 𝒿 _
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
    ∑ i ∈ 𝒨 p (p + n), κ i * wP ξ i ≤
      ∫ t in ((p : ℝ) / 64)..(((p + n : ℕ) : ℝ) / 64), f t * (1 - 𝒞 (ξ * t))
  | 0, _ => by simp
  | n + 1, h => by
    have ih := pquad f hf ξ κ p n (fun i h1 h2 => h i h1 (by omega))
    have hc : Continuous (fun t => f t * (1 - 𝒞 (ξ * t))) := by fun_prop
    rw [show p + (n + 1) = (p + n) + 1 by ring, 𝓔 (Nat.le_add_right p n),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((p + n : ℕ) : ℝ) / 64))
        (hc.intervalIntegrable _ _)]
    have hp : κ (p + n) * wP ξ (p + n) ≤
        ∫ t in (((p + n : ℕ) : ℝ) / 64)..(((p + n + 1 : ℕ) : ℝ) / 64), f t * (1 - 𝒞 (ξ * t)) := by
      unfold wP
      rw [← intervalIntegral.integral_const_mul]
      have e : (((p + n + 1 : ℕ) : ℝ) / 64) = (((p + n : ℕ) : ℝ) + 1) / 64 := by push_cast; ring
      rw [e]
      have h01 : (((p + n : ℕ) : ℝ) / 64) ≤ (((p + n : ℕ) : ℝ) + 1) / 64 := by linarith
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right (h (p + n) (by omega) (by omega) t ht)
        (by linarith [𝒧 (ξ * t)])
    linarith

/-- the middle piece, split at `T` -/
lemma mid_piece (G1 G2 : ℝ → ℝ) (h1c : Continuous G1) (h2c : Continuous G2) (ξ z κ p q T : ℝ)
    (hpT : p ≤ T) (hTq : T ≤ q) (h1 : ∀ t ∈ Set.Icc p T, κ ≤ z * G1 t) (h2 : ∀ t ∈ Set.Icc T q, κ ≤ G2 t) :
    κ * ∫ t in p..q, (1 - 𝒞 (ξ * t)) ≤
      z * (∫ t in p..T, G1 t * (1 - 𝒞 (ξ * t))) + ∫ t in T..q, G2 t * (1 - 𝒞 (ξ * t)) := by
  have hcw : Continuous (fun t : ℝ => 1 - 𝒞 (ξ * t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable p T) (hcw.intervalIntegrable T q),
    mul_add]
  have a1 : κ * ∫ t in p..T, (1 - 𝒞 (ξ * t)) ≤ z * ∫ t in p..T, G1 t * (1 - 𝒞 (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpT (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have hw : 0 ≤ 1 - 𝒞 (ξ * t) := by linarith [𝒧 (ξ * t)]
    calc κ * (1 - 𝒞 (ξ * t)) ≤ (z * G1 t) * (1 - 𝒞 (ξ * t)) := mul_le_mul_of_nonneg_right (h1 t ht) hw
      _ = z * (G1 t * (1 - 𝒞 (ξ * t))) := by ring
  have a2 : κ * ∫ t in T..q, (1 - 𝒞 (ξ * t)) ≤ ∫ t in T..q, G2 t * (1 - 𝒞 (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hTq (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    exact mul_le_mul_of_nonneg_right (h2 t ht) (by linarith [𝒧 (ξ * t)])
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
    ∑ i ∈ 𝒢 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1 t * (1 - 𝒞 (ξ * t))) + ∫ t in T..1, G2 t * (1 - 𝒞 (ξ * t)) := by
  have hc1' : Continuous (fun t => G1 t * (1 - 𝒞 (ξ * t))) := by fun_prop
  have hc2' : Continuous (fun t => G2 t * (1 - 𝒞 (ξ * t))) := by fun_prop
  -- split the sum at j and j + 1
  have hsplit : ∑ i ∈ 𝒢 64, c i * wP ξ i =
      ∑ i ∈ 𝒨 0 j, c i * wP ξ i + c j * wP ξ j + ∑ i ∈ 𝒨 (j + 1) 64, c i * wP ξ i := by
    have s1 := 𝒴 (fun i => c i * wP ξ i) (𝓐 j) (show j ≤ 64 by omega)
    have s2 := 𝒴 (fun i => c i * wP ξ i) (Nat.le_succ j) (show j + 1 ≤ 64 by omega)
    rw [Nat.Ico_succ_singleton, 𝓑] at s2
    rw [𝓖, ← s1, ← s2]
    ring
  -- before j
  have P1 : ∑ i ∈ 𝒨 0 j, c i * wP ξ i ≤ z * ∑ i ∈ 𝒨 0 j, A i * wP ξ i := by
    rw [𝒬]
    apply 𝓀
    intro i hi
    rw [𝓅] at hi
    calc c i * wP ξ i ≤ (z * A i) * wP ξ i := mul_le_mul_of_nonneg_right (hc1 i hi.2) (wP_nonneg ξ i)
      _ = z * (A i * wP ξ i) := by ring
  have Q1 := pquad G1 h1c ξ A 0 j (fun i _ h2 t ht => hA i (by omega) t ht)
  simp only [zero_add, 𝓎, zero_div] at Q1
  -- the middle piece
  have M := mid_piece G1 G2 h1c h2c ξ z (c j) ((j : ℝ) / 64) (((j : ℝ) + 1) / 64) T hT1 hT2
    (fun t ht => le_trans hcj1 (mul_le_mul_of_nonneg_left (hAj t ht) hz)) (fun t ht => le_trans hcj2 (hBj t ht))
  -- after j
  have P3 : ∑ i ∈ 𝒨 (j + 1) 64, c i * wP ξ i ≤ ∑ i ∈ 𝒨 (j + 1) 64, B i * wP ξ i := by
    apply 𝓀
    intro i hi
    rw [𝓅] at hi
    exact mul_le_mul_of_nonneg_right (hc2 i (by omega) hi.2) (wP_nonneg ξ i)
  have Q3 := pquad G2 h2c ξ B (j + 1) (63 - j) (fun i h1 h2 t ht => hB i (by omega) (by omega) t ht)
  rw [show j + 1 + (63 - j) = 64 by omega] at Q3
  have e64 : ((64 : ℕ) : ℝ) / 64 = 1 := by norm_num
  have ej : ((j + 1 : ℕ) : ℝ) / 64 = ((j : ℝ) + 1) / 64 := by push_cast; ring
  rw [e64, ej] at Q3
  -- glue the integrals
  have I1 : (∫ t in (0 : ℝ)..T, G1 t * (1 - 𝒞 (ξ * t))) =
      (∫ t in (0 : ℝ)..((j : ℝ) / 64), G1 t * (1 - 𝒞 (ξ * t))) + ∫ t in ((j : ℝ) / 64)..T, G1 t * (1 - 𝒞 (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc1'.intervalIntegrable _ _) (hc1'.intervalIntegrable _ _)).symm
  have I2 : (∫ t in T..1, G2 t * (1 - 𝒞 (ξ * t))) =
      (∫ t in T..(((j : ℝ) + 1) / 64), G2 t * (1 - 𝒞 (ξ * t))) +
        ∫ t in (((j : ℝ) + 1) / 64)..1, G2 t * (1 - 𝒞 (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc2'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _)).symm
  have hwj : c j * wP ξ j = c j * ∫ t in ((j : ℝ) / 64)..(((j : ℝ) + 1) / 64), (1 - 𝒞 (ξ * t)) := rfl
  rw [I1, I2]
  have hzQ := mul_le_mul_of_nonneg_left Q1 hz
  linarith

/-! ### profile facts on `[0, 1]` -/

/-- `gprof = ggf` at `e = 1/m` -/
lemma gprof_eq (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    WDG234LC.gprof m a t = ggf a (1 / (m : ℝ)) t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have hii : (𝒣 (a * a + t * t))⁻¹ * (𝒣 (a * a + t * t))⁻¹ = (a * a + t * t)⁻¹ := by
    rw [← mul_inv, 𝒯 hu.le]
  unfold WDG234LC.gprof ggf nnf qf iR Rr cc
  rw [hii]
  simp only [sq]
  field_simp
  try ring

lemma nnf_nonneg (a : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ nnf a t := by
  unfold nnf cc Rr
  exact sub_nonneg.2 (𝒰 (by nlinarith))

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
  | [], _, k, _, hk => absurd hk (𝒵 k)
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
  | [], _, k, _, hk => absurd hk (𝒵 k)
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
    simp only [blocksCover, 𝒥, beq_iff_eq, decide_eq_true_eq] at h
    have := blocksCover_le bs (s + len) stop h.2
    omega

lemma blocksCover_sound : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true →
    ∀ j, s ≤ j → j < stop → ∃ s' len G, (s', len, G) ∈ bs ∧ s' ≤ j ∧ j < s' + len ∧ s' + len ≤ stop
  | [], s, stop, h, j, h1, h2 => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h, j, h1, h2 => by
    simp only [blocksCover, 𝒥, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, _⟩, hrest⟩ := h
    have hle := blocksCover_le bs (s + len) stop hrest
    rcases lt_or_ge j (s + len) with hj | hj
    · exact ⟨s', len, G, 𝓁 .., by omega, by omega, by omega⟩
    · obtain ⟨s'', len', G', hm, ha, hb, hc⟩ := blocksCover_sound bs (s + len) stop hrest j hj h2
      exact ⟨s'', len', G', 𝒼 _ hm, ha, hb, hc⟩

/-! ### the configuration vectors -/

lemma mkVec_length (f : ℕ → ℤ) : ∀ (n i : ℕ), (mkVec f i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [mkVec, 𝒦, mkVec_length f n (i + 1)]

lemma sumZ_mkVec (g : ℕ → ℝ) (f : ℕ → ℤ) : ∀ (n i : ℕ),
    sumZ g i (mkVec f i n) = ∑ k ∈ 𝒢 n, ((f (i + k) : ℤ) : ℝ) * g (i + k)
  | 0, i => by simp [mkVec, sumZ]
  | n + 1, i => by
    show ((f i : ℤ) : ℝ) * g i + sumZ g (i + 1) (mkVec f (i + 1) n) = _
    rw [sumZ_mkVec g f n (i + 1), 𝓒]
    have hs : ∑ k ∈ 𝒢 n, ((f (i + 1 + k) : ℤ) : ℝ) * g (i + 1 + k) =
        ∑ k ∈ 𝒢 n, ((f (i + (k + 1)) : ℤ) : ℝ) * g (i + (k + 1)) := 𝒱 rfl (fun k _ => by rw [show i + 1 + k = i + (k + 1) by ring])
    rw [hs, add_zero]
    ring

lemma sumZ_vec64 (ξ : ℝ) (f : ℕ → ℤ) :
    sumZ (wP ξ) 0 (mkVec f 0 64) = ∑ k ∈ 𝒢 64, ((f k : ℤ) : ℝ) * wP ξ k := by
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
  · exact 𝒽 _ (𝓄.2 ⟨(s, len, G), hb, by simp⟩)
  · exact 𝒽 _ (𝓄.2 ⟨(s, len, G), hb, by simp⟩)

lemma mem_expVecs_scl (cl : BCell2) {r : ℕ} (hr : r < 2) :
    (sclC2 64 (64 - 2 + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0) ∈ expVecs 64 2 cl := by
  unfold expVecs
  exact 𝓧 _ (𝓦.2 ⟨r, 𝓈.2 hr, rfl⟩)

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
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * 𝒞 (ξ * t) := by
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
    have ht : vecTail 64 G v = true := 𝒤.1 h7 (v, G) hv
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
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * 𝒞 (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - 𝒞 (ξ * t))) +
        ∫ t in T..1, G2g g g1 g2 b t * (1 - 𝒞 (ξ * t)) := hI
  -- the piece of t_z
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = min ⌊T * 64⌋₊ 63 := ⟨_, rfl⟩
  have hj : j < 64 := by rw [hjdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hjT : (j : ℝ) / 64 ≤ T := by
    have h1' : (j : ℝ) ≤ ⌊T * 64⌋₊ := by rw [hjdef]; exact_mod_cast min_le_left _ _
    have h2' : (⌊T * 64⌋₊ : ℝ) ≤ T * 64 := 𝓏 (mul_nonneg hT0 (by norm_num))
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hTj : T ≤ ((j : ℝ) + 1) / 64 := by
    rcases le_or_gt ⌊T * 64⌋₊ 63 with h | h
    · have hj' : j = ⌊T * 64⌋₊ := by rw [hjdef]; exact min_eq_left h
      have := 𝒿 (T * 64)
      rw [le_div_iff₀ (by norm_num), hj']; linarith
    · have hj' : j = 63 := by rw [hjdef]; exact min_eq_right h.le
      rw [hj']; norm_num; linarith
  have hzT := hZ j hj T ⟨hjT, hTj⟩
  rw [hgT] at hzT
  have hz0 : 0 ≤ z := hz.le
  -- final step: ξ² ∫ ≥ Σ c_i w_i ≥ 0
  suffices hS : ∃ c : ℕ → ℝ, 0 ≤ ∑ i ∈ 𝒢 64, c i * wP ξ i ∧ ∑ i ∈ 𝒢 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - 𝒞 (ξ * t))) + ∫ t in T..1, G2g g g1 g2 b t * (1 - 𝒞 (ξ * t)) by
    obtain ⟨c, hc0, hc1'⟩ := hS
    have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * 𝒞 (ξ * t) := by
      rw [hI']; linarith
    have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2
  rcases lt_or_ge j 62 with hj62 | hj62
  · -- BLOCK configurations (concavity in z: convex combination of the two z-end vectors)
    obtain ⟨s, len, G, hbm, hsj, hjs, hse⟩ := blocksCover_sound cl.blocks 0 (64 - 2) h5 j (𝓐 j) (by omega)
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
    have Vl' : 0 ≤ ∑ i ∈ 𝒢 64, vl i * wP ξ i := by rw [hvl]; exact Vl
    have Vh' : 0 ≤ ∑ i ∈ 𝒢 64, vh i * wP ξ i := by rw [hvh]; exact Vh
    refine ⟨fun i => ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ 𝒢 64, (((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          (1 - lam) / (2 * (D : ℝ) ^ 2) * (∑ i ∈ 𝒢 64, vl i * wP ξ i) +
            lam / (2 * (D : ℝ) ^ 2) * (∑ i ∈ 𝒢 64, vh i * wP ξ i) := by
        rw [𝒬, 𝒬, ← 𝓓]
        apply 𝒱 rfl; intro i _; ring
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
    have Vs' : 0 ≤ ∑ i ∈ 𝒢 64, sv i * wP ξ i := by rw [hsv]; exact Vs
    -- G₂'' ≥ −zM on [T, 1]
    have hG2 : ∀ t ∈ Set.Icc T 1, -(z * vz M) ≤ G2g g g1 g2 b t := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans hT0 ht.1
      exact G2_lower_g g g1 g2 hb0 hb1 ht0 ht.2 (hanti 0 t le_rfl ht0 ht.2).1 (hge t ht) (hg1np t ⟨ht0, ht.2⟩)
        (hMj t ⟨le_trans hjT ht.1, ht.2⟩)
    refine ⟨fun i => z * sv i / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ 𝒢 64, (z * sv i / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          z / (2 * (D : ℝ) ^ 2) * (∑ i ∈ 𝒢 64, sv i * wP ξ i) := by
        rw [𝒬]; apply 𝒱 rfl; intro i _; ring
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
          have : (j : ℝ) + 1 ≤ 64 := by exact_mod_cast 𝒲 hj
          linarith)⟩)
        (fun i hij hi t ht => hG2 t ⟨by
            have : (j : ℝ) + 1 ≤ i := by exact_mod_cast 𝒲 hij
            have h1' : ((j : ℝ) + 1) / 64 ≤ (i : ℝ) / 64 := by linarith
            linarith [ht.1],
          by
            have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast 𝒲 hi
            linarith [ht.2]⟩)
        (fun i hi => cA i hi.le) (cA j le_rfl) (cB j le_rfl) (fun i hi _ => cB i hi.le)

/-- the Huber inequality at one `(m, a, z, ξ)` (= `WDG234HB.HcosP`, written out with `WDG234LC.gprof`) -/
def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) * 𝒞 (ξ * t)

/-- `t_z = 0` slice: the Huber inequality at the top level `z = g(0)` IS Lemma C (`I_{g(0)} = ½ I_LemmaC`) -/
theorem lemmaC_of_hub (m : ℕ) (hm : 0 < m) (a ξ : ℝ) (ha : 0 < a) (h : HubCos m a (WDG234LC.gprof m a 0) ξ) :
    WDG234LC.LemmaCcos m a ξ := by
  unfold HubCos at h
  unfold WDG234LC.LemmaCcos
  have e : ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ WDG234LC.gprof m a 0 then WDG234LC.gprof m a t ^ 2 / 2
        else WDG234LC.gprof m a 0 * WDG234LC.gprof m a t - WDG234LC.gprof m a 0 ^ 2 / 2) * 𝒞 (ξ * t) =
      ∫ t in (0 : ℝ)..1, (1 / 2) * (WDG234LC.Fprof m a t * 𝒞 (ξ * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝒷 zero_le_one] at ht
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
  simp only [𝒥, decide_eq_true_eq] at hpre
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
    exact MOK_sound ha0 ha hE hB (64 - 2 + r) (cl.Ms.getD r 0) (𝒤.1 h4 r (𝓈.2 hr))
  have hcore := hub_core (ggf a e) (g1f a e) (g2f a e) (hd_g ha0 e) (hd_g1 ha0 e) (cont_g2 ha0 e) hanti hg1
    (fun t ht => g1f_nonpos ha0 he0 ht.1 ht.2) b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz
    (by rw [← hg_eq 0]; exact hzg) ξ hξ
  have hgoal : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) * 𝒞 (ξ * t)) = (fun t => (1 - b * t) * WDG234S1.hub z (ggf a e t) * 𝒞 (ξ * t)) := by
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

lemma bandCentres2_sound (cells : List BCell2) (zc zs : Iz) (hz1 : zc.mem (𝒞 (2 / 256)))
    (hz2 : zs.mem (𝒠 (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (𝒞 (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (𝒠 (((13 + 2 * g : ℕ) : ℝ) / 256)) → bandCentres2 64 2 cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * (g + j) : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        wuCells2 64 (g + j) cells wu = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (𝒵 j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [bandCentres2, 𝒥] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · simp only [Nat.add_zero]
      have hx : (0 : ℝ) < ((13 + 2 * g : ℕ) : ℝ) / 4 := by positivity
      have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
      have hc' := hc
      have hs' := hs
      rw [ex] at hc' hs'
      have h0c : (Iz.c 1).mem (𝒞 ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_one
      have h0s : (Iz.pt 0).mem (𝒠 ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_zero
      obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
      have h0c' : (Iz.c 1).mem (𝒞 ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_one
      have h0s' : (Iz.pt 0).mem (𝒠 ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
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

lemma range_sound (z0c z0s : Iz) (hc0 : z0c.mem (𝒞 (1 / 256))) (hs0 : z0s.mem (𝒠 (1 / 256)))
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
  have h1 := 𝒤.1 h cl hcl
  unfold cell2CentreOK at h1
  have h2 := 𝒤.1 h1 (v, G) hv
  simp only [𝓆, decide_eq_true_eq] at h2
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
    simp only [coverOK2, 𝒥, 𝓆, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, 𝓁 .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK2_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', 𝒼 _ hm, hmem⟩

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



/-! ## Leaf data and kernel checks: a ∈ [31 / 50, 3989 / 6000] (2 subcells, centres 0..70 shared by all subcells; data wDB run 15) -/

namespace WDG234HQ
open WDJ234

def z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sin : z0s.mem (𝒠 (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0s.lo) (vz z0s.hi) (by norm_num) (by norm_num)
    (by simp only [z0s, vz, D]; norm_num) (by simp only [z0s, vz, D]; norm_num)
  exact h
lemma base_cos : z0c.mem (𝒞 (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0c.lo) (vz z0c.hi) _ _ hs (by norm_num)
    (by simp only [z0c, vz, D]; norm_num) (by simp only [z0c, vz, D]; norm_num)
  exact h

lemma vz_pos_of {u : ℤ} (h : 0 < u) : 0 < vz u := div_pos (by exact_mod_cast h) D_pos

-- subcell a ∈ [31/50, 7709/12000]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(𝒜 11436981325699922001), (𝒜 11850495838685577784)⟩, [(𝒝 33470668332188303359), (𝒝 32064831779571236863), (𝒝 30599111877905612799), (𝒝 29078890675942981631), (𝒝 27510030662207799295), (𝒝 25898784224066928639), (𝒝 24251696367240478719), (𝒝 22575503764877213695), (𝒝 20877033229510508543), (𝒝 19163102575381708799), (𝒝 17440426575450341375), (𝒝 15715530346466377727), (𝒝 13994672043535106047), (𝒝 12283776249016352767), (𝒝 10588378930840862719), (𝒝 8913584351321522175), (𝒝 7264033856397770751), (𝒝 5643886082698248191), (𝒝 4056807799814881279), (𝒝 2505974362834731007), (𝒝 994078584349917183), (𝒜 476653257108750336), (𝒜 1904439583588745216), (𝒜 3287917144234262528), (𝒜 4626111317684518912), (𝒜 5918404204946259968), (𝒜 7164501505196687360), (𝒜 8364399033308938240), (𝒜 9518349599631212544), (𝒜 10626830838383247360), (𝒜 11690514442923016192), (𝒜 12710237150122082304), (𝒜 13686973711700197376), (𝒜 14621812001131724800), (𝒜 15515930328500797440), (𝒜 16370576973673529344), (𝒜 17187051898293714944), (𝒜 17966690559040946176), (𝒜 18710849716286914560), (𝒜 19420895112756985856), (𝒜 20098190884305108992), (𝒜 20744090558970986496), (𝒜 21359929498072514560), (𝒜 21947018636022513664), (𝒜 22506639379702743040), (𝒜 23040039535425617920), (𝒜 23548430139583889408), (𝒜 24032983078265683968), (𝒜 24494829390306213888), (𝒜 24935058157927923712), (𝒜 25354715898683850752), (𝒜 25754806380925026304), (𝒜 26136290794156326912), (𝒜 26500088213211709440), (𝒜 26847076302695956480), (𝒜 27178092215236820992), (𝒜 27493933642544054272), (𝒜 27795359984680697856), (𝒜 28083093607129546752), (𝒜 28357821160371519488), (𝒜 28620194939964227584), (𝒜 28870834269169123328), (𝒜 29110326888625078272), (𝒜 29339230340720361472)], [(𝒝 37926617558038872063), (𝒝 36335289473098055679), (𝒝 34611754572166725631), (𝒝 32768320757318025215), (𝒝 30818338395020853247), (𝒝 28775995181572816895), (𝒝 26656096842338533375), (𝒝 24473840562946965503), (𝒝 22244588067093479423), (𝒝 19983644931724935167), (𝒝 17706052109545242623), (𝒝 15426394766228586495), (𝒝 13158632509572907007), (𝒝 10915953961370386431), (𝒝 8710657478011912191), (𝒝 6554058724569251839), (𝒝 4456424807008829439), (𝒝 2426933805949386751), (𝒝 473657859389784063), (𝒜 1396432578528935936), (𝒜 3177446022800474112), (𝒜 4864531691676368896), (𝒜 6453828636922347520), (𝒜 7942405141225799680), (𝒜 9328191084020367360), (𝒜 10609905739495374848), (𝒜 11786983189019361280), (𝒜 12859497226153492480), (𝒜 13828087321683034112), (𝒜 14693886914692382720), (𝒜 15458455012023205888), (𝒜 16111253391656615936), (𝒜 16637749135071510528), (𝒜 17069604047083798528), (𝒜 17409553958862585856), (𝒜 17660478130332106752), (𝒜 17825359489058996224), (𝒜 17907249561106120704), (𝒜 17909237835752275968), (𝒜 17834425267204915200), (𝒜 17685901593196625920), (𝒜 17466726140138749952), (𝒜 17179911783649902592), (𝒜 16828411740994666496), (𝒜 16415108884332544000), (𝒜 15942807280873897984), (𝒜 15414225685803171840), (𝒜 14831992734264328192), (𝒜 14198643601117806592), (𝒜 13516617918451810304), (𝒜 12788258761936470016), (𝒜 12015812537644744704), (𝒜 11201429619469189120), (𝒜 10347165605634768896), (𝒜 9454983078561710080), (𝒜 8526753767498973184), (𝒜 7564261026988818432), (𝒜 6569202555832762368), (𝒜 5543193292771950592), (𝒜 4487768433953341440), (𝒜 3404386526430232576), (𝒜 2294432598824321024), (𝒜 1159221297255809024), (𝒜 0)], [((𝒜 10071250184647475200), (𝒜 10451279322114162688)), ((𝒜 10060742346636525568), (𝒜 10447466413407862784)), ((𝒜 10043249933470924800), (𝒜 10436036099972268032)), ((𝒜 10018803729412653056), (𝒜 10417013524613038080)), ((𝒜 9987446454219702272), (𝒜 10390440277142667264)), ((𝒜 9949232394349314048), (𝒜 10356373930826006528)), ((𝒜 9904226941467099136), (𝒜 10314887410197987328)), ((𝒜 9852506047321735168), (𝒜 10266068206561001472)), ((𝒜 9794155605437448192), (𝒜 10210017460287963136)), ((𝒜 9729270770630131712), (𝒜 10146848931657547776)), ((𝒜 9657955228661579776), (𝒜 10076687883860705280)), ((𝒜 9580320427859771392), (𝒜 9999669901918208000)), ((𝒜 9496484785137123328), (𝒜 9915939671668424704)), ((𝒜 9406572878117208064), (𝒜 9825649741524893696)), ((𝒜 9310714634442899456), (𝒜 9728959288528863232)), ((𝒜 9209044528751706112), (𝒜 9626032907889934336)), ((𝒜 9101700796411543552), (𝒜 9517039442590695424)), ((𝒜 8988824672355221504), (𝒜 9402150867450200064)), ((𝒜 8870559661623869440), (𝒜 9281541238568255488)), ((𝒜 8747050847759761408), (𝒜 9155385716824342528)), ((𝒜 8618444243024740352), (𝒜 9023859671470964736)), ((𝒜 8484886184101675008), (𝒜 8887137867059429376)), ((𝒜 8346522775174774784), (𝒜 8745393735241564160)), ((𝒜 8203499379831603200), (𝒜 8598798730910498816)), ((𝒜 8055960162004893696), (𝒜 8447521770633691136)), ((𝒜 7904047675215970304), (𝒜 8291728750156972032)), ((𝒜 7747902499582902272), (𝒜 8131582136718196736)), ((𝒜 7587662924177473536), (𝒜 7967240631321886720)), ((𝒜 7423464673355235328), (𝒜 7798858895438381056)), ((𝒜 7255440674139406336), (𝒜 7626587336909783040)), ((𝒜 7083720862192369664), (𝒜 7450571948922241024)), ((𝒜 6908432023673634816), (𝒜 7270954196810072064)), ((𝒜 6729697669981143040), (𝒜 7087870947054583808)), ((𝒜 6547637942557343744), (𝒜 6901454433276657664)), ((𝒜 6362369544907915264), (𝒜 6711832254525472768)), ((𝒜 6174005699165552640), (𝒜 6519127401081864192)), ((𝒜 5982656124313141248), (𝒜 6323458303833669632)), ((𝒜 5788427033851723776), (𝒜 6124938903280418816)), ((𝒜 5591421150279237632), (𝒜 5923678734879031296)), ((𝒜 5391737734333202432), (𝒜 5719783027576406016)), ((𝒜 5189472626900205568), (𝒜 5513352812894879744)), ((𝒜 4984718301713137664), (𝒜 5304485042188189696)), ((𝒜 4777563927074570240), (𝒜 5093272709937233920)), ((𝒜 4568095435196989440), (𝒜 4879804981340798976)), ((𝒜 4356395597566050304), (𝒜 4664167322657751040)), ((𝒜 4142544105286664192), (𝒜 4446441632857849856)), ((𝒜 3926617653120073728), (𝒜 4226706375759101952)), ((𝒜 3708690026305945600), (𝒜 4005036711242366976)), ((𝒜 3488832189347397632), (𝒜 3781504625241227264)), ((𝒜 3267112375903322112), (𝒜 3556179057617928192)), ((𝒜 3043596179234357248), (𝒜 3329126027371741184)), ((𝒜 2818346642531418112), (𝒜 3100408754944868352)), ((𝒜 2591424348724133888), (𝒜 2870087781189681152)), ((𝒜 2362887509433647104), (𝒜 2638221082712080384)), ((𝒜 2132792052365131776), (𝒜 2404864183557423104)), ((𝒜 1901191707475574784), (𝒜 2170070263104798720)), ((𝒜 1668138091010850816), (𝒜 1933890259867664384)), ((𝒜 1433680787730857984), (𝒜 1696372971569938432)), ((𝒜 1197867430852952064), (𝒜 1457565151145230336)), ((𝒜 960743779931783168), (𝒜 1217511598910865408)), ((𝒜 722353796121886720), (𝒜 976255250799263744)), ((𝒜 482739715259236352), (𝒜 733837263015772160)), ((𝒜 241942118409437184), (𝒜 490297092854513664)), ((𝒜 0), (𝒜 245672575907135488))], [(𝒜 314584691841695744), (𝒜 230339651510992896)], [(0, 8, 66), (8, 8, 71), (16, 8, 71), (24, 8, 66), (32, 8, 58), (40, 8, 45), (48, 8, 36), (56, 6, 29)], [27, 25], [([(𝒝 699622607674602189527917732135828455423), (𝒝 670267785754392614926328498574201978879), (𝒝 638474178534806023209189467929614221311), (𝒝 604468826735469967976273893385941549055), (𝒝 568498001149926459174568691879817248767), (𝒝 530823418580772972777295463058228903935), (𝒝 491718196454636232603974484024010735615), (𝒝 451462673365454372445412826887659454463), (𝒝 410340223098766851311879948700361949183), (𝒝 368633183715412865031488896679949631487), (𝒝 326619011820546208986927003480971280383), (𝒝 284566756232631221843687273981632577535), (𝒝 242733926264085867072721755221344124927), (𝒝 201363809045795479645687576803370074111), (𝒝 160683269210630030141118274779083702271), (𝒝 120901043936192228816941355866982973439), (𝒝 82206527898622356754383512175420375039), (𝒝 44769026802182217009377138680090591231), (𝒝 8737445310664451278902974728502247423), (𝒜 25759634392313597029134960724149272576), (𝒜 58613533590626630647356787427735764992), (𝒜 89734771154803357689361734707168935936), (𝒜 119052125160884307614521577909329592320), (𝒜 146511514969907294604608771023836282880), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 66), ([(𝒝 699622607675081886765180431107474063359), (𝒝 670267785754392614926328498574201978879), (𝒝 639599730489225593173545908335070412799), (𝒝 607823217663002422210342402443687493631), (𝒝 575030029221317917393542039388391735295), (𝒝 541350856057774361724466113890893168639), (𝒝 506922505538263144587122072066163998719), (𝒝 471885791368343307125464993634971549695), (𝒝 410340223098766851311879948700361949183), (𝒝 368633183715412865031488896679949631487), (𝒝 326619011820546208986927003480971280383), (𝒝 284566756232631221843687273981632577535), (𝒝 242733926264085867072721755221344124927), (𝒝 201363809045795479645687576803370074111), (𝒝 160683269210630030141118274779083702271), (𝒝 120901043936192228816941355866982973439), (𝒝 82206527898622356754383512175420375039), (𝒝 44769026802182217009377138680090591231), (𝒝 8737445310664451278902974728502247423), (𝒜 25759634392313597029134960724149272576), (𝒜 58613533590626630647356787427735764992), (𝒜 89734771154803357689361734707168935936), (𝒜 119052125160884307614521577909329592320), (𝒜 146511514969907294604608771023836282880), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 66), ([(𝒝 616465750156403374562085616101244272639), (𝒝 590572927330008662115133231364137025535), (𝒝 563577167647776054153440410601730867199), (𝒝 535577598162923432178920520704556269567), (𝒝 506682194711192817391680124865744994303), (𝒝 477006114319929098985117539351511695359), (𝒝 446669903487367114804278617175259873279), (𝒝 415797638859512095081145335905626619903), (𝒝 410340223098766851311879948700361949183), (𝒝 368633183715412865031488896679949631487), (𝒝 326619011820546208986927003480971280383), (𝒝 289450037507115200333559452249276547071), (𝒝 257755116028382853275589949293699530751), (𝒝 226243684916828397050988159735307436031), (𝒝 195017706122819772857800595931953889279), (𝒝 164171190404208578400478792849685479423), (𝒝 82206527898622356754383512175420375039), (𝒝 44769026802182217009377138680090591231), (𝒝 8737445310664451278902974728502247423), (𝒜 25759634392313597029134960724149272576), (𝒜 58613533590626630647356787427735764992), (𝒜 89734771154803357689361734707168935936), (𝒜 119052125160884307614521577909329592320), (𝒜 146511514969907294604608771023836282880), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 71), ([(𝒝 683472216158299951860658998356129873919), (𝒝 654764984661237378419586879085512491007), (𝒝 624834933085442222270352074747779481599), (𝒝 593791963054365385955249990935882235903), (𝒝 561755786788397735322562445457869504511), (𝒝 528854078255907577493447387690125230079), (𝒝 495220486702254908578377654236704931839), (𝒝 460992575228385998906449962541684621311), (𝒝 426309747584628590893730464050570067967), (𝒝 391311223775872960251464482526173593599), (𝒝 356134119700436385483529691749807030271), (𝒝 320911678470214118616613511058230870015), (𝒝 285771691830994525043958991487349293055), (𝒝 250835139961455088634776790276711120895), (𝒝 216215067520060807309488706291593379839), (𝒝 182015703721484598387088528460189007871), (𝒝 82206527898622356754383512175420375039), (𝒝 44769026802182217009377138680090591231), (𝒝 8737445310664451278902974728502247423), (𝒜 25759634392313597029134960724149272576), (𝒜 58613533590626630647356787427735764992), (𝒜 89734771154803357689361734707168935936), (𝒜 119052125160884307614521577909329592320), (𝒜 146511514969907294604608771023836282880), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 71), ([(𝒝 549153213811312054432020139033493503999), (𝒝 526087655236234646430878085320120729599), (𝒝 502039590627593075560477536204881919999), (𝒝 477097323252578477192169506141424844799), (𝒝 451357038953140139648965524287022694399), (𝒝 424921320641051115579041778862391295999), (𝒝 397897552217043222855216544306167807999), (𝒝 370396262269112491477740466601354854399), (𝒝 342529458302026457909690935029635481599), (𝒝 314409000185586492504749010919096319999), (𝒝 286145057191410973345727101666748006399), (𝒝 257844686901923339723691958646027059199), (𝒝 229610566860173834967642955387712307199), (𝒝 201539901681591653859797853772395315199), (𝒝 173723519985150062146088182017425407999), (𝒝 146245167396285580540359261548865126399), (𝒝 119180994472069762681810179276459212799), (𝒝 92599231958510590828534401197722828799), (𝒝 66560040539754778487099479600136191999), (𝒝 41115518262777225606022734818784051199), (𝒝 16309846100436847338884579571898777599), (𝒜 7820449398172694181488201742837350400), (𝒜 31246137885794056045528577739220582400), (𝒜 53944852507326936994902088759849779200), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 71), ([(𝒝 637083341374614823740452935642151649279), (𝒝 610324537532430120973869792371169820671), (𝒝 582425909300546321471045899569751654399), (𝒝 553489899019464328784202630957876903935), (𝒝 523628093758222107852635339226515243007), (𝒝 492959501951181237685998288594765086719), (𝒝 461608701753522237491136097054946754559), (𝒝 429703919533382367600604679368194654207), (𝒝 397375097379056232324187583209707405311), (𝒝 364752006104638115711758160082921062399), (𝒝 331962455228335735916966119164082126847), (𝒝 299130644337103068051274343339570233343), (𝒝 266375691648889868213931322283816648703), (𝒝 233810366131694826831551439074454667263), (𝒝 201540039835817575427146224641832386559), (𝒝 169661867692772249720466594588155445247), (𝒝 138264193447303559692826473382014877695), (𝒝 107426172917055839020392659287661346815), (𝒝 77217599683695606487411208358398525439), (𝒝 47698913706438443038768417621393014783), (𝒝 18921370192585766880866930846735532031), (𝒜 9072655696686601457703173611667324928), (𝒜 36249253266090175750542293537986183168), (𝒜 62582474291295273956697912470608543744), (𝒜 172074753597582989667386100717201653760), (𝒜 195718215822653263751323894151924154368), (𝒜 217431462288957014343619214691511828480), (𝒜 237215854247431355031454799093227847680), (𝒜 255083187851994695595482126869952724992), (𝒜 271054371363360038764048852861866475520), (𝒜 285158163381744788687567066991331115008), (𝒜 297200168022574593548480780082480152576), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 71), ([(𝒝 462459673919697368203226383782531563519), (𝒝 443035421399395994033756237151546114047), (𝒝 422783768786590857477190112687790489599), (𝒝 401779079117178326397165135188327399423), (𝒝 380102353598079941960267929681051779071), (𝒝 357839980615514999714469733932183060479), (𝒝 335082391623707356702263917740598231039), (𝒝 311922666319684902170441912237395279871), (𝒝 288455129844098004557143803410207735807), (𝒝 264773983009419403199474571874507161599), (𝒝 240972002920739685110710568955917893631), (𝒝 217139346229086274364426956709975556095), (𝒝 193362481012736150147462580512369934335), (𝒝 169723266420692346132814381283725541375), (𝒝 146298192169224438049220287687336919039), (𝒝 123157783156771573848371989991739359231), (𝒝 100366168229175697998403748038667403263), (𝒝 77980806703357044436916095240680505343), (𝒝 56052361836260212564941783650229288959), (𝒝 34624707077425176662134320889967149055), (𝒝 13735048652342240911203360347718156287), (𝒜 6585853251196866887765326905162596352), (𝒜 26313382812832339042152745942502080512), (𝒜 45428704180827089045407254085889949696), (𝒜 63918351144341532618587694838667280384), (𝒜 81773786276990880969253510774863691776), (𝒜 98990943264317507049056445627126251520), (𝒜 115569764280992525986197808004915527680), (𝒜 131513742373226778820920284083868663808), (𝒜 146829476948098733690063267705672171520), (𝒜 161526248701417016660528209861325881344), (𝒜 175615618712779420024668148564783792128), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 66), ([(𝒝 565488398827640700422135557044222033919), (𝒝 541736729059270128701023855922546475007), (𝒝 516973327501327264199383514152016281599), (𝒝 491289124101810775762176489083218427903), (𝒝 464783165859601526796959933047884480511), (𝒝 437561087131499535238808686699825070079), (𝒝 409733466074123887666610853090521251839), (𝒝 381414119073646241400878960735065997311), (𝒝 352718385425066036545458531526370131967), (𝒝 323761452396847078776157473366186393599), (𝒝 294656766370510300113226944116290486271), (𝒝 265514569477658321416835782096522838015), (𝒝 236440593521282991449907735534875181055), (𝒝 207534934578317402438577501656261328895), (𝒝 178891123067994548211728852264513699839), (𝒝 150595395724336692489437060017917263871), (𝒝 122726168289080752146784870511404908543), (𝒝 95353701109139905051965565363996852223), (𝒝 68539944416425549451927636616056668159), (𝒝 42338545973392565685891322065427890175), (𝒝 16795000966033290993854133043669762047), (𝒜 8053077532939253329660317591920443392), (𝒜 32175589686444972844622142465483210752), (𝒜 55549503311917373270757840462981103616), (𝒜 78158352139029770474525347837917528064), (𝒜 99991696737387026087398151316146487296), (𝒜 121044564881773731406371251833190481920), (𝒜 141316885864289312886720655424518881280), (𝒜 160812930926774291415145062276129619968), (𝒜 179540769720167924365899879245854801920), (𝒜 197511750532999554187485586262509748224), (𝒜 214740010071146826078524045907814514688), (𝒜 306912300257246605048933693114703413248), (𝒜 314878617296111638566798573876960821248), (𝒜 321149586316575068605971776804063543296), (𝒜 325778320289580932545769085858566111232), (𝒜 328819844516541359573644125442077097984), (𝒜 330330449717772301284732726085014257664), (𝒜 330367126911318172856650707652772364288), (𝒜 328987078605828156010844088983302963200), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 66), ([(𝒝 360930130880022060217003025603011543039), (𝒝 345770326901921376142609300432665706495), (𝒝 329964772298373983837823264902820659199), (𝒝 313571504260063394381619254522227458047), (𝒝 296653740788178416668768088957590175743), (𝒝 279278904348510215958151270627236904959), (𝒝 261517572849683869553076226236696494079), (𝒝 243442391041339499439174097297781817343), (𝒝 225126975688959939022463829824835158015), (𝒝 206644846525166662346285015800951603199), (𝒝 188068412139446392380436334451426852863), (𝒝 169468035968202630579934376034400468991), (𝒝 150911202673492361585283044889143017471), (𝒝 132461799843854867445194068124135063551), (𝒝 114179524453666658974463223486564270079), (𝒝 96119418190364383732708925573970264063), (𝒝 78331530894027583248244063883889737727), (𝒝 60860707120724291762379372695428005887), (𝒝 43746487390398303674322214224574545919), (𝒝 27023113066735246267599277315862822911), (𝒝 10719622028263959485304661201414782975), (𝒜 5139978705092149905371471048872034304), (𝒜 20536477531186497239336035475599130624), (𝒜 35455173867857871593106365208112136192), (𝒜 49885557909571027334444463436456787968), (𝒜 63820966557690091972572705525283684352), (𝒜 77258226226512011312624078213391319040), (𝒜 90197291785823926576401070777811599360), (𝒜 102640889409813876785764563237539414016), (𝒜 114594169655373392448339558416819159040), (𝒜 126064375711350647006424926223899557888), (𝒜 137060530509273871589695772113193926656), (𝒜 147593145260401048829771117209126436864), (𝒜 157673951021655989255374961311429427200), (𝒜 167315654070925421853075251161894748160), (𝒜 176531715203523617643744572894888329216), (𝒜 185336152523946641140052358731311087616), (𝒜 193743366896538338674932176074848600064), (𝒜 201767988913483704467678633962336419840), (𝒜 209424746027958229790174064432417603584), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 58), ([(𝒝 474471555300434753704884656980895989759), (𝒝 454542779185230997013218809846614196223), (𝒝 433765112170160040442130882022395084799), (𝒝 412214848789185375847032214864697229311), (𝒝 389975094166486867477331033369750798335), (𝒝 367134480531599151912996240584070922239), (𝒝 343785788196305963240086999240561131519), (𝒝 320024514500389157882388450175914868735), (𝒝 295947434576281329027244185400696111103), (𝒝 271651195998949772700786348639702220799), (𝒝 247230985656746285951629764038404079615), (𝒝 222779301920547392603337525312721256447), (𝒝 198384858781858959648060950651567341567), (𝒝 174131641591044278793003000168697561087), (𝒝 150098126800623654392191317538525675519), (𝒝 126356671115704390927821918369445052415), (𝒝 102973069058365256035980515268710367231), (𝒝 80006272388085235044367902250496950271), (𝒝 57508260284184650041608340150660628479), (𝒝 35524045760799824195274235738144636927), (𝒝 14091801434205854969829441864774713343), (𝒜 6756913545760100551758973710920318976), (𝒜 26996843989878793554499695143662125056), (𝒜 46608664805881409944605530617699893248), (𝒜 65578560012912999359975936897729953792), (𝒜 83897770434328557524571058000822796288), (𝒜 101562124137624871268322993810188533760), (𝒜 118571561795523738755165667939152035840), (𝒜 134929667182269402144045412288617775104), (𝒜 150643211117280648617178480248629493760), (𝒜 165721715352232098041322221397210038272), (𝒜 180177041253048315619802305610083467264), (𝒜 194023006648519340201393051998267375616), (𝒜 207275032952231195017602510898384076800), (𝒜 219949823583807773606600480270623703040), (𝒜 232065073836442721861339571496790523904), (𝒜 243639211630870711530359663264220053504), (𝒜 254691168056292401944262504684418236416), (𝒜 265240176197549047709051895474510888960), (𝒜 275305596471009191060110382597245239296), (𝒜 326247300402510176369227812687283486720), (𝒜 322204226912712196833649926988661522432), (𝒜 316913435881896733114829567978396188672), (𝒜 310429404553137602055235817267617857536), (𝒜 302805312531358365628705825676591104000), (𝒜 294092885726754068566479289038766342144), (𝒜 284342276320411209128870853156997693440), (𝒜 273601974072093624504200318655787958272), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 58), ([(𝒝 248264667634762038260773274288914431999), (𝒝 237837043632147541823400616538197196799), (𝒝 226965242070816679207461784502927359999), (𝒝 215689183651821385556970767026382438399), (𝒝 204052352680601626450905168352588595199), (𝒝 192101125490493572964648871125843967999), (𝒝 179884048876369792736844910652555263999), (𝒝 167451091303264895187346828333101875199), (𝒝 154852889834286856713886224773598412799), (𝒝 142140014788791846969366261855682559999), (𝒝 129362272189787678584696831476970291199), (𝒝 116568061308096553570700009483639193599), (𝒝 103803801258562587832464902777837977599), (𝒝 91113436920201614232700298850834841599), (𝒝 78538030671115038615845393938776063999), (𝒝 66115442764765762251569380942099251199), (𝒝 53880099827942255746385698726766182399), (𝒝 41862848049019852702491396308100710399), (𝒝 30090885251627234691818314044276735999), (𝒝 18587764251247127611569231374162329599), (𝒝 7373458662285743046325785613618380799), (𝒜 3535518361290931870370879245595443200), (𝒜 14125952178715655158998448848712499200), (𝒜 24387731040283873257004367435372953600), (𝒜 34313625808955262212597104922486374400), (𝒜 43899053293062727869698971283331481600), (𝒜 53141830551553778583961149984735232000), (𝒜 62041926541751904216446234670399488000), (𝒜 70601216454090936838975634489003212800), (𝒜 78823243083104799172940994007007232000), (𝒜 86712988633708395785311297869342310400), (𝒜 94276659501282144908464580895493324800), (𝒜 101521485789788381790025831364637491200), (𝒜 108455536670235615047420582045941760000), (𝒜 115087552116337683225371414026518528000), (𝒜 121426791094273577705735710166535372800), (𝒜 127482895913609139873109116277542092800), (𝒜 133265772164080702263268316556768051200), (𝒜 138785483453005423851890816814415872000), (𝒜 144052160013231432427559551895810867200), (𝒜 149075920158830861456973141891245670400), (𝒜 153866803521686051347229205484221235200), (𝒜 158434714984199394839314545741135872000), (𝒜 162789378245134829043869209640881356800), (𝒜 166940297986336394492591405162037248000), (𝒜 170896729661455323128960755699810304000), (𝒜 174667655987674194051699442806528409600), (𝒜 178261769289487009875719089618000281600), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 45), ([(𝒝 369071206797483911103965248381182279679), (𝒝 353569460973800422745516468885239365631), (𝒝 337407399088272072810781455277254246399), (𝒝 320644367408145857552686783090881724415), (𝒝 303345009868615523146723772521615720447), (𝒝 285578269704633872979783174840458936319), (𝒝 267416316767595659735640100446782095359), (𝒝 248933434369209467990701740671419547647), (𝒝 230204899761643275633032565718329065471), (𝒝 211305890975547717025496939746453094399), (𝒝 192310449835691508521638694974534975487), (𝒝 173290526883650495366786069083679883263), (𝒝 154315128953531223772283319062494183423), (𝒝 135449584670971246625019635265683062783), (𝒝 116754937524696699657647667151225487359), (𝒝 98287470712668592575205937477098405887), (𝒝 80098362990268580647782248953440894975), (𝒝 62233470419405301099374574150610845695), (𝒝 44733225388966527819779407134473584639), (𝒝 27632641604754636381009003389495803903), (𝒝 10961411918528351774904915408078241791), (𝒜 5255915151712069998979579025679187968), (𝒜 20999694670334723790421020624350609408), (𝒜 36254894471458542695641193326170865664), (𝒜 51010767692241561968054811001467437056), (𝒜 65260500942378693486533325339842576384), (𝒜 79000849053331512284397765148729671680), (𝒜 92231765876938095151759362010246021120), (𝒜 104956039078487196190905111407568617472), (𝒜 117178935389916660052262564182810951680), (𝒜 128907861376155658787191966491209629696), (𝒜 140152043488373164762268754857900900352), (𝒜 150922230026841112070371247489168703488), (𝒜 161230416652119410977758046398604902400), (𝒜 171089596242641694140714061593806110720), (𝒜 180513533213030201420080356013870415872), (𝒜 189516561857655871782577232387791388672), (𝒜 198113407864200560141184051422993317888), (𝒜 206319031829887645984626098904005345280), (𝒜 214148493397710301377153299418057801728), (𝒜 221616834492163606480839550113306116096), (𝒜 228738980068497613346120800101935874048), (𝒜 235529654762868829940760246085778145280), (𝒜 242003313863142145246579758747753644032), (𝒜 248174087065789579500212275935465963520), (𝒜 254055733563696137714562293870582824960), (𝒜 259661607098666804624813061031910703104), (𝒜 265004629713622309065421690498537488384), (𝒜 261918744703633945437917528289729052672), (𝒜 249337591483797267148324366411328651264), (𝒜 235901736529815825940548396757188345856), (𝒜 221652618719603122951749028830630641664), (𝒜 206629905450017902293480713962305617920), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 45), ([(𝒝 127268314153643458745696656275516948479), (𝒝 121922784561840225978270826864419274751), (𝒝 116349555516783027212079691559495270399), (𝒝 110569091631383216471565846619908734975), (𝒝 104603684334776526444576978770621104127), (𝒝 98477107600990566513104051339022827519), (𝒝 92214248051226239757315900766641192959), (𝒝 85840721099736353757549373523994083327), (𝒝 79382484905274794163781454269085908991), (𝒝 72865463411639070996211842960221798399), (𝒝 66315188760165651831715649269234925567), (𝒝 59756471946565248081538588894512021503), (𝒝 53213108876018399432156381182389387263), (𝒝 46707627082230622052476754312218804223), (𝒝 40261076437847481525868514532875304959), (𝒝 33892865305233056808346614910804819967), (𝒝 27620641861210523958429221014927835135), (𝒝 21460218836725431101515938530177581055), (𝒝 15425538695660567835704044729443287039), (𝒝 9528675355535555640600030965655404543), (𝒝 3779867922290242488777661466397376511), (𝒜 1812418439512758411458107915106254848), (𝒜 7241409487414318293602782325860466688), (𝒜 12501921618969906538347123086305787904), (𝒜 17590248950081423376893666491436630016), (𝒜 22504041991864803266439389383778893824), (𝒜 27242181699752431337010625977495060480), (𝒜 31804652160287334828837765577514680320), (𝒜 36192414655344637203776545986541780992), (𝒜 40407285333359879898260590584901140480), (𝒜 44451818230017354209398226996277805056), (𝒜 48329194939720170402388675586710044672), (𝒜 52043121842241207376139720943697133568), (𝒜 55597735449636949776986122754614886400), (𝒜 58997516148628974100701291732711505920), (𝒜 62247210377877409844888225224580923392), (𝒜 65351761089976693591765185722100744192), (𝒜 68316246203256691450110599313613651968), (𝒜 71145824640852786212738329187796910080), (𝒜 73845689480252998828159110769916510208), (𝒜 76421027689004124923831401085933715456), (𝒜 78876985899676000733326509674204233728), (𝒜 81218641667996762046819636896417710080), (𝒜 83450979669235806181122732005787697152), (𝒜 85578872303668138708735990570911006720), (𝒜 87607064209321158660532176060741058560), (𝒜 89540160210889565100932875022178975744), (𝒜 91382616268599062077932622247387725824), (𝒜 93138733025758326461691112359286800384), (𝒜 94812651590547499524934133181805756416), (𝒜 96408351223953705602852103739341275136), (𝒜 97929648638107358958983804065438236672), (𝒜 99380198644040427271334804834815574016), (𝒜 100763495916658647101201437486397521920), (𝒜 102082877673299133431790118961298800640), (𝒜 103341527089229436891654491992234131456), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 36), ([(𝒝 253138974216170286545536535104669614079), (𝒝 242506619364061048717985433123597320191), (𝒝 231421366189147700311592546051974758399), (𝒝 219923919175924765031221768158179229695), (𝒝 208058616379333550356192479247270412287), (𝒝 195872744662867239642005976297420881919), (𝒝 183415803965331478257844479823351644159), (𝒝 170738743808067846310320747111658815487), (𝒝 157893195437417568303259840070635487231), (𝒝 144930722045556011543227766738937446399), (𝒝 131902107522490967513923278835996950527), (𝒝 118856701386562948346432096734631952383), (𝒝 105841834122724202636033469039817785343), (𝒝 92902313402167342857923898938966933503), (𝒝 80080007801562966388704133066690396159), (𝒝 67413520904000321072173139157663612927), (𝒝 54937955251754077902319862268408365055), (𝒝 42684762652116034431005728297898213375), (𝒝 30681674917429320700538247035318435839), (𝒝 18952707287590945513167354890471604223), (𝒝 7518225529144926613533399481845809151), (𝒜 3604932992786070569286672788024721408), (𝒜 14403294187666633764906072619297538048), (𝒜 24866547776663582180117033049374326784), (𝒜 34987322689409593465504878624596033536), (𝒜 44760945750102820798099267118226735104), (𝒜 54185191158898015765083037347432366080), (𝒜 63260027263642000204417440076760350720), (𝒜 71987366071336827922417097621983199232), (𝒜 80370819934004717484986113888176046080), (𝒜 88415468874725510125633382717247717376), (𝒜 96127641142199058559443526360353472512), (𝒜 103514708792698768423340454802544918528), (𝒜 110584899423374604538365141754209894400), (𝒜 117347124604292800514214057176538808320), (𝒜 123810825087627967895739763025753669632), (𝒜 129985832495317396349638030248674066432), (𝒜 135882246898582458271224283820015484928), (𝒜 141510329488664944639589817276621127680), (𝒜 146880409390430575816009846389859155968), (𝒜 152002803575961682325495499966723915776), (𝒜 156887748790343321770290691455622053888), (𝒜 161545344383575479492145531921817927680), (𝒜 165985504964749092566132837627138670592), (𝒜 170217921825964537940693819673668485120), (𝒜 174252032137905422415090865772701941760), (𝒜 178096994980012793491814943480740839424), (𝒜 181761673337611663315017361617378607104), (𝒜 185254621267875397319363176196802084864), (𝒜 188584075509726879581386001892492967936), (𝒜 191757950885100523554469069035778605056), (𝒜 194783838903320520449885883768883904512), (𝒜 197669009049503718220245371858542657536), (𝒜 190871515815434476611510522383943335936), (𝒜 174413653071482317305630472182987489280), (𝒜 157290844528592275530500923133047865344), (𝒜 139535987271598113083314889268356186112), (𝒜 121180398315805649080443911627958386688), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 36), ([(𝒝 32315241800433841695556724680231485439), (𝒝 30957935526211063447909138657502560255), (𝒝 29542813110251344915280944925193011199), (𝒝 28075070809918355696640375196565372927), (𝒝 26560368737294108590414269590886416383), (𝒝 25004743443772943232162397568955842559), (𝒝 23414513997750250659622877620212858879), (𝒝 21796184518581288780340342492950953983), (𝒝 20156346153343036838073415881222782975), (𝒝 18501581361446609853937502393676595199), (𝒝 16838373118065032710493094190937800703), (𝒝 15173021289202134396520614745721536511), (𝒝 13511567994885064828217444791633313791), (𝒝 11859733297516649018286047999842844671), (𝒝 10222862060262031014863540688131194879), (𝒝 8605882343392273158178595255986683903), (𝒝 7013275270941824834385731261361553407), (𝒝 5449055921034638404775218916169351167), (𝒝 3916764484288169793310382596680581119), (𝒝 2419466700723568581860765530830405631), (𝒝 959762425508767574971918764564545535), (𝒜 460198915228131425497169488766828544), (𝒜 1838697244620099026066797636106584064), (𝒜 3174416372007218864302895142338035712), (𝒜 4466415320513110682866875699243778048), (𝒜 5714097521369649286039915820295913472), (𝒜 6917178833186038218432401347381821440), (𝒜 8075655215308377289995074476661800960), (𝒜 9189770750927675751728082090486398976), (𝒜 10259986586058401502408954047040061440), (𝒜 11286951226821293841306280428902023168), (𝒜 12271472525454603476984056662265430016), (𝒜 13214491584693613163350093450868424704), (𝒜 14117058724000827420427280417239859200), (𝒜 14980311577525249019410075914873077760), (𝒜 15805455333801141426714045492207026176), (𝒜 16593745079056051148212277293220888576), (𝒜 17346470169244472696742390690589179904), (𝒜 18064940528597416832388410231740170240), (𝒜 18750474753623604435980441431650074624), (𝒜 19404389889430455948977855580096954368), (𝒜 20027992739498934152826336106128605184), (𝒜 20622572567713777860170520212002570240), (𝒜 21189395054285324056442915984251027456), (𝒜 21729697371200036096843031100165980160), (𝒜 22244684249785821994998409513853255680), (𝒜 22735524920769492232244034016202719232), (𝒜 23203350816064043667759431037298409472), (𝒜 23649253930399991338055057942513713152), (𝒜 24074285750261248794083393804066357248), (𝒜 24479456666818950085388437500521873408), (𝒜 24865735797769021374035579129106006016), (𝒜 25234051151807251198467958372772610048), (𝒜 25585290076780932091599222717819125760), (𝒜 25920299939812875770768301446051921920), (𝒜 26239888994545382206763379140086202368), (𝒜 26544827395916111387666010217526591488), (𝒜 26835848329065464347923902074007322624), (𝒜 27113649223008396213452881142803857408), (𝒜 27378893024660189440074371193532055552), (𝒜 27632209511964336527720967858747867136), (𝒜 27874196628790611274589122245177638912), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 29), ([(𝒝 129457198957760085684314883693719060479), (𝒝 124019731725615925363913217587441303551), (𝒝 118350648842565242947671543880509030399), (𝒝 112470766891925551166572266929705189375), (𝒝 106402760692608912601414199840318947327), (𝒝 100170813106674718642136134746395115519), (𝒝 93800238779748763393083072456907816959), (𝒝 87317093685003660930795311442352406527), (𝒝 80747782434967883976417277826712993791), (𝒝 74118674838751282893383926261638758399), (𝒝 67455742164401161413112812713193504767), (𝒝 60784222131372057832987615520152879103), (𝒝 54128319910069688017390190807025188863), (𝒝 47510950484732956204078982484746829823), (𝒝 40953525764282276751901720467954728959), (𝒝 34475787915059050377280623417562759167), (𝒝 28095688644473194295948841973014593535), (𝒝 21829312646265619112367420606781587455), (𝒝 15690842180434337102532451599688663039), (𝒝 9692558823528325250210480891724038143), (𝒝 3844877783634682544263747179812749311), (𝒜 1843590182513619666328469010590466048), (𝒜 7365954322417410066829992142347173888), (𝒜 12716941880973093841085950600102805504), (𝒜 17892783236667315171584489232233660416), (𝒜 22891088491810800618689116240477159424), (𝒜 27710719355414188699491965554109972480), (𝒜 32351659640325326669469599079407288320), (𝒜 36814887161484169746521743110325665792), (𝒜 41102249303221376023098940233068052480), (𝒜 45216344028022151026739951463307411456), (𝒜 49160407650458471431712937606194921472), (𝒜 52938210296243571296420611465850912768), (𝒜 56553959621209530139028977002899046400), (𝒜 60012213070145964747227398028572753920), (𝒜 63317798715602208860198574302735368192), (𝒜 66475744523900533698466754647914708992), (𝒜 69491215748371215376677155557152391168), (𝒜 72369460040349831219895863057926062080), (𝒜 75115759792944521151716154756885905408), (𝒜 77735391184237461353414233179193081856), (𝒜 80233589363613528809449438271848316928), (𝒜 82615519215564890506896377146066862080), (𝒜 84886251146676104169929987008812285952), (𝒜 87050741357522292947871940005823774720), (𝒜 89113816089051019250769112460752322560), (𝒜 91080159364230856341387132183032889344), (𝒜 92954303781244808595946972360866791424), (𝒜 94740623950066774238597707273007529984), (𝒜 96443332201701114334669256103942946816), (𝒜 98066476236353027683258309082964033536), (𝒜 99613938409696959984337910068487913472), (𝒜 101089436391775646780585740795606204416), (𝒜 102496524962328045412432686985689169920), (𝒜 103838598735415395195479225877020016640), (𝒜 105118895633663364269568337256283897856), (𝒜 106340500953527683065365998981554896896), (𝒜 107506351887778869416413623691832721408), (𝒜 102253868022867515082311539878025756672), (𝒜 82784715763209596511410667807351767040), (𝒜 62799846981043538580656720283556642816), (𝒜 42324810944888548976020167434681974784), (𝒜 21383858595271493623061390410366582784), (𝒜 0)], 29), ([(𝒝 1234849705399785093859420441490772459519), (𝒝 1182983491208598818616468067951939944447), (𝒝 1128907971389061823705931313315420569599), (𝒝 1072821708492998267953293084153687834623), (𝒝 1014940990171299546940881333452560924671), (𝒝 955496488803178088087711892057337364479), (𝒝 894729672479593525083918875392779223039), (𝒝 832889080571512824995650269655148265471), (𝒝 770226578006220709681065479876754014207), (𝒝 706993697732621565837895591391762841599), (𝒝 643438171147310309887789600198184927231), (𝒝 579800732567762539602790928701137616895), (𝒝 516312267165179915244501620706179547135), (𝒝 453191353448633101582506231161920946175), (𝒝 390642232585359525335130289883620311039), (𝒝 328853218616500974196597121287121272831), (𝒝 267995546983462235422709006143758270463), (𝒝 208222644297411452347514835322005356543), (𝒝 149669790478827692558397413906144296959), (𝒝 92454135452979287718354538623303417855), (𝒝 36675026469316830875898652958746738687), (𝒜 17585401291570390931795871633298685952), (𝒜 70261419204607144133729732030850138112), (𝒜 121302732190502830669751045206621290496), (𝒜 170673383067635168170102696696384323584), (𝒜 218350575386820223231963967234901016576), (𝒜 264323451364140309756321518388269547520), (𝒜 308591856595667117815192492950872391680), (𝒜 351165118136985506643813063153269342208), (𝒜 392060857580520148269812730543231467520), (𝒜 431303856037212138299812791837255532544), (𝒜 468924983648915004554685084576176406528), (𝒜 504960202406648082027889091207319519232), (𝒜 539449647757543688161836639121414553600), (𝒜 572436791670724763180849449601681326080), (𝒜 603967687544636447619892040628917239808), (𝒜 634090295498776170810187399986317099008), (𝒜 662853885188323849513558923234699640832), (𝒜 690308512235971372760123849251403857920), (𝒜 716504563654769446079872106034827886592), (𝒜 741492367174677203684860327076659462144), (𝒜 765321859166384610205238489946701955072), (𝒜 788042305766845990753779248942463057920), (𝒜 809702071919282781531050807709346562048), (𝒜 830348433193299188035118641687329505280), (𝒜 850027425516292576366375449205869117440), (𝒜 868783728245065002566232666162023366656), (𝒜 886660576345118885672958384401679384576), (𝒜 903699697784315400942140709246144086016), (𝒜 919941272604719871013087800914748637184), (𝒜 935423910489271343998809222940368830464), (𝒜 950184643953731347436067120361691414528), (𝒜 964258934631705467737251875386067779584), (𝒜 977680690399686883644690140206548910080), (𝒜 990482291366369550987918328234099343360), (𝒜 1002694623012303054353312573147152646144), (𝒜 1014347114967126397659340459831778607104), (𝒜 1025467784148064553134207463791465070592), (𝒜 1036083281137495123083700879830458302464), (𝒜 1046218938866797294847697202874171785216), (𝒜 1055898822794394423174123500592837951488), (𝒜 1065145781915692318992694330757371396096), (𝒝 11606126599821092992732925086671044607), (𝒝 11606126599821092992732925086671044607)], 27), ([(𝒝 1234849705399785093859420441490772459519), (𝒝 1182983491208598818616468067951939944447), (𝒝 1128907971389061823705931313315420569599), (𝒝 1072821708492998267953293084153687834623), (𝒝 1014940990171299546940881333452560924671), (𝒝 955496488803178088087711892057337364479), (𝒝 894729672479593525083918875392779223039), (𝒝 832889080571512824995650269655148265471), (𝒝 770226578006220709681065479876754014207), (𝒝 706993697732621565837895591391762841599), (𝒝 643438171147310309887789600198184927231), (𝒝 579800732567762539602790928701137616895), (𝒝 516312267165179915244501620706179547135), (𝒝 453191353448633101582506231161920946175), (𝒝 390642232585359525335130289883620311039), (𝒝 328853218616500974196597121287121272831), (𝒝 267995546983462235422709006143758270463), (𝒝 208222644297411452347514835322005356543), (𝒝 149669790478827692558397413906144296959), (𝒝 92454135452979287718354538623303417855), (𝒝 36675026469316830875898652958746738687), (𝒜 17585401291570390931795871633298685952), (𝒜 70261419204607144133729732030850138112), (𝒜 121302732190502830669751045206621290496), (𝒜 170673383067635168170102696696384323584), (𝒜 218350575386820223231963967234901016576), (𝒜 264323451364140309756321518388269547520), (𝒜 308591856595667117815192492950872391680), (𝒜 351165118136985506643813063153269342208), (𝒜 392060857580520148269812730543231467520), (𝒜 431303856037212138299812791837255532544), (𝒜 468924983648915004554685084576176406528), (𝒜 504960202406648082027889091207319519232), (𝒜 539449647757543688161836639121414553600), (𝒜 572436791670724763180849449601681326080), (𝒜 603967687544636447619892040628917239808), (𝒜 634090295498776170810187399986317099008), (𝒜 662853885188323849513558923234699640832), (𝒜 690308512235971372760123849251403857920), (𝒜 716504563654769446079872106034827886592), (𝒜 741492367174677203684860327076659462144), (𝒜 765321859166384610205238489946701955072), (𝒜 788042305766845990753779248942463057920), (𝒜 809702071919282781531050807709346562048), (𝒜 830348433193299188035118641687329505280), (𝒜 850027425516292576366375449205869117440), (𝒜 868783728245065002566232666162023366656), (𝒜 886660576345118885672958384401679384576), (𝒜 903699697784315400942140709246144086016), (𝒜 919941272604719871013087800914748637184), (𝒜 935423910489271343998809222940368830464), (𝒜 950184643953731347436067120361691414528), (𝒜 964258934631705467737251875386067779584), (𝒜 977680690399686883644690140206548910080), (𝒜 990482291366369550987918328234099343360), (𝒜 1002694623012303054353312573147152646144), (𝒜 1014347114967126397659340459831778607104), (𝒜 1025467784148064553134207463791465070592), (𝒜 1036083281137495123083700879830458302464), (𝒜 1046218938866797294847697202874171785216), (𝒜 1055898822794394423174123500592837951488), (𝒜 1065145781915692318992694330757371396096), (𝒜 1073981500032984946438578516324048175104), (𝒝 8498033202901463141183214518242639871)], 25)]⟩
-- subcell a ∈ [7709/12000, 3989/6000]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(𝒜 11850495838685577783), (𝒜 12264010351671233567)⟩, [(𝒝 32173986555034075135), (𝒝 30820336334517829631), (𝒝 29413092298284072959), (𝒝 27957029607984594943), (𝒝 26457324963089088511), (𝒝 24919482585797623807), (𝒝 23349254878499176447), (𝒝 21752560081497489407), (𝒝 20135399284965113855), (𝒝 18503775065972146175), (𝒝 16863613842440060927), (𝒝 15220693774331019263), (𝒝 13580579721065791487), (𝒝 11948566405063901183), (𝒝 10329630556278489087), (𝒝 8728392444439166975), (𝒝 7149086860709462015), (𝒝 5595543304398700543), (𝒝 4071174872217157631), (𝒝 2578975143485243391), (𝒝 1121522205725818879), (𝒜 299011129353437184), (𝒜 1680841916171681792), (𝒜 3022557470208819200), (𝒜 4323092534281633792), (𝒜 5581704121662046208), (𝒜 6797944861258416128), (𝒜 7971635576849825792), (𝒜 9102837731733536768), (𝒜 10191826268861759488), (𝒜 11239063277189201920), (𝒜 12245172822376185856), (𝒜 13210917193824337920), (𝒜 14137174745161924608), (𝒜 15024919438656798720), (𝒜 15875202148150018048), (𝒜 16689133729452392448), (𝒜 17467869828944494592), (𝒜 18212597373354377216), (𝒜 18924522660870225920), (𝒜 19604860959216107520), (𝒜 20254827505816436736), (𝒜 20875629799957069824), (𝒜 21468461074502123520), (𝒜 22034494835698696192), (𝒜 22574880363057774592), (𝒜 23090739065124814848), (𝒜 23583161593463046144), (𝒜 24053205623380115456), (𝒜 24501894216857681920), (𝒜 24930214690290663424), (𝒜 25339117916571828224), (𝒜 25729517998338736128), (𝒜 26102292255172722688), (𝒜 26458281474116288512), (𝒜 26798290378864721920), (𝒜 27123088277853175808), (𝒜 27433409856661356544), (𝒜 27729956084721385472), (𝒜 28013395210223484928), (𝒜 28284363820519915520), (𝒜 28543467949035356160), (𝒜 28791284212292386816), (𝒜 29028360962992766976)], [(𝒝 35771196089542115327), (𝒝 34268158613275017215), (𝒝 32645620881753636863), (𝒝 30914613534611472383), (𝒝 29087046781341007871), (𝒝 27175541024258785279), (𝒝 25193246172167274495), (𝒝 23153654930190893055), (𝒝 21070415379331809279), (𝒝 18957147944224030719), (𝒝 16827271414477225983), (𝒝 14693842072851447807), (𝒝 12569409239971266559), (𝒝 10465889722029834239), (𝒝 8394462796556795903), (𝒝 6365486539308269567), (𝒝 4388435522830204927), (𝒝 2471859235873357823), (𝒝 623360003922722815), (𝒜 1150411254431481856), (𝒜 2843743419287732224), (𝒜 4451839891218628608), (𝒜 5970781912233410560), (𝒜 7397482747167506432), (𝒜 8729634900631617536), (𝒜 9965652397969637376), (𝒜 11104609969561927680), (𝒜 12146180761384386560), (𝒜 13090573965254983680), (𝒜 13938473531328167936), (𝒜 14690978902176694272), (𝒜 15349047321253904384), (𝒜 15875277879043424256), (𝒜 16311233884484272128), (𝒜 16659219156691845120), (𝒜 16921699278802386944), (𝒜 17101264250464108544), (𝒜 17200595087352922112), (𝒜 17222434215962869760), (𝒜 17169559467092606976), (𝒜 17044761441300643840), (𝒜 16850823999368724480), (𝒜 16590507622340231168), (𝒜 16266535382412165120), (𝒜 15881581271176970240), (𝒜 15438260639344099328), (𝒜 14939122514268258304), (𝒜 14386643575653793792), (𝒜 13783223585239728128), (𝒜 13131182082476736512), (𝒜 12432756174481260544), (𝒜 11690099264809074688), (𝒜 10905280581260541952), (𝒜 10080285377525972992), (𝒜 9217015697622695936), (𝒜 8317291605144895488), (𝒜 7382852790906781696), (𝒜 6415360483901046784), (𝒜 5416399600124690432), (𝒜 4387481072699441152), (𝒜 3330044314867728384), (𝒜 2245459774390927360), (𝒜 1135031544251940864), (𝒜 0)], [((𝒜 9884088759207591936), (𝒜 10254590278178439168)), ((𝒜 9873934724630577152), (𝒜 10250916750606467072)), ((𝒜 9857029969761271808), (𝒜 10239903685844926464)), ((𝒜 9833402287668592640), (𝒜 10221573558669148160)), ((𝒜 9803090269690658816), (𝒜 10195963565878280192)), ((𝒜 9766142993647009792), (𝒜 10163125241056854016)), ((𝒜 9722619633298571264), (𝒜 10123123928458067968)), ((𝒜 9672588995799810048), (𝒜 10076038128390373376)), ((𝒜 9616128995682680832), (𝒜 10021958728921645056)), ((𝒜 9553326074281066496), (𝒜 9960988141382795264)), ((𝒜 9484274574209056768), (𝒜 9893239357672783872)), ((𝒜 9409076078758068224), (𝒜 9818834948809818112)), ((𝒜 9327838726295912448), (𝒜 9737906023821213696)), ((𝒜 9240676509398597632), (𝒜 9650591167577849856)), ((𝒜 9147708567690674176), (𝒜 9557035375273181184)), ((𝒜 9049058483755810816), (𝒜 9457388999418052608)), ((𝒜 8944853589315026944), (𝒜 9351806724081713152)), ((𝒜 8835224289339768832), (𝒜 9240446578190188544)), ((𝒜 8720303410005409792), (𝒜 9123468998334218240)), ((𝒜 8600225575669334016), (𝒜 9001035949223706624)), ((𝒜 8475126619202125824), (𝒜 8873310107358724096)), ((𝒜 8345143028708540416), (𝒜 8740454112329465856)), ((𝒜 8210411433406496768), (𝒜 8602629887741657088)), ((𝒜 8071068129620393984), (𝒜 8459998032388161536)), ((𝒜 7927248648214151168), (𝒜 8312717281146699776)), ((𝒜 7779087363094872064), (𝒜 8160944033456193536)), ((𝒜 7626717140619362304), (𝒜 8004831946855153664)), ((𝒜 7470269028594876416), (𝒜 7844531592159559680)), ((𝒜 7309871983783575552), (𝒜 7680190165968486400)), ((𝒜 7145652635830321152), (𝒜 7511951256756158464)), ((𝒜 6977735085936082944), (𝒜 7339954659534045184)), ((𝒜 6806240737928151040), (𝒜 7164336234939023360)), ((𝒜 6631288159579668480), (𝒜 6985227808167428096)), ((𝒜 6452992971678679040), (𝒜 6802757103292252160)), ((𝒜 6271467762715983872), (𝒜 6617047708903407616)), ((𝒜 6086822026708779008), (𝒜 6428219071161958400)), ((𝒜 5899162122046144512), (𝒜 6236386510476673024)), ((𝒜 5708591248923688960), (𝒜 6041661258598449152)), ((𝒜 5515209443723182080), (𝒜 5844150512827498496)), ((𝒜 5319113587870924800), (𝒜 5643957504648937472)), ((𝒜 5120397429815902208), (𝒜 5441181580280201216)), ((𝒜 4919151618047344640), (𝒜 5235918290831802368)), ((𝒜 4715463743792742400), (𝒜 5028259489933950976)), ((𝒜 4509418391953473536), (𝒜 4818293437470081024)), ((𝒜 4301097198734540800), (𝒜 4606104907303354368)), ((𝒜 4090578915179888640), (𝒜 4391775298274721792)), ((𝒜 3877939475086573568), (𝒜 4175382746710933504)), ((𝒜 3663252066760916992), (𝒜 3957002239972737024)), ((𝒜 3446587207358349312), (𝒜 3736705729868857344)), ((𝒜 3228012819404292096), (𝒜 3514562245298225152)), ((𝒜 3007594308623663104), (𝒜 3290638003734577152)), ((𝒜 2785394642525356032), (𝒜 3064996520681013248)), ((𝒜 2561474429255155712), (𝒜 2837698717094510592)), ((𝒜 2335891996331212800), (𝒜 2608803024243523584)), ((𝒜 2108703468741984256), (𝒜 2378365485747011584)), ((𝒜 1879962846255644672), (𝒜 2146439856711008256)), ((𝒜 1649722079521538048), (𝒜 1913077699811737600)), ((𝒜 1418031144879783936), (𝒜 1678328478107172864)), ((𝒜 1184938117509939200), (𝒜 1442239644677701632)), ((𝒜 950489243052933120), (𝒜 1204856729028788224)), ((𝒜 714729007219736576), (𝒜 966223420154970112)), ((𝒜 477700203621646336), (𝒜 726381646449737728)), ((𝒜 239443999587303424), (𝒜 485371652410966016)), ((𝒜 0), (𝒜 243232072175452160))], [(𝒜 326469758008426496), (𝒜 239212571012366336)], [(0, 8, 63), (8, 8, 67), (16, 8, 68), (24, 8, 64), (32, 8, 56), (40, 8, 44), (48, 8, 35), (56, 6, 28)], [27, 25], [([(𝒝 659862099474263303202253939575040770047), (𝒝 632135951816369850269614568286040621055), (𝒝 602205413533057687719157945022728372223), (𝒝 570273964010615272548854222194206572543), (𝒝 536561307835414725003030453438646321151), (𝒝 501300250339096545631456761737621012479), (𝒝 464733364523932516907399166048952385535), (𝒝 427109546868214798511368172444367978495), (𝒝 388680560029287646818402535714827796479), (𝒝 349697656494549848226905161423409643519), (𝒝 310408369241709912438846514324144390143), (𝒝 271053544177396518449733376504106057727), (𝒝 231864675407470040744370042861214760959), (𝒝 193061589205951551261036519205204131839), (𝒝 154850506844359384292731430761465380863), (𝒝 117422501095262744433982700658138021887), (𝒝 80952346973624560457895368544273563647), (𝒝 45597754710391084133818643367365443583), (𝒝 11498962458149049954203003881212870655), (𝒜 21221341990012709076421484600199479296), (𝒜 52457807066896511023328084320514473984), (𝒜 82121951130441012210799682522110230528), (𝒜 110141485854903850394864397512039464960), (𝒜 136459471026680852650270201147515994112), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 63), ([(𝒝 659862099474992476480941188773834653695), (𝒝 632135951816369850269614568286040621055), (𝒝 603238420666297956751743401373267394559), (𝒝 573375768049571215179020983421248733183), (𝒝 542618054706202197913911867999919276031), (𝒝 511078167723114451433236710465353023487), (𝒝 478874084159536295297213413356132630527), (𝒝 446127182274433102574994399256104665087), (𝒝 388680560029287646818402535714827796479), (𝒝 349697656494549848226905161423409643519), (𝒝 310408369241709912438846514324144390143), (𝒝 271053544177396518449733376504106057727), (𝒝 231864675407470040744370042861214760959), (𝒝 193061589205951551261036519205204131839), (𝒝 154850506844359384292731430761465380863), (𝒝 117422501095262744433982700658138021887), (𝒝 80952346973624560457895368544273563647), (𝒝 45597754710391084133818643367365443583), (𝒝 11498962458149049954203003881212870655), (𝒜 21221341990012709076421484600199479296), (𝒜 52457807066896511023328084320514473984), (𝒜 82121951130441012210799682522110230528), (𝒜 110141485854903850394864397512039464960), (𝒜 136459471026680852650270201147515994112), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 63), ([(𝒝 582288571984152981991227023848690941951), (𝒝 557790051960152071001169476073421799423), (𝒝 532321584790560380107056640527402270719), (𝒝 505969591909490777544538213544108228607), (𝒝 478827761829451421307561962329901891583), (𝒝 450995710607634355016989310650371014655), (𝒝 422577545895319452655997303580981723135), (𝒝 393680376697765696111901384070823673855), (𝒝 388680560029287646818402535714827796479), (𝒝 349697656494549848226905161423409643519), (𝒝 310408369241709912438846514324144390143), (𝒝 275465896254518725005197728072071118847), (𝒝 245782920278465046612654761916462268415), (𝒝 216246552392926329781580955116044812287), (𝒝 186946862038710234183817424529696751615), (𝒝 157967467397804727034852117724981624831), (𝒝 80952346973624560457895368544273563647), (𝒝 45597754710391084133818643367365443583), (𝒝 11498962458149049954203003881212870655), (𝒜 21221341990012709076421484600199479296), (𝒜 52457807066896511023328084320514473984), (𝒜 82121951130441012210799682522110230528), (𝒜 110141485854903850394864397512039464960), (𝒜 136459471026680852650270201147515994112), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 67), ([(𝒝 644892730798862794573801228537253855231), (𝒝 617760277512043801918009895840366198783), (𝒝 589553594206732151046491976014254571519), (𝒝 560368393828924175814420182572600393727), (𝒝 530308437715494462403238747301262393343), (𝒝 499484052041890845375049344046382186495), (𝒝 468010537486782252527796569634741682175), (𝒝 436006518770312589474096542426591133695), (𝒝 403592281248557546372453934971718991871), (𝒝 370888140080844477960688652969639411711), (𝒝 338012883898812103516798849429259943935), (𝒝 305082329663800196079966199608212717567), (𝒝 272208018958703177245847706079284166655), (𝒝 239496078762660170044466343684612292607), (𝒝 207046262240061903693269918582210297855), (𝒝 174951177696001688566835358928377741311), (𝒝 80952346973624560457895368544273563647), (𝒝 45597754710391084133818643367365443583), (𝒝 11498962458149049954203003881212870655), (𝒜 21221341990012709076421484600199479296), (𝒜 52457807066896511023328084320514473984), (𝒜 82121951130441012210799682522110230528), (𝒜 110141485854903850394864397512039464960), (𝒜 136459471026680852650270201147515994112), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 67), ([(𝒝 519356874974341152078401931346756763647), (𝒝 497506068667416577143756943144859467775), (𝒝 474790143684527296336917728454802145279), (𝒝 451286181335716402309592921687868833791), (𝒝 427077744609196817833393453233776623615), (𝒝 402253683409723213282604049767956742143), (𝒝 376906853800476415279407531618587377663), (𝒝 351132788822854373531166939543653842943), (𝒝 325028358892126399803696307420274884607), (𝒝 298690458425264584270122294606318010367), (𝒝 272214752467886575850295802784649314303), (𝒝 245694512865429269455313310063947415551), (𝒝 219219568336926259098275802118707216383), (𝒝 192875387013128351539427832332248154111), (𝒝 166742303947064589560977648821609693183), (𝒝 140894900162264812043648042699763744767), (𝒝 115401534234720103371102568541205823487), (𝒝 90324022464086277745907593461830254591), (𝒝 65717459522526561858279607728944971775), (𝒝 41630168175333861173765670722345107455), (𝒝 18103764262590447408298367813251235839), (𝒜 4826678393052655876371653949351002112), (𝒜 27132379241086669633177501725838278656), (𝒜 48790534535496888181310174910847385600), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 68), ([(𝒝 601769807611764595519566940421534777343), (𝒝 576451657143207558556035247654859440127), (𝒝 550131108662258087302388597665919139839), (𝒝 522897474946603752191082698152635006975), (𝒝 494847578982063002347550095534245019647), (𝒝 466084369612998749398343038534923845631), (𝒝 436715437550092685095684762177940488191), (𝒝 406851475272279359366363432263228588031), (𝒝 376604724850413741612638826814425268223), (𝒝 346087456165707723979934558864491413503), (𝒝 315410514648096834789233377242997850111), (𝒝 284681972767954990837552190822868320255), (𝒝 254005913504781650517711863867718500351), (𝒝 223481367300026907530083682686322343935), (𝒝 193201416986970202682936112890356170751), (𝒝 163252478304660445187287311659726536703), (𝒝 133713757150053945425923501363103268863), (𝒝 104656878997932352009593142284308709375), (𝒝 76145681089825848124515157493183152127), (𝒝 48236154176169800271971998622094983167), (𝒝 20976517809427334833715996456931819519), (𝒜 5592588580125481543410748580677287936), (𝒜 31437817467545450023596154600730656768), (𝒜 56532746547644495553304419030060236800), (𝒜 161033340868874361289444027771362738176), (𝒜 183833839312895790263160903767074799616), (𝒜 204843898146872493786447017237419130880), (𝒜 224057487978272402237889260760816680960), (𝒜 241478467715023916044165930162197626880), (𝒜 257119454010585328110083771513308184576), (𝒜 271000728000719989681410429194235543552), (𝒜 283139947710427928954516895033976684544), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 68), ([(𝒝 437967795984851067391525818609833082879), (𝒝 419541257433284877032353260510967234559), (𝒝 400385174058043609569801048106519756799), (𝒝 380564547658656473364517455658504683519), (𝒝 360149845960760738541364424918129704959), (𝒝 339215995087093856956161240525847920639), (𝒝 317841299508617430720065292870709411839), (𝒝 296106321161835827268519986494848368639), (𝒝 274092749775557842675411957322329620479), (𝒝 251882295318957563763636175592572846079), (𝒝 229555631046209245789869525247973130239), (𝒝 207191412052762341987070836804283269119), (𝒝 184865389884397832549367141868020695039), (𝒝 162649638851971283324104907516773662719), (𝒝 140611904599780161782362472065311703039), (𝒝 118815080463932267830461312715016110079), (𝒝 97316812460695234998942336199981793279), (𝒝 76169229578479072539559102825124331519), (𝒝 55418792533027705953878153491969474559), (𝒝 35106251367386724389100875565875855359), (𝒝 15266700250204210230734454616647270399), (𝒜 4070283459398536246784663715808542720), (𝒜 22880429447729829742163799955587727360), (𝒜 41144507572928637990283669915303936000), (𝒜 58848017041321415555471837521887887360), (𝒜 75980843959835375066317780024966512640), (𝒜 92536898497772729054662121947911946240), (𝒜 108513741622145320576035708873327247360), (𝒜 123912210000948567774217282340194877440), (𝒜 138736046290026352399330448682034135040), (𝒜 152991540666714834467543162157635993600), (𝒜 166687188213254862403717216090959380480), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 64), ([(𝒝 534906508078826661095060271421636739071), (𝒝 512401484917399791242117394534041124863), (𝒝 489005441279817827986564840895199313919), (𝒝 464797766303646975907781470307471065087), (𝒝 439864524867169273723770706849509146623), (𝒝 414297227056388310221742076483931734015), (𝒝 388191509060797979728001068578212151295), (𝒝 361645764197292088502756566177431945215), (𝒝 334759763197836807995357375812979392511), (𝒝 307633301514716148478451533044516913151), (𝒝 280364908421272388112229905999127904255), (𝒝 253050648337846900834911312519760969727), (𝒝 225783039470588065286541596441104613375), (𝒝 198650108880607178593314320546757869567), (𝒝 171734596866074387558312678941656088575), (𝒝 145113317419039497782158060994011594751), (𝒝 118856675782876708523373839549655416831), (𝒝 93028339047759572550812980096991756287), (𝒝 67685051429699546948077048479942180863), (𝒝 42876582485795144778056620433823760383), (𝒝 18645794041453557616022137654225141759), (𝒜 4971189964463017003764865927445741568), (𝒜 27944727286872143455570488096859357184), (𝒜 50251331431727805092542711299728998400), (𝒜 71873292035438437700156695100400861184), (𝒜 92798256620775705398816438748830498816), (𝒜 113018787448930480284643337384184774656), (𝒜 132531905637366775112950823562650845184), (𝒜 151338633040111194869624291487106727936), (𝒜 169443540703224077853272496039710949376), (𝒜 186854311056383879944391722702565539840), (𝒜 203581319462388855516325703577619136512), (𝒜 292847188133736626377516748903018397696), (𝒜 300889156993500675900592869959006158848), (𝒜 307308352251333928128722829678917713920), (𝒜 312150255888343124966224851112772501504), (𝒜 315462644965189811467820496679394607104), (𝒜 317294975491905143269159569222891732992), (𝒜 317697836308165675762741079714205532160), (𝒜 316722469347794274942530111349473673216), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 64), ([(𝒝 342274178121716390219044427426011545599), (𝒝 327873739559371519894790167705367347199), (𝒝 312903157810208921588999808211746815999), (𝒝 297413232128681226146499931765368422399), (𝒝 281459033419767569295276368676991795199), (𝒝 265099116849658058833173515302915276799), (𝒝 248394677781772897496146237048278220799), (𝒝 231408675800943934509895142318329036799), (𝒝 214204951867728881055259892528028057599), (𝒝 196847362760639321373776943051807129599), (𝒝 179398955059862289656473940623412428799), (𝒝 161921198143733032167943256108590694399), (𝒝 144473292250970770604366055389056204799), (𝒝 127111563841506890395313568267789926399), (𝒝 109888956499175221780225541018537164799), (𝒝 92854621702972578201995991045478809599), (𝒝 76053610123338385826224054912784793599), (𝒝 59526660843894604724018937439086182399), (𝒝 43310083162817918272485399102436147199), (𝒝 27435723456987452142868048016257843199), (𝒝 11931008007150347808052880445800447999), (𝒜 3180948322136996917190670833575526400), (𝒜 17881178150743589108282293268722483200), (𝒜 32154653019816996388353184439992320000), (𝒜 45990040481441580176772513915941683200), (𝒜 59379436474015471106024642714586316800), (𝒜 72318081762233939826494489901190348800), (𝒜 84804070228754372298502110123864883200), (𝒜 96838055734096007234350701957926092800), (𝒜 108422963183844828344380275131469004800), (𝒜 119563708385276420078463674568671232000), (𝒜 130266930290657865006360481326799257600), (𝒜 140540738307817327472798683556216832000), (𝒜 150394476562192943569955298105674956800), (𝒜 159838506285650732117208986667712512000), (𝒜 168884006912844910338498286028901580800), (𝒜 177542795980250366390619139956591820800), (𝒜 185827167516598456180709479335277363200), (𝒜 193749748318063164680836040195938713600), (𝒜 201323371258812096096690888750661632000), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 56), ([(𝒝 449485251167657946674375072606282842111), (𝒝 430574140841893848095641491898676281343), (𝒝 410914300492338230329333676165635768319), (𝒝 390572441302908247351050979761610293247), (𝒝 369620884123784348398438036127879266303), (𝒝 348136525446915058413219411318995419135), (𝒝 326199728954562859833988188868513366015), (𝒝 303893175160217998025035574288723214335), (𝒝 281300702027785722362597556174666596351), (𝒝 258506168293807443700288106062562721791), (𝒝 235592368716818973849597738438598066175), (𝒝 212640026824115768276623579082221682687), (𝒝 189726886237246841409563109727137693695), (𝒝 166926916640774960581140676811138531327), (𝒝 144309645219624962692286574755521232895), (𝒝 121939619246989884506447408245235515391), (𝒝 99876000684864229368220286725046403071), (𝒝 78172289383381725841109100817912168447), (𝒝 56876167858647530326208385313715257343), (𝒝 36029457777691410154703411682438283263), (𝒝 15668176197826522383347618386238504959), (𝒜 4177321711422354684256936741545443328), (𝒜 23482127387951713434614576455104856064), (𝒜 42226504985373672969943905842128486400), (𝒜 60395572375490137638794953219127640064), (𝒜 77978949695192948887655561632138919936), (𝒜 94970386966502314352349536400573464576), (𝒜 111367381015976399857743703892572504064), (𝒜 127170790513881631735290298768824467456), (𝒜 142384456538528889900687501564571549696), (𝒜 157014834683150720588468599338450288640), (𝒜 171070643429356328098297749283224420352), (𝒜 184562532307397939636297102432812400640), (𝒜 197502772317654698970005691025625972736), (𝒜 209904970156761628482741004734289674240), (𝒜 221783807011073593387742692456284553216), (𝒜 233154802042391660448220774348426838016), (𝒜 244034100157183798198360073510441713664), (𝒜 254438283262624108938320294077081321472), (𝒜 264384203894010704744889477977750896640), (𝒜 314420352105105727191613321298512445440), (𝒜 310842837747477703442693668474642759680), (𝒜 306040848162237803181445695991067967488), (𝒜 300064615165298341837769063498954833920), (𝒜 292963465195220383164416340975775907840), (𝒜 284785642957204197671183081802246914048), (𝒜 275578169706498930322966057929108619264), (𝒜 265386732119763213930461362457644367872), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 56), ([(𝒝 235722845487333063024912403771974221823), (𝒝 225805321551378048258699264811899813887), (𝒝 215495142303037480485286837836463472639), (𝒝 204827292983891432798687462942253776895), (𝒝 193839700704002610721842252101145591807), (𝒝 182572692170071650807856594313461891071), (𝒝 171068412381979063780046920770578808831), (𝒝 159370221351773398066362922847774441471), (𝒝 147522086091409487055103663512490082303), (𝒝 135567984506603175283060253280052445183), (𝒝 123551336522753123989801860699260977151), (𝒝 111514475852706257219301770829313867775), (𝒝 99498173462011316522621590602296328191), (𝒝 87541221156360792163922646801429037055), (𝒝 75680080968327791668658340878291566591), (𝒝 63948603323184301519938300956727312383), (𝒝 52377814435894505250916583758305951743), (𝒝 40995771148977501270624246981298487295), (𝒝 29827479529589229667490263336262565887), (𝒝 18894872048994700609760815340457033727), (𝒝 8216837076086736689887802717812817919), (𝒜 2190706275176989315222724941820461056), (𝒜 12314695246628586620238909073499619328), (𝒜 22144779799292211448397783035071692800), (𝒜 31673155322011770763445303875708387328), (𝒜 40894378319452839271465103938312732672), (𝒜 49805171125463295992788663565604093952), (𝒜 58404221004719958137481681098745315328), (𝒜 66691978268324272464715496862055923712), (𝒜 74670457286952091400599951002872840192), (𝒜 82343043557240137656215272919694049280), (𝒜 89714309298828347873429232259960930304), (𝒜 96789839428168679398416077812955873280), (𝒜 103576069206749320614518436707300278272), (𝒜 110080134373151589360582430644743700480), (𝒜 116309734158915805516471074531659743232), (𝒜 122273007253731614240558907673471352832), (𝒜 127978420505583170760715652863809814528), (𝒜 133434669938049740992990483834464108544), (𝒜 138650593499793326634943918258813665280), (𝒜 143635094854817638885566183064133959680), (𝒜 148397077445135862618230004242630836224), (𝒜 152945388019257048355126303367224098816), (𝒜 157288768802692401459412872092901703680), (𝒜 161435817493812001818939437593476988928), (𝒜 165394954293703665824248193673517334528), (𝒜 169174395206711044504590284373394194432), (𝒜 172782130896020368526418322878099357696), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 44), ([(𝒝 350129006014868512117254787309085130751), (𝒝 335398092722838056987354914393134465023), (𝒝 320083952065009495251255017513649438719), (𝒝 304238549084627985249918436665152503807), (𝒝 287918218505295805874497453354788061183), (𝒝 271182859271910539188980750321824301055), (𝒝 254095071116314693087353658671456321535), (𝒝 236719258478765063938006720546137440255), (𝒝 219120727401878623640325455800059297791), (𝒝 201364800109231413679989027321289900031), (𝒝 183515970032886173760634887438279376895), (𝒝 165637117207950951491666276608584450047), (𝒝 147788800455580035128907933261880098815), (𝒝 130028638867977041362953288778921279487), (𝒝 112410791027844086437113176234200662015), (𝒝 94985536388278549914025138209404485631), (𝒝 77798959484631066569658558319178022911), (𝒝 60892734319108840828043907122497323007), (𝒝 44304003449615200033877421489100161023), (𝒝 28065344093464790635210918072988729343), (𝒝 12204811935341096212175214025543516159), (𝒜 3253947698673405994620474225472831488), (𝒜 18291532147272466066133733325766918144), (𝒜 32892568064477100126345461827528294400), (𝒜 47045462934760160212644373669970182144), (𝒜 60742131306723210188640731857059577856), (𝒜 73977704725679483744148163458599223296), (𝒜 86750233330923217015562987992613126144), (𝒜 99060385988376255863553504460748619776), (𝒜 110911154727092990812583277968874274816), (𝒜 122307568166891037717947986080107069440), (𝒜 133256417616922053250567383532586401792), (𝒜 143765998587287984616368801551157821440), (𝒜 153845869641155023697594364064123846656), (𝒜 163506629789626627668090500016022487040), (𝒜 172759715023477120451205206094943092736), (𝒜 181617214079058753679935766436077633536), (𝒜 190091703119970106366799949482367647744), (𝒜 198196098713910824101206367549691789312), (𝒜 205943528235844668616275893041957437440), (𝒜 213347216670482242714813522667781488640), (𝒜 220420388672802331452317071052428541952), (𝒜 227176184688549739943672899264963411968), (𝒜 233627589911086902133265846409772400640), (𝒜 239787374861565928793670076485225938944), (𝒜 245668046416998369029131450557864607744), (𝒜 251281808152427232232469552304368910336), (𝒜 256640528934245211290071341401225822208), (𝒜 254255597987634673697911548184623054848), (𝒜 242227555260728787879730307050495803392), (𝒜 229343871281488029024537912092712239104), (𝒜 215644269334193184802024015100335095808), (𝒜 201166919934507756581190687355077394432), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 44), ([(𝒝 120971798678785407518892986285932150783), (𝒝 115882174435992803611770691012849041407), (𝒝 110591041428524214102907604309366538239), (𝒝 105116353909360098198613921959023476735), (𝒝 99477575883838963905503494582858416127), (𝒝 93695402818428145972361965929551101951), (𝒝 87791463318663617137393145646638170111), (𝒝 81788009528317876433026508233063268351), (𝒝 75707605100513776002467470478319550463), (𝒝 69572819278998450378526409132599148543), (𝒝 63405934954779411112203060287197151231), (𝒝 57228677579953827978363121566341922815), (𝒝 51061970612433068734769541206740303871), (𝒝 44925721815077015642456379642448183295), (𝒝 38838643322701173059794832663114678271), (𝒝 32818107006168240491232205523065503743), (𝒝 26880035365576383512667675280753557503), (𝒝 21038827033768192452229580363594203135), (𝒝 15307315000755656313495875695209873407), (𝒝 9696754902338155561758903231576014847), (𝒝 4216840156030438267497651939018014719), (𝒜 1124259627602805020805549369952567296), (𝒜 6319840705663813213276522238808424448), (𝒜 11364591489330065341208253111782604800), (𝒜 16254506690749256804180338116759912448), (𝒜 20986792735033287117517059731386007552), (𝒜 25559767540120611019555347172564140032), (𝒜 29972757416734712745759657079705960448), (𝒜 34225993462306112524426331452910600192), (𝒜 38320509441904801262424262331305295872), (𝒜 42258042775663811134152285853560340480), (𝒜 46040939904093200068460760939536318464), (𝒜 49672066978699273065966607226351124480), (𝒜 53154726543856059835253436342601777152), (𝒜 56492580625317996681244397098688839680), (𝒜 59689580430639664821133902757350080512), (𝒜 62749902695124803692561961229968474112), (𝒜 65677892563291186164334280516355227648), (𝒜 68478012791438746078656316078297186304), (𝒜 71154798971118072291241808919768596480), (𝒜 73712820418668163343731218208134266880), (𝒜 76156646336503577387861063435166941184), (𝒜 78490816832212894394302419666475155456), (𝒜 80719818372699055710877201701147770880), (𝒜 82848063254250848993119139021662978048), (𝒜 84879872682429510140511909069243547648), (𝒜 86819463070036901362821114677755379712), (𝒜 88670935185907185669974847199207489536), (𝒜 90438265810603919709215825846142500864), (𝒜 92125301581156975179466446570237460480), (𝒜 93735754733846241470400165879381753856), (𝒜 95273200480091550479930987789529645056), (𝒜 96741075777885455665282606060674220032), (𝒜 98142679283662363816246042085841436672), (𝒜 99481172294225303550221520437015216128), (𝒜 100759580510871562047574823775219220480), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 35), ([(𝒝 240449439825838813710012540992322797567), (𝒝 230333054755356220014672437405408034815), (𝒝 219816141048319307104399886459055636479), (𝒝 208934385452538661124624181063919337471), (𝒝 197726475573154703353905937455834464255), (𝒝 186233546727434380742581543150660091903), (𝒝 174498588985312486266270615493593268223), (𝒝 162565831791696494295201501243406024703), (𝒝 150480123762652868107933537963163516927), (𝒝 138286324626445224856157252016918233087), (𝒝 126028724942683107484301524658200510463), (𝒝 113750507278243928785601496461063749631), (𝒝 101493260117294702931109038387042975743), (𝒝 89296553099041627673308264938017390591), (𝒝 77197579374148524928445911410665324543), (𝒝 65230868119359754615743775384679743487), (𝒝 53428067671486416683032821573781291007), (𝒝 41817797454551888233234110095422390271), (𝒝 30425564944623932084049225398737698815), (𝒝 19273742391701335006512800489533341695), (𝒝 8381596904621653634032640208603709439), (𝒜 2234633200699093613941790009922158592), (𝒜 12561623238324945885400368915620560896), (𝒜 22588815635574425573236381150976409600), (𝒜 32308249287206921174497127304995536896), (𝒜 41714371547694371370874927931776303104), (𝒜 50803839028793756023550066493241688064), (𝒜 59575312672882355848512019784999632896), (𝒜 68029251820470278713749458287941648384), (𝒜 76167711233367348180604730007820959744), (𝒜 83994144292463096998936690891381800960), (𝒜 91513214897215002833109451271389052928), (𝒜 98730619949972818700252182255459368960), (𝒜 105652923748807733632249891793670242304), (𝒜 112287405114493670878218367886803599360), (𝒜 118641917659637130330639432373474689024), (𝒜 124724763266784734598061509737629876224), (𝒜 130544578556840459899700730925254967296), (𝒜 136110233921615604542816662045335748608), (𝒜 141430744523813615632759625803062312960), (𝒜 146515192559170183483155563163691253760), (𝒜 151372659996979231207318148635969978368), (𝒜 156012170976241302055423545394606374912), (𝒜 160442643017117221697617894487894261760), (𝒜 164672846214642128875607539051288068096), (𝒜 168711369607483873738562342637111607296), (𝒜 172566593943117115915414507698650087424), (𝒜 176246670109433073242590538021650563072), (𝒜 179759502549196596243465117683027017728), (𝒜 183112737025545438280703290438016040960), (𝒜 186313752160139765625654569013149171712), (𝒜 189369654217353146513840215103857754112), (𝒜 192287274662312496885107335992981848064), (𝒜 185948444549178292473098800634445955072), (𝒜 170023929697409374830634738587665432576), (𝒜 153426949626520804848642237131661508608), (𝒜 136189595967729698674670904865756020736), (𝒜 118342512987112076079822240961678802944), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 35), ([(𝒝 30739039857319778441669295542886203391), (𝒝 29445761885373584557932988826810056703), (𝒝 28101280360065158524633847845481349119), (𝒝 26710157472781272893737426846763450367), (𝒝 25277339044303448425866070102128984063), (𝒝 23808083810763189708952263003499134975), (𝒝 22307887619745551336183114323833389055), (𝒝 20782404760446893014949451015364018175), (𝒝 19237368676861973852649791368810463231), (𝒝 17678514233568073185101233352733622271), (𝒝 16111503532660861755019427119015919615), (𝒝 14541857030521305215601199137222033407), (𝒝 12974891396106259189059446714910375935), (𝒝 11415665209371576699458812737799323647), (𝒝 9868933240141228298830098802342363135), (𝒝 8339109695996458935683575707045199871), (𝒝 6830240498139492763539537341555146751), (𝒝 5345984351769998071827590616677613567), (𝒝 3889602130874932406836927068534472703), (𝒝 2463953902356130688890968801410023423), (𝒝 1071502772082843222498652334703247359), (𝒜 285675354754550749060669252879515648), (𝒜 1605877051222021186946297817909428224), (𝒜 2887752637953762321870078421132902400), (𝒜 4130284367803111111470383629781172224), (𝒜 5332762390947484173648578958931787776), (𝒜 6494759288863739470270793438269014016), (𝒜 7616103876517443859257952803670196224), (𝒜 8696854875967831558232535928296964096), (𝒜 9737274967823413087082479480456871936), (𝒜 10737805632059699065857619024664330240), (𝒜 11699043101262707488987727038074847232), (𝒜 12621715667037189678929798511187722240), (𝒜 13506662508797295069667879166542872576), (𝒜 14354814150490369827220631691554979840), (𝒜 15167174597412121889280103283746144256), (𝒜 15944805161656587570346723991466541056), (𝒜 16688809948246395238438187972977229824), (𝒜 17400322947460894426421494947776561152), (𝒜 18080496657080334502637616549320458240), (𝒜 18730492144383198532519930463980093440), (𝒜 19351470447699669629653327987020398592), (𝒜 19944585212339200846091399370771529728), (𝒜 20510976453466105391915885340854845440), (𝒜 21051765339426763595953486927467905024), (𝒜 21568049892334008573319715014861389824), (𝒜 22060901506368855217187841353875193856), (𝒜 22531362190478973223718782837633056768), (𝒜 22980442448084019688646964552958738432), (𝒜 23409119713017906880525194318042890240), (𝒜 23818337267766417329124081529077628928), (𝒜 24209003576678538433989520336541974528), (𝒜 24581991973786457003644726769684054016), (𝒜 24938140650575463539499211540278542336), (𝒜 25278252895328368006060075054807384064), (𝒜 25603097541391367191615711962453770240), (𝒜 25913409586356701873216531422014078976), (𝒜 26209890949126419289407991840734445568), (𝒜 26493211336181433271847211351024861184), (𝒜 26764009192114821833656839061284847616), (𝒜 27022892712742180689128035316075069440), (𝒜 27270440902644251118121128742638059520), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 28), ([(𝒝 123102672384956719912775240266232627199), (𝒝 117923396284526979268469753901377126399), (𝒝 112539061916703257794905033085550591999), (𝒝 106967939792023626080057819585629388799), (𝒝 101229836767116277701004638365836902399), (𝒝 95345812851472738443426830055217561599), (𝒝 89337877630554394338792092487752089599), (𝒝 83228675211455680850688177300150681599), (𝒝 77041166697743932003057589898392371199), (𝒝 70798318882087553134931601255510835199), (𝒝 64522807160417219466694235747096985599), (𝒝 58236739670672042065216393437826252799), (𝒝 51961408429772946793726882273139097599), (𝒝 45717071868494901284274589219474636799), (𝒝 39522771729020582848615628351838617599), (𝒝 33396185881323662477260101942194995199), (𝒝 27353517294480747423202028356318003199), (𝒝 21409418227952071015828477757410508799), (𝒝 15576947720145089341801421966042726399), (𝒝 9867559670740790724509364228875878399), (𝒝 4291118243235471902927479191371775999), (𝒜 1144063047123167084444816534981836800), (𝒜 6431162373473748949224317547603558400), (𝒜 11564774585311744862744798392483840000), (𝒜 16540823843113606702231391492793958400), (𝒜 21356467364197845045720745583942041600), (𝒜 26009993437246544834297938319088025600), (𝒜 30500716506194557451873811513632358400), (𝒜 34828871739168578909608323615136153600), (𝒜 38995511110629797570994514981132697600), (𝒜 43002402644727375695267359184912384000), (𝒜 46851934113657273096427393495806771200), (𝒜 50547022155129599229811497929539584000), (𝒜 54091027486621924819804938569357721600), (𝒜 57487676639124424382584724593311744000), (𝒜 60740990419258384250660903284480409600), (𝒜 63855219133982537668179103023995289600), (𝒜 66834784465935968089682236762646118400), (𝒜 69684227781228171915152584189621043200), (𝒜 72408164564185431493048338359517184000), (𝒜 75011244617972173202931954959253504000), (𝒜 77498117629821645950542741721264947200), (𝒜 79873403679646470139971773875932364800), (𝒜 82141668261812694205130310842056704000), (𝒜 84307401393584145446867752356046438400), (𝒜 86375000396967462453439340833302118400), (𝒜 88348755955324026096327071314319769600), (𝒜 90232841071021593501968422843239628800), (𝒜 92031302574149566567895789103952691200), (𝒜 93748054858833219890066872686608384000), (𝒜 95386875551028105329101335612411084800), (𝒜 96951402838187243741416385292324044800), (𝒜 98445134219053144646901398247152025600), (𝒜 99871426454679130474473256824445337600), (𝒜 101233496526947798377761424091276902400), (𝒜 102534423433771080718462404352016384000), (𝒜 103777150668772113635727551749527961600), (𝒜 104964489253148716152553491659541708800), (𝒜 99914937224442918376626037433525338112), (𝒜 80934740476331242466371594047698501632), (𝒜 61428475230476452671491877533116268544), (𝒜 41421421785999026074635615204026613760), (𝒜 20937636412402890818173439223187636224), (𝒜 0)], 28), ([(𝒝 1187010591623371235962662739751628439551), (𝒝 1137069713257003877057480827464396570623), (𝒝 1085151572085687556233968368151659806719), (𝒝 1031432340479224591590886165515241259007), (𝒝 976103004938142849924610784963313270783), (𝒝 919366635418941380192688505211852947455), (𝒝 861435458110977039617920334014695079935), (𝒝 802527817542749547718735828186778566655), (𝒝 742865114863411514272780833056297582591), (𝒝 682668806078952509910757315556338040831), (𝒝 622157537418715108469692388717201719295), (𝒝 561544485358777194024917072619396661247), (𝒝 501034956974221009323233824433258889215), (𝒝 440824293043875121907612168200743026687), (𝒝 381096102495278635150699112604857532415), (𝒝 322020843194938860375238668779029266431), (𝒝 263754751360454182307214793695886835711), (𝒝 206439110579203781765935907182590558207), (𝒝 150199841894214187253205985673424666623), (𝒝 95147388888661308170044403873893842943), (𝒝 41376866204012827962328274958454620159), (𝒜 11031563556747435052329053642123378688), (𝒜 62012121311965156089756344329902751744), (𝒜 111512688202042140374736282241623654400), (𝒜 159493963173715469518299166944467615744), (𝒜 205928534854939057952070581353506144256), (𝒜 250799898165645975584672828602445725696), (𝒜 294101442670053493690750833792064159744), (𝒜 335835435963590633226337763118259634176), (𝒜 376012021650805986181355253098627465216), (𝒜 414648247805073124256032148640172605440), (𝒜 451767138385434340759661470244082286592), (𝒜 487396816906893450745258784702532157440), (𝒜 521569688898624146748001760342553133056), (𝒜 554321687226011489474565461922325463040), (𝒜 585691582290654977360667092440775131136), (𝒜 615720357438244215466374025121089191936), (𝒜 644450648494823469452323525856113721344), (𝒜 671926245327566007871350388924572762112), (𝒜 698191652484379909295960121855642173440), (𝒜 723291705430638973791515656288091504640), (𝒜 747271238513857145948681535626781130752), (𝒜 770174800594625180579792897552488071168), (𝒜 792046414195472479433839950198095216640), (𝒜 812929374055217288424034668776253292544), (𝒜 832866081103876268908320607758234681344), (𝒜 851897908014329621041720075042198388736), (𝒜 870065092727098304840776687879515537408), (𝒜 887406656573608811868146681184142753792), (𝒜 903960343878955558557823365616699965440), (𝒜 919762580188852200569265131388422586368), (𝒜 934848446521097785671128420496827219968), (𝒜 949251667310516651180234609758039965696), (𝒜 963004609936684298974197435932780527616), (𝒜 976138293966387728796072128123223670784), (𝒜 988682408463741007581827791687453245440), (𝒜 1000665335900378158237824727778597011456), (𝒜 1012114181390026157384712315225094750208), (𝒜 1023054806140120676926974798854833045504), (𝒜 1033511864157347218884099130391628087296), (𝒜 1043508841369641206906805105954798960640), (𝒜 1053068096463972972242812564568927109120), (𝒝 12044608147574665787028332339708035071), (𝒝 12044608147574665787028332339708035071)], 27), ([(𝒝 1187010591623371235962662739751628439551), (𝒝 1137069713257003877057480827464396570623), (𝒝 1085151572085687556233968368151659806719), (𝒝 1031432340479224591590886165515241259007), (𝒝 976103004938142849924610784963313270783), (𝒝 919366635418941380192688505211852947455), (𝒝 861435458110977039617920334014695079935), (𝒝 802527817542749547718735828186778566655), (𝒝 742865114863411514272780833056297582591), (𝒝 682668806078952509910757315556338040831), (𝒝 622157537418715108469692388717201719295), (𝒝 561544485358777194024917072619396661247), (𝒝 501034956974221009323233824433258889215), (𝒝 440824293043875121907612168200743026687), (𝒝 381096102495278635150699112604857532415), (𝒝 322020843194938860375238668779029266431), (𝒝 263754751360454182307214793695886835711), (𝒝 206439110579203781765935907182590558207), (𝒝 150199841894214187253205985673424666623), (𝒝 95147388888661308170044403873893842943), (𝒝 41376866204012827962328274958454620159), (𝒜 11031563556747435052329053642123378688), (𝒜 62012121311965156089756344329902751744), (𝒜 111512688202042140374736282241623654400), (𝒜 159493963173715469518299166944467615744), (𝒜 205928534854939057952070581353506144256), (𝒜 250799898165645975584672828602445725696), (𝒜 294101442670053493690750833792064159744), (𝒜 335835435963590633226337763118259634176), (𝒜 376012021650805986181355253098627465216), (𝒜 414648247805073124256032148640172605440), (𝒜 451767138385434340759661470244082286592), (𝒜 487396816906893450745258784702532157440), (𝒜 521569688898624146748001760342553133056), (𝒜 554321687226011489474565461922325463040), (𝒜 585691582290654977360667092440775131136), (𝒜 615720357438244215466374025121089191936), (𝒜 644450648494823469452323525856113721344), (𝒜 671926245327566007871350388924572762112), (𝒜 698191652484379909295960121855642173440), (𝒜 723291705430638973791515656288091504640), (𝒜 747271238513857145948681535626781130752), (𝒜 770174800594625180579792897552488071168), (𝒜 792046414195472479433839950198095216640), (𝒜 812929374055217288424034668776253292544), (𝒜 832866081103876268908320607758234681344), (𝒜 851897908014329621041720075042198388736), (𝒜 870065092727098304840776687879515537408), (𝒜 887406656573608811868146681184142753792), (𝒜 903960343878955558557823365616699965440), (𝒜 919762580188852200569265131388422586368), (𝒜 934848446521097785671128420496827219968), (𝒜 949251667310516651180234609758039965696), (𝒜 963004609936684298974197435932780527616), (𝒜 976138293966387728796072128123223670784), (𝒜 988682408463741007581827791687453245440), (𝒜 1000665335900378158237824727778597011456), (𝒜 1012114181390026157384712315225094750208), (𝒜 1023054806140120676926974798854833045504), (𝒜 1033511864157347218884099130391628087296), (𝒜 1043508841369641206906805105954798960640), (𝒜 1053068096463972972242812564568927109120), (𝒜 1062210902835183924961237383395579789312), (𝒝 8825386153358387969284131635385597951)], 25)]⟩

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
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c70 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 70) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 1 70 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 71)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos : ([hd0, hd1].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 11436981325699922001 12264010351671233567 [hd0, hd1] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0, hd1], bcell2Pre 64 2 cl = true := by
  intro cl hcl
  simp only [𝓍, 𝓃, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0
  · exact lf_pre1

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 71 := by
    have h1 := 𝒤.1 lf_gm cl hcl
    have h2 := 𝒤.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 70) ∨ (70 ≤ g ∧ g < 71) by omega) with h | h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 50 lf_c50 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 60 lf_c60 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 1 70 lf_c70 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [31 / 50, 3989 / 6000], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (31 / 50 : ℝ) ≤ a → a ≤ 3989 / 6000 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 11436981325699922001 ≤ (31 / 50 : ℝ) := by norm_num [vz, D]
  have hq : (3989 / 6000 : ℝ) ≤ vz 12264010351671233567 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := 𝒤.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1] lf_prec lf_cen hA 11436981325699922001 12264010351671233567 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)


end WDG234HQ

/-! ## Leaf data and kernel checks: a ∈ [3989 / 6000, 2129 / 3000] (2 subcells, centres 0..64 shared by all subcells; data wDB run 15) -/

namespace WDG234HQ
open WDJ234

def z0cB : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0sB : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sinB : z0sB.mem (𝒠 (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0sB.lo) (vz z0sB.hi) (by norm_num) (by norm_num)
    (by simp only [z0sB, vz, D]; norm_num) (by simp only [z0sB, vz, D]; norm_num)
  exact h
lemma base_cosB : z0cB.mem (𝒞 (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0cB.lo) (vz z0cB.hi) _ _ hs (by norm_num)
    (by simp only [z0cB, vz, D]; norm_num) (by simp only [z0cB, vz, D]; norm_num)
  exact h

lemma vz_pos_ofB {u : ℤ} (h : 0 < u) : 0 < vz u := div_pos (by exact_mod_cast h) D_pos

-- subcell a ∈ [3989/6000, 2749/4000]
set_option maxRecDepth 100000 in
def hd0B : BCell2 := ⟨⟨(𝒜 12264010351671233566), (𝒜 12677524864656889349)⟩, [(𝒝 30973878913313275903), (𝒝 29668597287608123391), (𝒝 28315160976881090559), (𝒝 26917827284098351103), (𝒝 25481191157053521919), (𝒝 24010124198322110463), (𝒝 22509709435345043455), (𝒝 20985173634579431423), (𝒝 19441818967495147519), (𝒝 17884955782777143295), (𝒝 16319838114019278847), (𝒝 14751603366924648447), (𝒝 13185217399122558975), (𝒝 11625425943467655167), (𝒝 10076713048174755839), (𝒝 8543266931107430399), (𝒝 7028953381162975231), (𝒝 5537296601107660799), (𝒝 4071467179067834367), (𝒝 2634276706667462655), (𝒝 1228178431980601343), (𝒜 144726754458599424), (𝒜 1482679755143643136), (𝒜 2784248896782598144), (𝒜 4048312520899821568), (𝒜 5274039265674657792), (𝒜 6460866719232557056), (𝒜 7608479060716421120), (𝒜 8716784234464804864), (𝒜 9785891126438264832), (𝒜 10816087136588005376), (𝒜 11807816467309658112), (𝒜 12761659379439108096), (𝒜 13678312604198502400), (𝒜 14558571042994913280), (𝒜 15403310838873849856), (𝒜 16213473860748574720), (𝒜 16990053607552319488), (𝒜 17734082510972780544), (𝒜 18446620593601118208), (𝒜 19128745422131036160), (𝒜 19781543283784679424), (𝒜 20406101505099169792), (𝒜 21003501828600496128), (𝒜 21574814759552811008), (𝒜 22121094796279808000), (𝒜 22643376458695704576), (𝒜 23142671032854249472), (𝒜 23619963953988239360), (𝒜 24076212754454675456), (𝒜 24512345508755275776), (𝒜 24929259712684228608), (𝒜 25327821539292217344), (𝒜 25708865419237916672), (𝒜 26073193898819190784), (𝒜 26421577733036310528), (𝒜 26754756176257220608), (𝒜 27073437436812984320), (𝒜 27378299266381381632), (𝒜 27669989657734545408), (𝒜 27949127628704710656), (𝒜 28216304072470298624), (𝒜 28472082657116684288), (𝒜 28717000760043241472)], [(𝒝 33795416099697721343), (𝒝 32373403877103370239), (𝒝 30842928651913134079), (𝒝 29213925952125403135), (𝒝 27497078124852543487), (𝒝 25703673340715073535), (𝒝 23845455507753009151), (𝒝 21934469185760395263), (𝒝 19982903625755131903), (𝒝 18002939913300869119), (𝒝 16006604890142932991), (𝒝 14005635088016998399), (𝒝 12011353367474339839), (𝒝 10034560346947059711), (𝒝 8085442069776039935), (𝒝 6173494724825972735), (𝒝 4307466638388625407), (𝒝 2495317216040321023), (𝒝 744192051226083327), (𝒜 939586958449967104), (𝒜 2550517928726364160), (𝒜 4083903374901116928), (𝒜 5535824409564020736), (𝒜 6903106526806802432), (𝒜 8183278716533604352), (𝒜 9374527568255909888), (𝒜 10475647901181673472), (𝒜 11485991306379919360), (𝒜 12405413820724412416), (𝒜 13234223777081982976), (𝒜 13973130702539980800), (𝒜 14623195969064271872), (𝒜 15157098527194087424), (𝒜 15594936694745333760), (𝒜 15948628936506736640), (𝒜 16220268689415471104), (𝒜 16412089210988658688), (𝒜 16526432133082775552), (𝒜 16565719226476658688), (𝒜 16532427259877785600), (𝒜 16429065802742759424), (𝒜 16258157796086775808), (𝒜 16022222699887591424), (𝒜 15723762016982138880), (𝒜 15365246990334033920), (𝒜 14949108272882253824), (𝒜 14477727374734524416), (𝒜 13953429700253581312), (𝒜 13378478998539993088), (𝒜 12755073061334548480), (𝒜 12085340515382329344), (𝒜 11371338568011087872), (𝒜 10615051577511116800), (𝒜 9818390331731738624), (𝒜 8983191930389135360), (𝒜 8111220176797564928), (𝒜 7204166396178071552), (𝒜 6263650606020296704), (𝒜 5291222974123212800), (𝒜 4288365506869592064), (𝒜 3256493918358863872), (𝒜 2196959637297692672), (𝒜 1111051914604183552), (𝒜 0)], [((𝒜 9702273064997224448), (𝒜 10063566681478791168)), ((𝒜 9692449799374110720), (𝒜 10060022645107195904)), ((𝒜 9676094565504778240), (𝒜 10049397281876082688)), ((𝒜 9653232540068085760), (𝒜 10031710763518787584)), ((𝒜 9623898699851628544), (𝒜 10006996491408769024)), ((𝒜 9588137556856274944), (𝒜 9975300774470615040)), ((𝒜 9546002825973071872), (𝒜 9936682388358692864)), ((𝒜 9497557030584451072), (𝒜 9891212025952993280)), ((𝒜 9442871052985171968), (𝒜 9838971650480013312)), ((𝒜 9382023636686209024), (𝒜 9780053765234098176)), ((𝒜 9315100848503652352), (𝒜 9714560614092767232)), ((𝒜 9242195508603125760), (𝒜 9642603328579829760)), ((𝒜 9163406596368236544), (𝒜 9564301036693225472)), ((𝒜 9078838640599105536), (𝒜 9479779948664193024)), ((𝒜 8988601101355843584), (𝒜 9389172434462048256)), ((𝒜 8892807751097384960), (𝒜 9292616106248241152)), ((𝒜 8791576061994336256), (𝒜 9190252918077390848)), ((𝒜 8685026605187203072), (𝒜 9082228293616271360)), ((𝒜 8573282467862020096), (𝒜 8968690290638454784)), ((𝒜 8456468692505460736), (𝒜 8849788810196680704)), ((𝒜 8334711742449844224), (𝒜 8725674855690665984)), ((𝒜 8208138996711161856), (𝒜 8596499846477643776)), ((𝒜 8076878276670259200), (𝒜 8462414988340887552)), ((𝒜 7941057406040014848), (𝒜 8323570702460387328)), ((𝒜 7800803805511024640), (𝒜 8180116113019895808)), ((𝒜 7656244122210009088), (𝒜 8032198592460488704)), ((𝒜 7507503894205825024), (𝒜 7879963362971353088)), ((𝒜 7354707249257775104), (𝒜 7723553151801884672)), ((𝒜 7197976637235789824), (𝒜 7563107897425526784)), ((𝒜 7037432594803195904), (𝒜 7398764503669669888)), ((𝒜 6873193540852121600), (𝒜 7230656637902520320)), ((𝒜 6705375601450024960), (𝒜 7058914570089267200)), ((𝒜 6534092461931757568), (𝒜 6883665048875565056)), ((𝒜 6359455244828540928), (𝒜 6705031211141562368)), ((𝒜 6181572411318599680), (𝒜 6523132521452929024)), ((𝒜 6000549684639170560), (𝒜 6338084738170880000)), ((𝒜 5816489993077522432), (𝒜 6149999902882529280)), ((𝒜 5629493431282696192), (𝒜 5958986350316224512)), ((𝒜 5439657237549154304), (𝒜 5765148735805849600)), ((𝒜 5247075785746939904), (𝒜 5568588077854621696)), ((𝒜 5051840590036074496), (𝒜 5369401813432795136)), ((𝒜 4854040320939130880), (𝒜 5167683863962451968)), ((𝒜 4653760831345917952), (𝒜 4963524709942558720)), ((𝒜 4451085191124877312), (𝒜 4757011472721117184)), ((𝒜 4246093728999014400), (𝒜 4548228001753464832)), ((𝒜 4038864080830726144), (𝒜 4337254966054879232)), ((𝒜 3829471242956570624), (𝒜 4124169948756967424)), ((𝒜 3617987630018330624), (𝒜 3909047543710875648)), ((𝒜 3404483136099188736), (𝒜 3691959453231349760)), ((𝒜 3189025198762360832), (𝒜 3472974586310557696)), ((𝒜 2971678864952000512), (𝒜 3252159156563476480)), ((𝒜 2752506858588602368), (𝒜 3029576779418304512)), ((𝒜 2531569649036820480), (𝒜 2805288568182800384)), ((𝒜 2308925519942385664), (𝒜 2579353228466454528)), ((𝒜 2084630638471675904), (𝒜 2351827150690058240)), ((𝒜 1858739123997638656), (𝒜 2122764500548452352)), ((𝒜 1631303116450168832), (𝒜 1892217307124465664)), ((𝒜 1402372843861180416), (𝒜 1660235548486270976)), ((𝒜 1171996688785604608), (𝒜 1426867234768158720)), ((𝒜 940221253648646144), (𝒜 1192158488566956032)), ((𝒜 707091424817971200), (𝒜 956153622704422912)), ((𝒜 472650435014950912), (𝒜 718895215187853312)), ((𝒜 236939924417282048), (𝒜 480424181519876096)), ((𝒜 0), (𝒜 240779844273569792))], [(𝒜 337886367746883584), (𝒜 247753326802763776)], [(0, 8, 60), (8, 8, 65), (16, 8, 65), (24, 8, 61), (32, 8, 55), (40, 8, 43), (48, 8, 35), (56, 6, 28)], [26, 24], [([(𝒝 623415391655647310400970529403152891903), (𝒝 597183896115762416419463949272838307839), (𝒝 568951611325525136068231973618088673279), (𝒝 538901815427158950420778531357800267775), (𝒝 507231562943952206805006118617620676607), (𝒝 474149083870401975288007651151027634175), (𝒝 439871015072547608612353004268664389631), (𝒝 404619539462390345391187762920369946623), (𝒝 368619509033907591159472018054776356863), (𝒝 332095625155031956413342257338300497919), (𝒝 295269743897454477659486576991453315071), (𝒝 258358366058416119568259246650189414399), (𝒝 221570361548688544615346227992005181439), (𝒝 185104966612326535897138893861098094591), (𝒝 149150080583963055613503273222669336575), (𝒝 113880877229260691682635338001600741375), (𝒝 79458734684396979929775943578265059327), (𝒝 46030478067017208741563321655737974783), (𝒝 13727920310656507686349937150733058047), (𝒜 17332320157521713387497673605790040064), (𝒜 47048751486623018625284388191532482560), (𝒜 75334720378559615891912909100467355648), (𝒜 102117936120221777181555494496686309376), (𝒜 127339839413559108770093899521418330112), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 60), ([(𝒝 623415391656355980729700777487964831743), (𝒝 597183896115762416419463949272838307839), (𝒝 569903021175298006509577099412672348159), (𝒝 541778699588105810525259366351916498943), (𝒝 512863332665031661207864149437180805119), (𝒝 483254971800804124759703113786567163903), (𝒝 453055923766614306268376326750617993215), (𝒝 422371388388001502643347749808545726463), (𝒝 368619509033907591159472018054776356863), (𝒝 332095625155031956413342257338300497919), (𝒝 295269743897454477659486576991453315071), (𝒝 258358366058416119568259246650189414399), (𝒝 221570361548688544615346227992005181439), (𝒝 185104966612326535897138893861098094591), (𝒝 149150080583963055613503273222669336575), (𝒝 113880877229260691682635338001600741375), (𝒝 79458734684396979929775943578265059327), (𝒝 46030478067017208741563321655737974783), (𝒝 13727920310656507686349937150733058047), (𝒜 17332320157521713387497673605790040064), (𝒜 47048751486623018625284388191532482560), (𝒜 75334720378559615891912909100467355648), (𝒜 102117936120221777181555494496686309376), (𝒜 127339839413559108770093899521418330112), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 60), ([(𝒝 550889500963728294018621177490760007679), (𝒝 527674263846856742222103673968409968639), (𝒝 503602566017556729512856112977883955199), (𝒝 478750126229460974554638867324657991679), (𝒝 453198668457279405667212825740076646399), (𝒝 427034837151299500227172074517304442879), (𝒝 400349037083172685915842654198321643519), (𝒝 373234229511424899375033479940097966079), (𝒝 368619509033907591159472018054776356863), (𝒝 332095625155031956413342257338300497919), (𝒝 295269743897454477659486576991453315071), (𝒝 262366345525003590110296685320245084159), (𝒝 234507206973642389859464554833950801919), (𝒝 206765355879755586672546334055658946559), (𝒝 179220543800785250867224985020976332799), (𝒝 151947260769292251566336500530413567999), (𝒝 79458734684396979929775943578265059327), (𝒝 46030478067017208741563321655737974783), (𝒝 13727920310656507686349937150733058047), (𝒜 17332320157521713387497673605790040064), (𝒜 47048751486623018625284388191532482560), (𝒜 75334720378559615891912909100467355648), (𝒜 102117936120221777181555494496686309376), (𝒜 127339839413559108770093899521418330112), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 65), ([(𝒝 609502233066980006781501176120497668095), (𝒝 583816975244569088020017657334997188607), (𝒝 557184132260622019282496943419755069439), (𝒝 529687479081522175500972432094339792895), (𝒝 501417434829423221329071882436167598079), (𝒝 472469862623590803322864573373308993535), (𝒝 442944785989804701419639293144196972543), (𝒝 412945056942055296306169360409822232575), (𝒝 382575011309898719751479148210007572479), (𝒝 351939145833665776035191935022823112703), (𝒝 321140849088517783366661773743360049151), (𝒝 290281214652594259511112701911920279551), (𝒝 259457960390765345027019751655970177023), (𝒝 228764472565066242200925242244131192831), (𝒝 198288988022026926719519832211099484159), (𝒝 168113922275298785329698226988226969599), (𝒝 79458734684396979929775943578265059327), (𝒝 46030478067017208741563321655737974783), (𝒝 13727920310656507686349937150733058047), (𝒜 17332320157521713387497673605790040064), (𝒜 47048751486623018625284388191532482560), (𝒜 75334720378559615891912909100467355648), (𝒜 102117936120221777181555494496686309376), (𝒜 127339839413559108770093899521418330112), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 65), ([(𝒝 491930701076706073344534361871361245183), (𝒝 471200068435158369397280584986192248831), (𝒝 449704637557353611670860231425665269759), (𝒝 427512023417790379668141849120954384383), (𝒝 404695203504882410744415560654986936319), (𝒝 381331549170052739087908554978512338943), (𝒝 357501789638711116206480265754890469375), (𝒝 333288937015825300276131259272715567103), (𝒝 308777200997433151827172736777500753919), (𝒝 284050921151041249610717197165727318015), (𝒝 259193542641413805128413272800344670207), (𝒝 234286658335763596336841167846200311807), (𝒝 209409136555099718656218841573591351295), (𝒝 184636349573487100090727378044927868927), (𝒝 160039513559496395572872161144749424639), (𝒝 135685146270094818974442465398253158399), (𝒝 111634644608388495720428981418272489471), (𝒝 87943980367332383362000248957095116799), (𝒝 64663509191570946849390235163849392127), (𝒝 41837885102080708171328938881451032575), (𝒝 19506070866436333848754671531457511423), (𝒜 2298566930691191390847456644488495104), (𝒜 23548090100738046247977230628506566656), (𝒜 44219760644108383719463955635554484224), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 65), ([(𝒝 569315562134506195359651441567737053183), (𝒝 545323825595407038293781100833991032831), (𝒝 520446981587225014754639180147206389759), (𝒝 494763281491976159424716859558680592383), (𝒝 468357182774397874198302871605550776319), (𝒝 441318227954060700535975604515917266943), (𝒝 413739845646507926919551517387313381375), (𝒝 385718106463108691460408479106522415103), (𝒝 357350466997509291006154794524915793919), (𝒝 328734534144705494428479529285389910015), (𝒝 299966879699832600503908702284790366207), (𝒝 271141931778399028358564249918985207807), (𝒝 242350965355541766848787082526165303295), (𝒝 213681209401692445036911884236046204927), (𝒝 185215082991233139600696900653301104639), (𝒝 157029567687048275755141337635513958399), (𝒝 129195718644525952044340793710814953471), (𝒝 101778312493179395557882908017216716799), (𝒝 74835626246568975236089826750526128127), (𝒝 48419338380947895276311344793912344575), (𝒝 22574540836858871582874021699124199423), (𝒜 2660150954974026785729916044631343104), (𝒜 27252403892566275366675339504208838656), (𝒜 51175903096620057575364907868014772224), (𝒜 150954848167729771823077830582266232832), (𝒜 172929510863551519858978624986580779008), (𝒜 193241595839390937712767796177641930752), (𝒜 211879142061643208233101776171837685760), (𝒜 228839493879362620724899351488423264256), (𝒜 244128339030033107565149046033105289216), (𝒜 257758765978248374338500257081248972800), (𝒜 269750353581029760841810854770640945152), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 65), ([(𝒝 415382983895196505870142937520333127679), (𝒝 397878176763147799099452225634319728639), (𝒝 379727579131016637810619800528040755199), (𝒝 360988284629677745847812565191287111679), (𝒝 341721914960781633929384077679814246399), (𝒝 321993801974427839652154657385354362879), (𝒝 301872112886984144988799785646969323519), (𝒝 281426942563002522584873898134816686079), (𝒝 260729397104900556139355809165764198399), (𝒝 239850692277692778376450346993393336319), (𝒝 218861288618718125850925178101600092159), (𝒝 197830082597689155647715694977650524159), (𝒝 176823670095781525397970756428544081919), (𝒝 155905694955584304282761499492545986559), (𝒝 135136291632088235560209164819811532799), (𝒝 114571627273045190145813229042925567999), (𝒝 94263545011559743178839694228523581439), (𝒝 74259307054118919967851503614427135999), (𝒝 54601433369252032698995540333491650559), (𝒝 35327629512712256767336025742135787519), (𝒝 16470795384059746614180681169219092479), (𝒜 1940894496447482388416829702883246080), (𝒜 19883849309808163663773705065065349120), (𝒜 37338869241700364989140234804899348480), (𝒜 54290912009372615575212407466292674560), (𝒜 70728828426288512944150000475716976640), (𝒜 86645076126724913630061506751648235520), (𝒜 102035419715742586486097676211742310400), (𝒜 116898624657769072609470755388658810880), (𝒜 131236151195330884600017798210980413440), (𝒜 145051853577669349636973525263628369920), (𝒜 158351688892596015498489791022932951040), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 61), ([(𝒝 506739851963042217573999141466474020863), (𝒝 485385141446123172207709974596495081471), (𝒝 463242609099474364762306623793224744959), (𝒝 440381905388279004931966641997363544063), (𝒝 416878204725507194296125463355688222719), (𝒝 392811207660607208383676554127893069823), (𝒝 368264073702923941092344439852704464895), (𝒝 343322313965486995910642378880722141183), (𝒝 318072673204845780350024062911979192319), (𝒝 292602029958687346820124304395611406335), (𝒝 266996341436730660925744975008516538367), (𝒝 241339656789317726189251457959977811967), (𝒝 215713218600465454590363164179710345215), (𝒝 190194668161758580753147946610865471487), (𝒝 164857365543304299669404859225279037439), (𝒝 139769830961963855095240195725223526399), (𝒝 114995309621833862162431365175849254911), (𝒝 90591458298582157495666322013211852799), (𝒝 66610148550248906725930013671123058687), (𝒝 43097378668726993737492208569701892095), (𝒝 20093284362216054319512565952129531903), (𝒜 2367763312263726390788180700177629184), (𝒜 24256985110997817916098550608508747776), (𝒜 45550958526458399634425785324828360704), (𝒜 66231332965505648231723088042302373888), (𝒜 86284507155689774585429052955790671872), (𝒜 105701279908136462263473768381070442496), (𝒜 124476484320281757131939081634101329920), (𝒜 142608614340126695329827024744663220224), (𝒜 160099451367272137325929914913901248512), (𝒜 176953697331661538823458096436127727616), (𝒜 193178619487642796263650379780683988992), (𝒜 279599117431149305263157622629344477184), (𝒜 287675806053669108314861054757867356160), (𝒜 294200276318298312873374651097798410240), (𝒜 299211145320451437282743716209244504064), (𝒜 302749609389997510544677123953742839808), (𝒜 304858864010507793758988513750686892032), (𝒜 305583582967744681173056739382350839808), (𝒜 304969454580184782699813483534981529600), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 61), ([(𝒝 325044580073407660513840454531318546431), (𝒝 311346756849771848058551869592081268735), (𝒝 297143591062638877447168395204603412479), (𝒝 282479759494621545927398839480360108031), (𝒝 267403482224329170584107827571573391359), (𝒝 251965882587585206618944616782115110911), (𝒝 236220302644796801684909667851800936447), (𝒝 220221592875393673727949118856434286591), (𝒝 204025395070438722100722015618109276159), (𝒝 187687436833929311590696983253816967167), (𝒝 171262854790761130761369193753748701183), (𝒝 154805561655066707987750810733965737983), (𝒝 138367669889490448937047460091535556607), (𝒝 121998981933926813801831493316582047743), (𝒝 105746554069995997786381067804706078719), (𝒝 89654338090772736533561245353325363199), (𝒝 73762902170888656484256610496288915455), (𝒝 58109229828341677906649220903233126399), (𝒝 42726593695500467777191315784643641343), (𝒝 27644499041024075480154031352392450047), (𝒝 12888690622044116763838631875499261951), (𝒜 1518784497738920021533771331474030592), (𝒜 15559466082462823539113596140428197888), (𝒜 29218329935601203468886485613099876352), (𝒜 42483605203099212651992883191238098944), (𝒜 55346567448000137942720052212778663936), (𝒜 67801314634846846158377700162166325248), (𝒜 79844532491695509259624225925192744960), (𝒜 91475254972481908031848946152989786112), (𝒜 102694624742980130551881085031081312256), (𝒜 113505657821839755234636199566201847808), (𝒜 123913015736328960949291826176900202496), (𝒜 133922787831610527208556004670143725568), (𝒜 143542285710734257559532806759199539200), (𝒜 152779851189550362013789450395703050240), (𝒜 161644678645976723536827859679102107648), (𝒜 170146652195149597991258409938987253760), (𝒜 178296197765460435433296762546688098304), (𝒜 186104149851527134949631229372296855552), (𝒜 193581632491090540626856471057152344064), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 55), ([(𝒝 426427615407356930480035521908858421247), (𝒝 408457372395744859119895314959542779903), (𝒝 389824167939683329292733307283014942719), (𝒝 370586613734433789284873827371762843647), (𝒝 350807969943052896136756247749764055039), (𝒝 330555305526302715569805432052900691967), (𝒝 309898600200858412920819874481750147071), (𝒝 288909812585878882003263863526405439487), (𝒝 267661939426224744812089263956154122239), (𝒝 246228090045175887982935023026964529151), (𝒝 224680598457563657152711057947257470975), (𝒝 203090193023548620398472427740306866175), (𝒝 181525240344331881403689577097369485311), (𝒝 160051076490679077031388556790717218815), (𝒝 138729434834537849592125882229671854079), (𝒝 117617975953757257133061369280384204799), (𝒝 96769921440174600314014881780265385983), (𝒝 76233790156604532285274314180762009599), (𝒝 56053232636386486097394920180433289215), (𝒝 36266956989507683752290480003557097471), (𝒝 16908737892015322006579423837346070527), (𝒜 1992501002607713413787948412712255488), (𝒜 20412541618315354115021441436831711232), (𝒜 38331673636305443079423729351553712128), (𝒜 55734454814086864432290617411151855616), (𝒜 72609439519043984934295769286866632704), (𝒜 88948884841248983041772737567519670272), (𝒜 104748442770710432596528028836104765440), (𝒜 120006845946749851809692574945554464768), (𝒜 134725593438329233331871628728345821184), (𝒜 148908641975446885044509709247931482112), (𝒜 162562107039113679249683544700348268544), (𝒜 175693977271800042507881113073328586752), (𝒜 188313844802230683132209365577944268800), (𝒜 200432653300471931715733714187436687360), (𝒜 212062464917044161304342044828208463872), (𝒜 223216246672185068129442497173273968640), (𝒜 233907676393660215458428808118881222656), (𝒜 244150967909317497713871458646966140928), (𝒜 253960714900080492510346220578900279296), (𝒜 303062772233329254738043356133598429184), (𝒜 299910075974398476367300156234796105728), (𝒜 295557841636806078875534753465246941184), (𝒜 290052213803184616480251954325440430080), (𝒜 283438778860027864336171606307734814720), (𝒜 275762374440033146287536157330541379584), (𝒜 267066931650666633074072105738364256256), (𝒜 257395346631075596256716888005717000192), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 55), ([(𝒝 224126221524106090127261083549608968191), (𝒝 214681235973123173242512410658488713215), (𝒝 204887804312667072392712905527530618879), (𝒝 194776732281675501137021183146214817791), (𝒝 184381268808704231377331845316382556159), (𝒝 173736664689466365946236608715604099071), (𝒝 162879700584770538051258023163711193087), (𝒝 151848197247390388943870948151134257151), (𝒝 140680521058906392971508798742027304959), (𝒝 129415097571025027782752283939106193407), (𝒝 118089944840846866539587213538627682303), (𝒝 106742237008940270643357856014064943103), (𝒝 95407906898255768983230080877013762047), (𝒝 84121294514320314029478245366092529663), (𝒝 72914846319081146290864489071189688319), (𝒝 61818868153382697604263432420537139199), (𝒝 50861332770046329009832014683398209535), (𝒝 40067741213100126349214573027288678399), (𝒝 29461035779786104416601401964588171263), (𝒝 19061561077536612697433649661962354687), (𝒝 8887068748722250679189841397061517311), (𝒜 1047239214727825989751692059215921152), (𝒜 10728634026776616368572715736632393728), (𝒜 20146756134903247807804590672641523712), (𝒜 29293489246127757993772621221660196864), (𝒜 38162817646883743853358862436627644416), (𝒜 46750671738761012480843165703904165888), (𝒜 55054766249850997437809222972352757760), (𝒜 63074435067664935525213868998390710272), (𝒜 70810466088319579223167408903695630336), (𝒜 78264938930751578966387060498914869248), (𝒜 85441067832506174145336832388839243776), (𝒜 92343051546636197218522848202806263808), (𝒜 98975931603027999506054671137714995200), (𝒜 105345459888597324183458307978496573440), (𝒜 111457976152745728417655604810285580288), (𝒜 117320295735627777940331848163456450560), (𝒜 122939607570945209539623637137724801024), (𝒜 128323382308847872146780577268773158912), (𝒜 133479290246580481793767451887700803584), (𝒜 138415128630079717811775012205158727680), (𝒜 143138757806810315543244614750963761152), (𝒜 147658045644694469609442959848338620416), (𝒜 151980819605887964995340569561471647744), (𝒜 156114825839997948751797688053461417984), (𝒜 160067694670806417667908003518480384000), (𝒜 163846911858818664620114394741995470848), (𝒜 167459795044900435567377948507746861056), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 43), ([(𝒝 332622403212384235225283530814954405887), (𝒝 318605240156180729545104197148290842623), (𝒝 304070953393813685368264659449487032319), (𝒝 289065261265816914416748016110862860287), (𝒝 273637508014221767855084434677290762239), (𝒝 257840008822434752902355160004147806207), (𝒝 241727349323973950739201654034930860031), (𝒝 225355658737425759315392382075905507327), (𝒝 208781876041001115693429791420516925439), (𝒝 192063028026417898517728431676967616511), (𝒝 175255536728689526238917417439284166655), (𝒝 158414571738813067592970094701608697855), (𝒝 141593460426708621464753275361371881471), (𝒝 124843166285567781936358063428071325695), (𝒝 108211842628622885484492211851079188479), (𝒝 91744465905057334521728516341157068799), (𝒝 75482550062702112187425970639396143103), (𝒝 59463940823005453486515516413155737599), (𝒝 43722686509237873394014217825048068095), (𝒝 28288980251728090637519943869956882431), (𝒝 13189166999791375377610295560076525567), (𝒜 1554192195684493232090207712159203328), (𝒜 15922206732016740232270490597161172992), (𝒜 29899502150865483442369819196331655168), (𝒜 43474033182124384573298087803796586496), (𝒜 56636871994458549515552761093684199424), (𝒜 69381978957189771031080941749358559232), (𝒜 81705962532152402740870812592127344640), (𝒜 93607834151675444279381339080656683008), (𝒜 105088763120707035004925964879138914304), (𝒜 116151835770885529206431206101349302272), (𝒜 126801822304508198065630560185393086464), (𝒜 137044954028743972080950804880254042112), (𝒜 146888713003368194724458912434408652800), (𝒜 156341635518494134099856843960651612160), (𝒜 165413130302236556608913741726542200832), (𝒜 174113311899897238526658183635497123840), (𝒜 182452849301423654625900656967848820736), (𝒜 190442829587968129797552824639677267968), (𝒜 198094636133977175946821015577166872576), (𝒜 205419840716569327715106274569376235520), (𝒜 212430108760905573833289745276052963328), (𝒜 219137116853146345004177665559231463424), (𝒜 225552481613853065185536160950770466816), (𝒜 231687698988838994767274047286779314176), (𝒜 237554093028527137922633431594827776000), (𝒜 243162773239124357919254404265171484672), (𝒜 248524599622972450273557016208824336384), (𝒜 246789378181565314542561081160219230208), (𝒜 235289568403905430346439155030614343680), (𝒜 222935183530890922047965782755879419904), (𝒜 209764172339603394258113575961495601152), (𝒜 195813139779574420922757088583404748800), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 43), ([(𝒝 115144721116281700816485178543647490047), (𝒝 110292365065214883129472957782954082303), (𝒝 105260995020040161368354554276185374719), (𝒝 100066437411929412021886101918421352447), (𝒝 94725773859356079793688073376670679039), (𝒝 89257114438927491421943261620776992767), (𝒝 83679355194589255087660954275410870271), (𝒝 78011926516953030519225720486167052287), (𝒝 72274539113125212306015183236749066239), (𝒝 66486934088831378168403173186681700351), (𝒝 60668643199670939466463476824015896575), (𝒝 54838764639596276040285224469870411775), (𝒝 49015758876326977611388926728194752511), (𝒝 43217268068520982519006682290549948415), (𝒝 37459961567879841766118909978691502079), (𝒝 31759408983209239878957601311739084799), (𝒝 26129981300646217814136975726827536383), (𝒝 20584779667315910805951786463631769599), (𝒝 15135590675611366910317849751444258815), (𝒝 9792866356236928126041048742124060671), (𝒝 4565726605544832750736991709799907327), (𝒜 538018561602796875958768578003468288), (𝒜 5511829738489457239667045906285330432), (𝒜 10350384710794156646391323297136508928), (𝒜 15049513737532013149158549527478665216), (𝒜 19606126249218525744652177897741615104), (𝒜 24018131491943641451374398921582313472), (𝒜 28284355408540834337249501046573629440), (𝒜 32404455784091077351181902151646445568), (𝒜 36378837399784251517231237859937091584), (𝒜 40208568658687433918060142714066829312), (𝒜 43895300873544092478540382061350354944), (𝒜 47441191151389793451789331285464317952), (𝒜 50848829575387567743379698183097548800), (𝒜 54121171174227507304284433878991503360), (𝒜 57261472990623424624438912823771267072), (𝒜 60273236401772836340162219595152752640), (𝒜 63160154718349437496294752975381856256), (𝒜 65926065982694780453732025892998217728), (𝒜 68574910805733887292998786706252496896), (𝒜 71110695018211365634041294501099601920), (𝒜 73537456869246614817285358651900428288), (𝒜 75859238471589853133913770628013359104), (𝒜 78080061179551375651804314124142247936), (𝒜 80203904573165034010727791038086250496), (𝒜 82234688727011706532675130906116096000), (𝒜 84176259446369614610033098148347379712), (𝒜 86032376165146070151750676686269579264), (𝒜 87806702217383802948291508469833400320), (𝒜 89502797208791716668518571045680054272), (𝒜 91124111236142467092535268012155994112), (𝒜 92673980720528616427205341529763741696), (𝒜 94155625641425079893158576428656099328), (𝒜 95572147976654941014787500777788145664), (𝒜 96926531174623519064534439825514692608), (𝒜 98221640500278854513912517156705140736), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 35), ([(𝒝 228708610114500231954068015394408366079), (𝒝 219070516440197587557419229793579171839), (𝒝 209076852476727124892607739059188531199), (𝒝 198759053803951313644046782912612270079), (𝒝 188151049143757650676370328726693478399), (𝒝 177288810014508197874654057701079777279), (𝒝 166209869078626082759223601777470341119), (𝒝 154952820355773628818240660465757716479), (𝒝 143556814650112539540373913479833190399), (𝒝 132061063145697538023917762646030417919), (𝒝 120504361200517517996067525881715752959), (𝒝 108924643001673726549697176601058344959), (𝒝 97358576039202004795656056715366891519), (𝒝 85841202419652785198321837389759119359), (𝒝 74405631991416958729478107443285196799), (𝒝 63082790215561720355894423514513407999), (𝒝 51901221763814210438341021873618288639), (𝒝 40886949063610501601985230920482815999), (𝒝 30063383480561335555802202417513103359), (𝒝 19451285579216172328409590106549125119), (𝒝 9068769944411274860162386555180154879), (𝒜 1068650618517837080973461957357076480), (𝒜 10947987076234632508646210426078494720), (𝒜 20558668069250939635383948169581690880), (𝒜 29892411362341864868212102015599247360), (𝒜 38943078247241757952117832188522659840), (𝒜 47706515920276911786294979654183813120), (𝒜 56180392385849543421949233628341862400), (𝒜 64364027912420661308120791451466465280), (𝒜 72258226505093067261814958239399280640), (𝒜 79865110301800175555053483181232619520), (𝒜 87187959257009386501265339971786506240), (𝒜 94231057969677471615102036161247313920), (𝒜 100999551046648365524618971445198848000), (𝒜 107499307975450522863502117417097625600), (𝒜 113736798125282444232281505204923269120), (𝒜 119718976179820178760462568683628134400), (𝒜 125453178054620365900584166729984245760), (𝒜 130947027141541418175698065154774138880), (𝒜 136208350561435481853073392914304860160), (𝒜 141245104979385170036215868768334643200), (𝒜 146065311452147928214289185096838676480), (𝒜 150676998710698708603533550967156899840), (𝒜 155088154254127085094931567798187458560), (𝒜 159306682606492501740750118316052316160), (𝒜 163340370097904112701363212947292160000), (𝒜 167196855539515620538334916189377003520), (𝒜 170883606185539142597160883092654653440), (𝒜 174407898409821220695885000597517107200), (𝒜 177776802553636265904556627331246981120), (𝒜 180997171443844119830625442955022827520), (𝒜 184075632116607960129651593336491868160), (𝒜 187018580323492996373898875768804474880), (𝒜 181117333665239608014656206771148816384), (𝒜 165710642504901249636720491783530741760), (𝒜 149625602726893822340595189643527323648), (𝒜 132893413774715339162766958189485228032), (𝒜 115543959696392149751774516247122673664), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 35), ([(𝒝 29279634684955869770464441312944848895), (𝒝 28045750828542744435945886526637867007), (𝒝 26766346306482419752979153638853181439), (𝒝 25445445550972800598088167373402013695), (𝒝 24087392170160935000828641171031982079), (𝒝 22696791294199890069851672522403086335), (𝒝 21278447913351959698971433588693663743), (𝒝 19837302894496493577843173352460517375), (𝒝 18378368384937010520440244021997076479), (𝒝 16906664261905557373887851890059771903), (𝒝 15427157167929576418780894168719818751), (𝒝 13944703497089899249934138019153969151), (𝒝 12463997478923954286709409632929972223), (𝒝 10989525258828166687656999934526226431), (𝒝 9525525611481260707654605870370652159), (𝒝 8075957662873543284743442508913049599), (𝒝 6644475746612980625505792040703623167), (𝒝 5234411294640689986307015478293299199), (𝒝 3848761466671013912096563027333087231), (𝒝 2490184062712256927859380814866284543), (𝒝 1160998140303223048920049192802451455), (𝒜 136810326906318008428611135262949376), (𝒜 1401578462513007660516996631771480064), (𝒜 2631952904508384346867372695964614656), (𝒜 3826873348159546439572106946157740032), (𝒜 4985553906414118541621171898556612608), (𝒜 6107462930837773616887388056158470144), (𝒜 7192301875699523109803602138240122880), (𝒜 8239983720702511770344373009237671936), (𝒜 9250611395839987741125922581871853568), (𝒜 10224456580535871047424395617264205824), (𝒜 11161939179701221622505952590365196288), (𝒜 12063607714409045887884780949003567104), (𝒜 12930120805289816467524813279828377600), (𝒜 13762229873335226758177683929793822720), (𝒜 14560763137328467178847472936596537344), (𝒜 15326610946772698975888710789528289280), (𝒜 16060712457073879775247949088121946112), (𝒜 16764043626804635408606859432617312256), (𝒜 17437606496242641077379877122858811392), (𝒜 18082419690120970115002827148193955840), (𝒜 18699510076695818577898410418032869376), (𝒜 19289905506688734296386929517666500608), (𝒜 19854628552250682887292521561532137472), (𝒜 20394691162939239370580727433466478592), (𝒜 20911090156937236349118634673569792000), (𝒜 21404803466819646858589443347787546624), (𝒜 21876787062172928685192946625363836928), (𝒜 22327972475780002641814743631412592640), (𝒜 22759264863811023760494705641462431744), (𝒜 23171541535899918649372715835325415424), (𝒜 23565650895601781674800263331412180992), (𝒜 23942411737055020301483614247590035456), (𝒜 24302612848287259336034843038452809728), (𝒜 24647012877012109075891547330645590016), (𝒜 24976340418601905450884130103017603072), (𝒜 25291294290853839994869685349349588992), (𝒜 25592543963719429266302951378051399680), (𝒜 25880730116449342894614285030436896768), (𝒜 26156465297174851164064303575510024192), (𝒜 26420334663991329851522136326006636544), (𝒜 26672896788734435296732492994682290176), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 28), ([(𝒝 117218619497097835568032011706813120511), (𝒝 112278866531436138754969378787558424575), (𝒝 107156875308939383501841431011189063679), (𝒝 101868757314316102191007949678928986111), (𝒝 96431901827047125358402928658622709759), (𝒝 90864745108546067663626459225566216191), (𝒝 85186523543805549350855157789719789567), (𝒝 79417017488726454754591354921861251071), (𝒝 73576292664550054966038413185709506559), (𝒝 67684445738653411931648441552719577087), (𝒝 61761360257633556510157079173234950143), (𝒝 55826478397460718532650403086093778943), (𝒝 49898593121636679094163079904654000127), (𝒝 43995664345846534125868241478016303103), (𝒝 38134661657366405082851715707326955519), (𝒝 32331435092851199740974922760139571199), (𝒝 26600614477615225742828470056932868095), (𝒝 20955536926594788868534547473917542399), (𝒝 15408201323242764368071783763310280703), (𝒝 9969247952222024261828972717348487167), (𝒝 4647960970461364390862409978800504831), (𝒜 547708939181029513330571411636355072), (𝒜 5611104587211733066388531420602564608), (𝒜 10536807899668464424364383499276255232), (𝒜 15320574033390634980349575089885282304), (𝒜 19959256753927190608978149668108107776), (𝒜 24450727650312620570905899952785850368), (𝒜 28793791519163420521372979020808847360), (𝒜 32988099981847979967451949740056379392), (𝒜 37034065110164434838087388022645456896), (𝒜 40932774550436256336827054431118819328), (𝒜 44685909357585205049546350549046132736), (𝒜 48295665490803897400597468017472831488), (𝒜 51764679683846254730884345178043187200), (𝒜 55095960189112116466275342780035235840), (𝒜 58292822712669940797202977053126688768), (𝒜 61358831695837163701182787859156828160), (𝒜 64297746970365926293693147351628120064), (𝒜 67113475706471994212857378848670482432), (𝒜 69810029490341240416938126369802420224), (𝒜 72391486302668478888494641661324820480), (𝒜 74861957126418211574601183451070595072), (𝒜 77225556877774513610475115396020043776), (𝒜 79486379340596442327220124474601897984), (𝒜 81648475772060392429124912842354458624), (𝒜 83715836852123217328925934065025024000), (𝒜 85692377653757411462799652551999356928), (𝒜 87581925322909688752503563759508258816), (𝒜 89388209174785145377279630360266670080), (𝒜 91114852927979880103999574261071085568), (𝒜 92765368819762796421699396889925910528), (𝒜 94343153364283563322339620784045031424), (𝒜 95851484536817116628567761059506552832), (𝒜 97293520185631335364948655953114300416), (𝒜 98672297494715394112873956169746481152), (𝒜 99990733335971423313955774443955421184), (𝒜 101251625369218207621621237307538407424), (𝒜 102457653762577922439918024754420776960), (𝒜 97605836040583203902023186225351884800), (𝒜 79106380999747104865917814822271975424), (𝒜 60071709889557568540095534584301617152), (𝒜 40526752169500298294722884764488957952), (𝒜 20495290321308373760327379735682220032), (𝒜 0)], 28), ([(𝒝 1142734434567917837822110951647874121727), (𝒝 1094578042380920855355808432687042002943), (𝒝 1044645055892826431083804734653380689919), (𝒝 993092541860157066450851765441557168127), (𝒝 940090023934874575969255632873654845439), (𝒝 885817232528857380343846875680523419647), (𝒝 830461698254750315574869918779590049791), (𝒝 774216254758888116665676757998520762367), (𝒝 717276517641550132474372564709948784639), (𝒝 659838404189003285706235503203080732671), (𝒝 602095754027368795607478078931506036735), (𝒝 544238103973062254006690147921020583935), (𝒝 486448661835672265007959355902952210431), (𝒝 428902514254022481604775237264370302975), (𝒝 371765093407778777574085640353354874879), (𝒝 315190917263049559828693314219855052799), (𝒝 259322608256697656876669305942467149823), (𝒝 204290186521709569697763373021239705599), (𝒝 150210626113545038818496488226869477375), (𝒝 97187656454458263251447787980368904191), (𝒝 45311786423192094969112031752573943807), (𝒜 5339474800232772702115496756791738368), (𝒜 54701227972810256197815578454552215552), (𝒜 102720653672913498772862220451507601408), (𝒜 149356370006865917655078137263372107776), (𝒜 194577705137190938109372347165121183744), (𝒜 238363909728060890805588816453794004992), (𝒜 280703332046427714083931040966865059840), (𝒜 321592575837836979583962792516751720448), (𝒜 361035658285183900505729343743563137024), (𝒜 399043182575161803438365936777514975232), (𝒜 435631536883588978578006698523554217984), (𝒜 470822129056736562739633782662230966272), (𝒜 504640663939690775750276981925399756800), (𝒜 537116468218091804654393671275207720960), (𝒜 568281865865004583846666318546932334592), (𝒜 598171605710016989276451089444545495040), (𝒜 626822341394246675091663545442517385216), (𝒜 654272162923926687736599579758017118208), (𝒜 680560178229959996963049867735786848256), (𝒜 705726142506388813080308717102164869120), (𝒜 729810132677968036353720839666682298368), (𝒜 752852264013407343873999581964343967744), (𝒜 774892445767767864996371772780048285696), (𝒜 795970172614324362539709008144137977856), (𝒜 816124348674483498467935025109139456000), (𝒜 835393140996438724111701744964318789632), (𝒜 853813859450227668700795002522649493504), (𝒜 871422860178931565438398836325765611520), (𝒜 888255469891214208964379396913120673792), (𝒜 904345928492704654792192247446772908032), (𝒜 919727347733848147020039660981039661056), (𝒜 934431683759823687216848404849316855808), (𝒜 948489721628246933099661332638181883904), (𝒜 961931070071445892317193441089199013888), (𝒜 974784164929887621407834062531640426496), (𝒜 987076279875833816109253496196149805056), (𝒜 998833543184952463596734972548077322240), (𝒜 1010080959480734632530879181890596634624), (𝒜 1020842435476838619977444400754543558656), (𝒜 1031140808900321029270971234641554440192), (𝒜 1040997879861656335525961474105323552768), (𝒝 12465806703644141871264338315982143487), (𝒝 12465806703644141871264338315982143487)], 26), ([(𝒝 1142734434567917837822110951647874121727), (𝒝 1094578042380920855355808432687042002943), (𝒝 1044645055892826431083804734653380689919), (𝒝 993092541860157066450851765441557168127), (𝒝 940090023934874575969255632873654845439), (𝒝 885817232528857380343846875680523419647), (𝒝 830461698254750315574869918779590049791), (𝒝 774216254758888116665676757998520762367), (𝒝 717276517641550132474372564709948784639), (𝒝 659838404189003285706235503203080732671), (𝒝 602095754027368795607478078931506036735), (𝒝 544238103973062254006690147921020583935), (𝒝 486448661835672265007959355902952210431), (𝒝 428902514254022481604775237264370302975), (𝒝 371765093407778777574085640353354874879), (𝒝 315190917263049559828693314219855052799), (𝒝 259322608256697656876669305942467149823), (𝒝 204290186521709569697763373021239705599), (𝒝 150210626113545038818496488226869477375), (𝒝 97187656454458263251447787980368904191), (𝒝 45311786423192094969112031752573943807), (𝒜 5339474800232772702115496756791738368), (𝒜 54701227972810256197815578454552215552), (𝒜 102720653672913498772862220451507601408), (𝒜 149356370006865917655078137263372107776), (𝒜 194577705137190938109372347165121183744), (𝒜 238363909728060890805588816453794004992), (𝒜 280703332046427714083931040966865059840), (𝒜 321592575837836979583962792516751720448), (𝒜 361035658285183900505729343743563137024), (𝒜 399043182575161803438365936777514975232), (𝒜 435631536883588978578006698523554217984), (𝒜 470822129056736562739633782662230966272), (𝒜 504640663939690775750276981925399756800), (𝒜 537116468218091804654393671275207720960), (𝒜 568281865865004583846666318546932334592), (𝒜 598171605710016989276451089444545495040), (𝒜 626822341394246675091663545442517385216), (𝒜 654272162923926687736599579758017118208), (𝒜 680560178229959996963049867735786848256), (𝒜 705726142506388813080308717102164869120), (𝒜 729810132677968036353720839666682298368), (𝒜 752852264013407343873999581964343967744), (𝒜 774892445767767864996371772780048285696), (𝒜 795970172614324362539709008144137977856), (𝒜 816124348674483498467935025109139456000), (𝒜 835393140996438724111701744964318789632), (𝒜 853813859450227668700795002522649493504), (𝒜 871422860178931565438398836325765611520), (𝒜 888255469891214208964379396913120673792), (𝒜 904345928492704654792192247446772908032), (𝒜 919727347733848147020039660981039661056), (𝒜 934431683759823687216848404849316855808), (𝒜 948489721628246933099661332638181883904), (𝒜 961931070071445892317193441089199013888), (𝒜 974784164929887621407834062531640426496), (𝒜 987076279875833816109253496196149805056), (𝒜 998833543184952463596734972548077322240), (𝒜 1010080959480734632530879181890596634624), (𝒜 1020842435476838619977444400754543558656), (𝒜 1031140808900321029270971234641554440192), (𝒜 1040997879861656335525961474105323552768), (𝒜 1050434444042671398838637884522224418816), (𝒝 9140484425881416996698753597054124031)], 24)]⟩
-- subcell a ∈ [2749/4000, 2129/3000]
set_option maxRecDepth 100000 in
def hd1B : BCell2 := ⟨⟨(𝒜 12677524864656889348), (𝒜 13091039377642545131)⟩, [(𝒝 29859988010344382463), (𝒝 28599668158291247103), (𝒝 27295921231288598527), (𝒝 25952559834291240959), (𝒝 24573682114262728703), (𝒝 23163621130345906175), (𝒝 21726890827821613055), (𝒝 20268129995882233855), (𝒝 18792045610771939327), (𝒝 17303356930546204671), (𝒝 15806741619757023231), (𝒝 14306785050148995071), (𝒝 12807933755024998399), (𝒝 11314453822455152639), (𝒝 9830394805807480831), (𝒝 8359559521269448703), (𝒝 6905479899562115071), (𝒝 5471398872183996415), (𝒝 4060258107383611391), (𝒝 2674691271808778239), (𝒝 1317022382564573183), (𝒜 10731266840199168), (𝒜 1306852176831709184), (𝒜 2569912306670501888), (𝒜 3798759935894880256), (𝒜 4992504310467133440), (𝒜 6150498630357745664), (𝒜 7272321894215319552), (𝒜 8357760065431666688), (𝒜 9406786969352011776), (𝒜 10419545273901514752), (𝒜 11396327848739340288), (𝒜 12337559743324225536), (𝒜 13243780972635226112), (𝒜 14115630252466110464), (𝒜 14953829784117837824), (𝒜 15759171151756001280), (𝒜 16532502363907293184), (𝒜 17274716044950241280), (𝒜 17986738760527642624), (𝒜 18669521443745693696), (𝒜 19324030876492234752), (𝒜 19951242170022756352), (𝒜 20552132182654582784), (𝒜 21127673808450224128), (𝒜 21678831068556296192), (𝒜 22206554936881184768), (𝒜 22711779832482496512), (𝒜 23195420713686138880), (𝒜 23658370711525785600), (𝒜 24101499243279155200), (𝒜 24525650551474487296), (𝒜 24931642616760500224), (𝒜 25320266397797842944), (𝒜 25692285355088150528), (𝒜 26048435219599458304), (𝒜 26389423970838380544), (𝒜 26715931992861442048), (𝒜 27028612379603632128), (𝒜 27328091364660346880), (𝒜 27614968852990918656), (𝒜 27889819035149271040), (𝒜 28153191066744389632), (𝒜 28405609798249218048)], [(𝒝 31979404448493469695), (𝒝 30631957047059415039), (𝒝 29185684412051750911), (𝒝 27649577040067166207), (𝒝 26033263278680965119), (𝒝 24346891068716875775), (𝒝 22601002330345177087), (𝒝 20806403191551819775), (𝒝 18974033289431482367), (𝒝 17114837276812115967), (𝒝 15239641448497283071), (𝒝 13359038082762932223), (𝒝 11483279695051489279), (𝒝 9622184948911833087), (𝒝 7785057488465821695), (𝒝 5980618473682763775), (𝒝 4216953135400222719), (𝒝 2501471240250720255), (𝒝 840880981941420031), (𝒜 758824498249072640), (𝒜 2292369004410437632), (𝒜 3755184814378975232), (𝒜 5143395178953834496), (𝒜 6453789182430019584), (𝒜 7683790356873216000), (𝒜 8831420401356636160), (𝒜 9895259281849057280), (𝒜 10874402884850548736), (𝒜 11768419279324577792), (𝒜 12577304511485313024), (𝒜 13301438723804626944), (𝒜 13941543258204143616), (𝒜 14480592735070846976), (𝒜 14918426786097266688), (𝒜 15275813471871041536), (𝒜 15554512813467631616), (𝒜 15756435583938854912), (𝒜 15883613979507949568), (𝒜 15938174975974834176), (𝒜 15922316316912910336), (𝒜 15838285044436172800), (𝒜 15688358455129669632), (𝒜 15474827344056680448), (𝒜 15199981386938187776), (𝒜 14866096502329049088), (𝒜 14475424033316798464), (𝒜 14030181588453556224), (𝒜 13532545385490284544), (𝒜 12984643947270766592), (𝒜 12388553006289780736), (𝒜 11746291482993098752), (𝒜 11059818412191514624), (𝒜 10331030701306019840), (𝒜 9561761613673922560), (𝒜 8753779879608057856), (𝒜 7908789347229368320), (𝒜 7028429093766955008), (𝒜 6114273925904990208), (𝒜 5167835206161268736), (𝒜 4190561948959506432), (𝒜 3183842136751603712), (𝒜 2149004212803993600), (𝒜 1087318712463130624), (𝒜 0)], [((𝒜 9525639402341007360), (𝒜 9878032926321410048)), ((𝒜 9516126048471744512), (𝒜 9874609509459034112)), ((𝒜 9500285788445736960), (𝒜 9864345335109779456)), ((𝒜 9478141500496805888), (𝒜 9847258576555343872)), ((𝒜 9449724983438737408), (𝒜 9823379339268325376)), ((𝒜 9415076730474856448), (𝒜 9792749389792411648)), ((𝒜 9374245645008764928), (𝒜 9755421784429035520)), ((𝒜 9327288702784765952), (𝒜 9711460405028585472)), ((𝒜 9274270565827346432), (𝒜 9660939411600179200)), ((𝒜 9215263154085298176), (𝒜 9603942621990879232)), ((𝒜 9150345181038379008), (𝒜 9540562830948827136)), ((𝒜 9079601659994177536), (𝒜 9470901080213684224)), ((𝒜 9003123387752513536), (𝒜 9395065892921933824)), ((𝒜 8921006412297928704), (𝒜 9313172484104650752)), ((𝒜 8833351491264708608), (𝒜 9225341959827095552)), ((𝒜 8740263547012907008), (𝒜 9131700515975987200)), ((𝒜 8641851124439056384), (𝒜 9032378647129882624)), ((𝒜 8538225856873496576), (𝒜 8927510374790463488)), ((𝒜 8429501944476729344), (𝒜 8817232502910353408)), ((𝒜 8315795649899528192), (𝒜 8701683907445129216)), ((𝒜 8197224814226702336), (𝒜 8581004865533116416)), ((𝒜 8073908396425740288), (𝒜 8455336428061065216)), ((𝒜 7945966038833692672), (𝒜 8324819838937595904)), ((𝒜 7813517659974139904), (𝒜 8189596002685026304)), ((𝒜 7676683076365189120), (𝒜 8049805001205219328)), ((𝒜 7535581653821816832), (𝒜 7905585659585232896)), ((𝒜 7390331988621656064), (𝒜 7757075160288460800)), ((𝒜 7241051618249015296), (𝒜 7604408704036765696)), ((𝒜 7087856761465470976), (𝒜 7447719215672328192)), ((𝒜 6930862086633291776), (𝒜 7287137092365189120)), ((𝒜 6770180507570274304), (𝒜 7122789991851229184)), ((𝒜 6605923005627367424), (𝒜 6954802657680687104)), ((𝒜 6438198476344918016), (𝒜 6783296778608312320)), ((𝒜 6267113599798345728), (𝒜 6608390879222693888)), ((𝒜 6092772732485763072), (𝒜 6430200238861975552)), ((𝒜 5915277819650244608), (𝒜 6248836835913498624)), ((𝒜 5734728326124142592), (𝒜 6064409314863349760)), ((𝒜 5551221184386826240), (𝒜 5877022973428236288)), ((𝒜 5364850758023905280), (𝒜 5686779767236329472)), ((𝒜 5175708819447087104), (𝒜 5493778329943146496)), ((𝒜 4983884540029173760), (𝒜 5298114006567878656)), ((𝒜 4789464491664343040), (𝒜 5099878897969790976)), ((𝒜 4592532658294095872), (𝒜 4899161915072184320)), ((𝒜 4393170456157356032), (𝒜 4696048840837431296)), ((𝒜 4191456761808420864), (𝒜 4490622398835458048)), ((𝒜 3987467946627694592), (𝒜 4282962326878945280)), ((𝒜 3781277917254778880), (𝒜 4073145454919942144)), ((𝒜 3572958160534634496), (𝒜 3861245785815384064)), ((𝒜 3362577792725155840), (𝒜 3647334578424643584)), ((𝒜 3150203611842084864), (𝒜 3431480432015704064)), ((𝒜 2935900152772165632), (𝒜 3213749371426308096)), ((𝒜 2719729744298901504), (𝒜 2994204932476764160)), ((𝒜 2501752567889920000), (𝒜 2772908246929768448)), ((𝒜 2282026717272866816), (𝒜 2549918126812692480)), ((𝒜 2060608258967601152), (𝒜 2325291147615797248)), ((𝒜 1837551293002940416), (𝒜 2099081730097938432)), ((𝒜 1612908013532741632), (𝒜 1871342220531990528)), ((𝒜 1386728769401651200), (𝒜 1642122969071222784)), ((𝒜 1159062123972657152), (𝒜 1411472406203072512)), ((𝒜 929954914468102144), (𝒜 1179437117122543616)), ((𝒜 699452310220177408), (𝒜 946061913924567040)), ((𝒜 467597870015447040), (𝒜 711389905632100352)), ((𝒜 234433598264967168), (𝒜 475462565858639872)), ((𝒜 0), (𝒜 238319798340026368))], [(𝒜 348820495052832768), (𝒜 255950479790440448)], [(0, 8, 58), (8, 8, 62), (16, 8, 63), (24, 8, 60), (32, 8, 54), (40, 8, 42), (48, 8, 34), (56, 6, 28)], [26, 24], [([(𝒝 589915889491007783999039241996243828735), (𝒝 565059872123968801091950653909646704639), (𝒝 538380850965172875443845674311239073791), (𝒝 510044671404434683839826039715426992127), (𝒝 480228945105328584614421270909335633919), (𝒝 449120868535105039838389301901332054015), (𝒝 416914905797190661218915585664596574207), (𝒝 383810394768970032133005338917801558015), (𝒝 350009136136187946894061908899489906687), (𝒝 315713023108537221014631733877473804287), (𝒝 281121765575525703482061060231347044351), (𝒝 246430756583667330527002688656437673983), (𝒝 211829121661440286970266808861830676479), (𝒝 177497983182476601695580556033112670207), (𝒝 143608963088845062355356632953164660735), (𝒝 110322938386525386669868158156607062015), (𝒝 77789055259554970854859433397735915519), (𝒝 46143999776649855877246465490808733695), (𝒝 15511516270322958468099671737040371711), (𝒜 13997841316061704748659481382213386240), (𝒜 42286744346863705378979892285052813312), (𝒜 69270933220329463990131061848289574912), (𝒜 94878894536112925190664244664033345536), (𝒜 119051397353961776042142464834738847744), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 58), ([(𝒝 589915889491488677516426444256569196543), (𝒝 565059872123968801091950653909646704639), (𝒝 539260017353888842042263640965474418687), (𝒝 512720481130910791156684537525866332159), (𝒝 485479282091285513401198466042727235583), (𝒝 457622024436782439110386085873263312895), (𝒝 429237885967625063290920772487532773375), (𝒝 400418510908574662165693382484008370175), (𝒝 350009136136187946894061908899489906687), (𝒝 315713023108537221014631733877473804287), (𝒝 281121765575525703482061060231347044351), (𝒝 246430756583667330527002688656437673983), (𝒝 211829121661440286970266808861830676479), (𝒝 177497983182476601695580556033112670207), (𝒝 143608963088845062355356632953164660735), (𝒝 110322938386525386669868158156607062015), (𝒝 77789055259554970854859433397735915519), (𝒝 46143999776649855877246465490808733695), (𝒝 15511516270322958468099671737040371711), (𝒜 13997841316061704748659481382213386240), (𝒜 42286744346863705378979892285052813312), (𝒜 69270933220329463990131061848289574912), (𝒜 94878894536112925190664244664033345536), (𝒜 119051397353961776042142464834738847744), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 58), ([(𝒝 521968329442110936140909317670435815423), (𝒝 499937274121157498035953856561402609663), (𝒝 477147090639934804449391741215019368447), (𝒝 453664425342654127682965921682801295359), (𝒝 429560915998347178367919998082968715263), (𝒝 404912306764760464588026619851561762815), (𝒝 379797503784676654331651779628573392895), (𝒝 354297595538256699185055878382874525695), (𝒝 350009136136187946894061908899489906687), (𝒝 315713023108537221014631733877473804287), (𝒝 281121765575525703482061060231347044351), (𝒝 250090143697532972671161587729172529151), (𝒝 223889433023202267385385804989097574399), (𝒝 197782616597531232815429746629531402239), (𝒝 171840482747888299200465093411116941311), (𝒝 146129506705672061147950188065156235263), (𝒝 77789055259554970854859433397735915519), (𝒝 46143999776649855877246465490808733695), (𝒝 15511516270322958468099671737040371711), (𝒜 13997841316061704748659481382213386240), (𝒜 42286744346863705378979892285052813312), (𝒜 69270933220329463990131061848289574912), (𝒜 94878894536112925190664244664033345536), (𝒜 119051397353961776042142464834738847744), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 62), ([(𝒝 576951069998089727889945943791475097599), (𝒝 552599322538245243037763859595762073599), (𝒝 527408482398580224003939186083312435199), (𝒝 501452216270032131283717048252760063999), (𝒝 474809708051630427634534132894767513599), (𝒝 447564680587066913274681608055973478399), (𝒝 419804351780072529611663726965319270399), (𝒝 391618351753308901641147002451813990399), (𝒝 363097628131389579375625339472655155199), (𝒝 334333365846597866784173609750154444799), (𝒝 305415946166582959052047741499526348799), (𝒝 276433967088553345438199932670233804799), (𝒝 247473343990170563535031683839426559999), (𝒝 218616505708174561526789541174706175999), (𝒝 189941697222030363477459118303530188799), (𝒝 161522396085299086961088708103215513599), (𝒝 77789055259554970854859433397735915519), (𝒝 46143999776649855877246465490808733695), (𝒝 15511516270322958468099671737040371711), (𝒜 13997841316061704748659481382213386240), (𝒜 42286744346863705378979892285052813312), (𝒜 69270933220329463990131061848289574912), (𝒜 94878894536112925190664244664033345536), (𝒜 119051397353961776042142464834738847744), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 62), ([(𝒝 466623087290883825815503919032840486911), (𝒝 446928024448417489012772603587861676031), (𝒝 426554325171873068023456886236720922623), (𝒝 405561569173540298271029676033630535679), (𝒝 384013798340764981659889191012985208831), (𝒝 361978725541815772697481389026163294207), (𝒝 339526890359028666920307165150993973247), (𝒝 316730783314954851453343805575578779647), (𝒝 293663960493612140136491182989743489023), (𝒝 270400169907317394358600634669492862975), (𝒝 247012509585239484153056330005092499455), (𝒝 223572635293586367582953507386269106175), (𝒝 200150033165333448686810314117952307199), (𝒝 176811369509430493697198730394069893119), (𝒝 153619926839389614175094820616332640255), (𝒝 130635131898087608110860741309294968831), (𝒝 107912178291650072017790849732550066175), (𝒝 85501743425144495731407473366037168127), (𝒝 63449796852190050683054928441152372735), (𝒝 41797494974513162296408762602141777919), (𝒝 20581155289499020676598321702525468671), (𝒜 167697885939582170989235425712799744), (𝒜 20422225125300414468835024929315356672), (𝒜 40160110385509688247978522921616277504), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 63), ([(𝒝 539413436216377817759253827492167811071), (𝒝 516646063975900552590196605636199841791), (𝒝 493094192166460703025759811388198354943), (𝒝 468826694571225699594061065352202158079), (𝒝 443917603220448358416611789034951278591), (𝒝 418445193775885837123437992387593371647), (𝒝 392491009563476073768379637079251877887), (𝒝 366138849184118729830066333120397836287), (𝒝 339473743021254596334522942722978873343), (𝒝 312580943326264813056824731200080838655), (𝒝 285544950973985102094927559047602241535), (𝒝 258448599592085620080316701309828857855), (𝒝 231372214725483705086979969555575603199), (𝒝 204392862219762001544497966854407454719), (𝒝 177583696273663997864305680706579726335), (𝒝 151013413838650944667156166593417838591), (𝒝 124745818385978909351648103081082617855), (𝒝 98839492686090502250945654434633351167), (𝒝 73347577261935443103902007692378505215), (𝒝 48317648662300555125813325248090603519), (𝒝 23791689692136748497489241325155909631), (𝒜 193857730928135862732829905244913664), (𝒜 23607967393939871071964816886445637632), (𝒜 46424842087533887743569286049220788224), (𝒜 141740914229277597925173375119917056000), (𝒜 162910951951163157861055449459652034560), (𝒜 182535315515268531074652499501100564480), (𝒜 200597326971246911526586410502115557376), (𝒜 217089018597809887745213736376831311872), (𝒜 232010317460482105193070201168445046784), (𝒜 245368235950153743430808653628392341504), (𝒜 257176080476642639420881443328628883456), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 63), ([(𝒝 394505563490582635700353649798620905471), (𝒝 377854411680329261748350462914767880191), (𝒝 360629508043123701197809545798163103743), (𝒝 342881224128530574274214895013676974079), (𝒝 324663704023163851612094634572478676991), (𝒝 306034195437176453069334116533165621247), (𝒝 287052335920522062506036852388934975487), (𝒝 267779412441689136809908049883208613887), (𝒝 248277612845994294123639877735383302143), (𝒝 228609287244153846244545197396098809855), (𝒝 208836236219921034100817606661935988735), (𝒝 189019040998689872212780234429018669055), (𝒝 169216448493741903374601744603624243199), (𝒝 149484821603729996307846251334567198719), (𝒝 129877662404166829390855519299002433535), (𝒝 110445213116930306640109045526657236991), (𝒝 91234137066829477033308188441424429055), (𝒝 72287279365447787866821058331062304767), (𝒝 53643504880700865047994489237632188415), (𝒝 35337609210784660619498736450032107519), (𝒝 17400296911818963667383153424211116031), (𝒜 141779844998395579813704423350206464), (𝒜 17265929719773584391566159584566444032), (𝒜 33953285658159125281153808452523393024), (𝒜 50188631306767065960414930881990361088), (𝒜 65960198160417267312534897885834117120), (𝒜 81259440796719691887599334831341699072), (𝒜 96080797010649147410511518577350148096), (𝒜 110421438983497477264822587236154343424), (𝒜 124281020899756392486376890914253570048), (𝒜 137661427666083851364645274999320477696), (𝒜 150566528631318106205091174007883956224), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 60), ([(𝒝 480734161643196192729069667363674128383), (𝒝 460443503546845090465546988925929652223), (𝒝 439453686480261377434403234583955898367), (𝒝 417826091896310659318754161572194549759), (𝒝 395626698362838722958680130208162381823), (𝒝 372925266442162742315715546897979539455), (𝒝 349794468892876457298581216382456692735), (𝒝 326308988411860655037303817310134337535), (𝒝 302544605480937095289981892556297863167), (𝒝 278577298314299662623331998935476600831), (𝒝 254482375486957549821805902125902856191), (𝒝 230333659695714890279083956281102303231), (𝒝 206202738392610753117223490389698150399), (𝒝 182158293931809996859643260749836451839), (𝒝 158265522543221740121335485091431841791), (𝒝 134585648084375034466606173347930701823), (𝒝 111175533262434459122457439642669023231), (𝒝 88087388009790661882904868105691856895), (𝒝 65368572038001266898131975920158769151), (𝒝 43061486352972503474920082109827645439), (𝒝 21203546723735029740609107618854600703), (𝒜 172769210959005987543947049286238208), (𝒜 21039810377791640500531139423663816704), (𝒜 41374585877790094867592384405756182528), (𝒜 61158553460689250912645261321553575936), (𝒜 80377372333873891582155003861286256640), (𝒜 99020629269119265321880405257521987584), (𝒜 117081546308857386625266469035533402112), (𝒜 134556677547170183266081258711262691328), (𝒜 151445601582323825248690536456237613056), (𝒜 167750615312273240622601039095175053312), (𝒜 183476433824312519477138306698133372928), (𝒜 267119788219469733665425352594309513216), (𝒜 275196400905509586912617342135653367808), (𝒜 281789021633329665809225484193471922176), (𝒜 286930117061273317792684076544825491456), (𝒜 290654934730810370173326654723999137792), (𝒜 293000962045578456116966966964820901888), (𝒜 294007434783809647543579543612912828416), (𝒜 293714894158742123670917162188171902976), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 60), ([(𝒝 309093206587447398222106684028996288511), (𝒝 296047109440256076837864914864551493631), (𝒝 282551480503426785019657904272204365823), (𝒝 268645785643138818537652034106745159679), (𝒝 254372446490157494014759122094818066431), (𝒝 239776316349324422809978647708967108607), (𝒝 224904120953440691903759336947631259647), (𝒝 209803878346775461994548191847459586047), (𝒝 194524312406248498056036942381238452223), (𝒝 179114274142937739494811268305991499775), (𝒝 163622184016195520227007439416911200255), (𝒝 148095507123979780307519097886501502975), (𝒝 132580271389553863590197723164521267199), (𝒝 117120636872215880287324673047391109119), (𝒝 101758522190129227406521932789428781055), (𝒝 86533291881854309979281809601495826431), (𝒝 71481506437356448452937313727310462975), (𝒝 56636734794951111835098403633551638527), (𝒝 42029427391233791072731851764621377535), (𝒝 27686846409597679186380724130199633919), (𝒝 13633048721697353976647369627661238271), (𝒜 111083824857317817095796937608658944), (𝒜 13527772674683002915135756900889526272), (𝒜 26602235581680247599202049686664904704), (𝒜 39322550606346765952917290652163637248), (𝒜 51679497181624681697864149873742315520), (𝒜 63666380010279627957852843617772634112), (𝒜 75278841131496751650460101317876514816), (𝒜 86514664962954682125061631682862383104), (𝒜 97373580559870286417015160491011473408), (𝒜 107857064737520569521781025799369916416), (𝒜 117968149112061305549942043144464891904), (𝒜 127711233547957068678180026623866175488), (𝒜 137091907965787322278006536437598519296), (𝒜 146116783979485921355725688402987712512), (𝒜 154793337396338447625557518326947643392), (𝒜 163129762234639290705500446893790986240), (𝒜 171134836584809586469199711060226998272), (𝒜 178817800374586133956065971035952906240), (𝒜 186188244871907375930331908617422241792), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 54), ([(𝒝 405098320959703757640391352575286312959), (𝒝 388000073774807481909530613347055042559), (𝒝 370312669114692376707720733488232529919), (𝒝 352087831041174501200652294448113254399), (𝒝 333381157448446138082401962598921666559), (𝒝 314251433188757638997105683032849776639), (𝒝 294759897123073671934772839104475299839), (𝒝 274969481818964926725408056183451811839), (𝒝 254944044910019541998936761175029841919), (𝒝 234747610652167770259829574894438318079), (𝒝 214443639019183504997703398269103636479), (𝒝 194094337885834480594865859107833774079), (𝒝 173760031562179473706201447269400575999), (𝒝 153498596331145085213361511836785049599), (𝒝 133364970837363541373678114868538900479), (𝒝 113410746342422993820481966796502466559), (𝒝 93683839114888294554357670439110574079), (𝒝 74228244688333712106799955949377290239), (𝒝 55083871480267068388918057503691898879), (𝒝 36286449375664510640692518415079833599), (𝒝 17867507370010627194004368430737653759), (𝒜 145586735575018438001562658296299520), (𝒜 17729532322439586871291512830568693760), (𝒜 34864955742287745363961202686107320320), (𝒜 51536232071724120513895762105299107840), (𝒜 67731276812759639636316637093271961600), (𝒜 83441315092281066481888826573675560960), (𝒜 98660635356066953917157838144436961280), (𝒜 113386333856447644478572840456887992320), (𝒜 127618055492520301266062297816251760640), (𝒜 141357735782039220530946269892606689280), (𝒜 154609347968635529941166458459725496320), (𝒜 167378658525557631356588574312014807040), (𝒜 179672993616541181167733316091830599680), (𝒜 191501018439158810903566260739464232960), (𝒜 202872530804927127545455104304202383360), (𝒜 213798269814487060978779282105119539200), (𝒜 224289740054853300428244981867358453760), (𝒜 234359051398168594879183002795193139200), (𝒜 244018774183912853151930320361472655360), (𝒜 292164790781175592973152132619095244800), (𝒜 289399133358394369824768611712931725312), (𝒜 285460179600656090579495390311474003968), (𝒜 280390166569997506330560964076572246016), (𝒜 274231077553532679756629579968133726208), (𝒜 267024442501019467112252676062077517824), (𝒜 258811169069874501529704928111686057984), (𝒜 249631401391998446057983482062495023104), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 54), ([(𝒝 213376975670052610750772435890143756287), (𝒝 204370835469498504336776915513316999167), (𝒝 195054369025286373031854535569127243775), (𝒝 185454820893388541902948749455728312319), (𝒝 175601476089078014117692186024495546367), (𝒝 165525298290403800005382060028138094591), (𝒝 155258543772620665440354335668203159551), (𝒝 144834360935128470640068890265913393151), (𝒝 134286385436293320709853168867135717375), (𝒝 123648340699277173503046401319055130623), (𝒝 112953652923546605426729985756201222143), (𝒝 102235088791889523945937860450450407423), (𝒝 91524422859207144490372242973969612799), (𝒝 80852140233866852352034252828578938879), (𝒝 70247178685374244400443779015291961343), (𝒝 59736712819989358394188235256121786367), (𝒝 49345981519096694478203819064425447423), (𝒝 39098158499819611188806027806267932671), (𝒝 29014264677306369240372619350443556863), (𝒝 19113120013039868784595047125436334079), (𝒝 9411331738781718164826222423365910527), (𝒜 76684734859128677538724549446598656), (𝒜 9338656299646613061253330312812822528), (𝒜 18364378295953511845731974589915856896), (𝒜 27145620625735274833300481149293821952), (𝒜 35676018035175765724122587622518292480), (𝒜 43950948545387599649566843785537650688), (𝒜 51967403715942633881979034008324931584), (𝒜 59723854059149108511121520444357738496), (𝒜 67220112533114266395628344844895649792), (𝒜 74457198630893001011160589226144169984), (𝒜 81437205174562683181375743020494749696), (𝒜 88163169531987764379547220888059379712), (𝒜 94638950605020700011509395648470319104), (𝒜 100869112603276704743119515930001932288), (𝒜 106858816316819400609438145739287953408), (𝒜 112613718339857199256886508118616309760), (𝒜 118139878470361397468463131444304150528), (𝒜 123443675327447100963159860783622389760), (𝒜 128531730071663715261805945496700715008), (𝒜 133410837991415054887243861322662674432), (𝒜 138087907629172351684271680989098409984), (𝒜 142569907048371073991428589941564637184), (𝒜 146863816796804361701374460497628233728), (𝒜 150976589094032176980399341195520638976), (𝒜 154915112754499977641580127164473278464), (𝒜 158686183358180608747738181820645113856), (𝒜 162296478185468539867448363743029755904), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 42), ([(𝒝 316403241427108990950859345589612576767), (𝒝 303048604905272444849371534571966824447), (𝒝 289233805195327320704827635296408436735), (𝒝 274999241528698735223507556777873899519), (𝒝 260388338805043849764918770062640283647), (𝒝 245447011107034646342843070140657958911), (𝒝 230223089228105720327736254731986665471), (𝒝 214765726836244447881471751264845955071), (𝒝 199124800124986475660789791992196366335), (𝒝 183350315428740446561745400174072561663), (𝒝 167491838347668244578186937583097872383), (𝒝 151597956526300642087495364706475966463), (𝒝 135715786445382938220216439475588300799), (𝒝 119890532546830236677843541082956103679), (𝒝 104165104821481471451734132403243843583), (𝒝 88579798776751073008502892335776923647), (𝒝 73172039555885979548690494655209406463), (𝒝 57976190000475451717278332330853793791), (𝒝 43023420698019794895700930531430498303), (𝒝 28341638580829882063483458231866490879), (𝒝 13955469464057528572190205513887121407), (𝒜 113710950308553266401473356592316416), (𝒜 13847703645171601180878192907185553408), (𝒜 27231376775244303253224295550005805056), (𝒜 40252526447907123829738192586116431872), (𝒜 52901714030272857438074486220159713280), (𝒜 65172085881749851977923134781724295168), (𝒜 77059180976024862563006430307600564224), (𝒜 88560731332394366537488478133242822656), (𝒜 99676459598248199752272936588502106112), (𝒜 110407877515451517876922321171459866624), (𝒜 120758088397690959130260683170152185856), (𝒜 130731596165948162313486246771249119232), (𝒜 140334122942071709464125179309477330944), (𝒜 149572436704247962052049908559687712768), (𝒜 158454190062133267379257141666238169088), (𝒜 166987770822037837618910195453641359360), (𝒜 175182164675667588252862463331855761408), (𝒜 183046830074467482858070692569924239360), (𝒜 190591585119257736739057070576330866688), (𝒜 197826506114056847237201980635744305152), (𝒜 204761837300187339544912097554804506624), (𝒜 211407911178850566712599424957178445824), (𝒜 217775078763513425019634207375237316608), (𝒜 223873649061494897226290102977414823936), (𝒜 229713837060674009010364916987701755904), (𝒜 235305719497418559098321825291479023616), (𝒜 240659197689122767053422824669518495744), (𝒜 239524403783545613253113000440912412672), (𝒜 228528466750612662317792149813514469376), (𝒜 216680832801967924807124486632329183232), (𝒜 204017639751397605358201866854946832384), (𝒜 190573879364628254371797708008000061440), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 42), ([(𝒝 109738519154921236317030301479414530047), (𝒝 105106714407446209416770071175289110527), (𝒝 100315310704521555289615034799458615295), (𝒝 95378319760476093773600537187157278719), (𝒝 90310802685813415439622212455369801727), (𝒝 85128683917394704226310185512108818431), (𝒝 79848552667194663083637722648351342591), (𝒝 74487456961370160463102295725091848191), (𝒝 69062695420488416543741189373502160895), (𝒝 63591611802033137317697059689913647103), (𝒝 58091397003095821563518476886447489023), (𝒝 52578902735232847273748494006987259903), (𝒝 47070470464484383421166293571390668799), (𝒝 41581778502149054738390343620210196479), (𝒝 36127709372281851524175257971116212223), (𝒝 30722238814487434100003334598560841727), (𝒝 25378347036492359335905477864303099903), (𝒝 20107952144233065073828635332011098111), (𝒝 14921865070296853616564420690149638143), (𝒝 9829764809791799217345902400954695679), (𝒝 4840192363990689407876755808046809087), (𝒜 39438506515535119849282830153547776), (𝒜 4802815814601629087019131397983961088), (𝒜 9444691364053099761036944068959010816), (𝒜 13960832464022808521977270576445652992), (𝒜 18347965502043269052460208893282222080), (𝒜 22603713421653379244058051106148712448), (𝒜 26726528999697906629681363538111627264), (𝒜 30715625629684598034199967807272124416), (𝒜 34570907117072000956106601066116677632), (𝒜 38292897781120810769664557464802033664), (𝒜 41882673947872786221858142240024559616), (𝒜 45341797717692912619941288987907325952), (𝒜 48672253701027199169850789994046685184), (𝒜 51876389243941047093696930685332226048), (𝒜 54956858510303228476428006136446189568), (𝒜 57916570653127755783150033628519464960), (𝒜 60758642190744031113720315478789849088), (𝒜 63486353609313913672360006897327144960), (𝒜 66103110132627351120824776961627783168), (𝒜 68612406537402044747664563731349635072), (𝒜 71017795846254099925141732253881073664), (𝒜 73322861693080213451476345538283044864), (𝒜 75531194132408545170837464339382796288), (𝒜 77646368649724135645310690956459114496), (𝒜 79671928121635876985271712572447391744), (𝒜 81611367474813701934503178899581566976), (𝒜 83468120795152633892602997736927657984), (𝒜 85245550648362302962629651963481948160), (𝒜 86946939382614205567789765208781619200), (𝒜 88575482195594003263413199040833126400), (𝒜 90134281765200445605137676268073910272), (𝒜 91626344254230940117589188150053306368), (𝒜 93054576516904661541596947468316049408), (𝒜 94421784348885482277279399166445879296), (𝒜 95730671636956633568618921665576828928), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 34), ([(𝒝 217818733562948680351827415671559421951), (𝒝 208625117210411817090218073196144361471), (𝒝 199114714713668557457140769202534088703), (𝒝 189315337764489962595891587082124001279), (𝒝 179256880989131307647619099092972470271), (𝒝 168970952620476703583353540972608749567), (𝒝 158490480395941997010375894097522065407), (𝒝 147849302747974001042600819589075959807), (𝒝 137081755511003090363964297813744943103), (𝒝 126222264111209752458138255691031248895), (𝒝 115304950563927500410397007300815486975), (𝒝 104363263638994356514540177234744836095), (𝒝 93429639325749729624166137060340531199), (𝒝 82535197325259122600619683232633323519), (𝒝 71709477789575268264197763141023563775), (𝒝 60980221004650040057739339678741430271), (𝒝 50373191236578474189421152381588996095), (𝒝 39912044597740573865765285187066789887), (𝒝 29618239584778490990481492360724217855), (𝒝 19510987924557487932880760948989624319), (𝒝 9607242552973954393110391640568102911), (𝒜 78281041233120378930227267946676224), (𝒜 9533054266895619571542766209478950912), (𝒜 18746660039276716722373904585598173184), (𝒜 27710696938647158329624608334317355008), (𝒜 36418667209001716103568601156335697920), (𝒜 44865852658114432104437948225842839552), (𝒜 53049182220412276024980662436533108736), (𝒜 60967094569651059191420230226971459584), (𝒜 68619398770383901074116253932341690368), (𝒜 76007135537924137540612991086636302336), (𝒜 83132441259541454086917123611383824384), (𝒜 89998416530412636099485406027262722048), (𝒜 96609000581149637194153858153700130816), (𝒜 102968852632153252578681716355945725952), (𝒜 109083240902978625992250446407828242432), (𝒜 114957939738223559612614672234095575040), (𝒜 120599135079532461345369963146785062912), (𝒜 126013338326428029287793910797607895040), (𝒜 131207308468726571358168057133853048832), (𝒜 136187982248828085906908892087271292928), (𝒜 140962412020751201776366357138517262336), (𝒜 145537710898495842539698280149744091136), (𝒜 149921004740300005374261779638844915712), (𝒜 154119390486474364363015061286634389504), (𝒜 158139900352343688325147244593472864256), (𝒜 161989471377946447517246855972099457024), (𝒜 165674919841161737390132557744246358016), (𝒜 169202920060269357521163425010249891840), (𝒜 172579987130673672576074833011199180800), (𝒜 175812463163774887772055707953240473600), (𝒜 178906506629504653099264447715871817728), (𝒜 181868084426072073774720525513504325632), (𝒜 176383369381262910143130086329506856960), (𝒜 161478737116717853477893270386346295296), (𝒜 145891413021220583290424150774115205120), (𝒜 129651632732933371758505426037325692928), (𝒜 112788446307724712225339587248550576128), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 34), ([(𝒝 27924933584647639271654123539393413119), (𝒝 26746287827931180407003839411330744319), (𝒝 25527029255719934428148999186011914239), (𝒝 24270723399926054924830890741517516799), (𝒝 22981202830131878425889122841599672319), (𝒝 21662519804789094946525487093073838079), (𝒝 20318895746295078313285568579481108479), (𝒝 18954668830541447873358158843325972479), (𝒝 17574241001660178731546899875354378239), (𝒝 16182025689680857775703346170833141759), (𝒝 14782397426565802701787534736291266559), (𝒝 13379644432437021518497500345673973759), (𝒝 11977925086297271427249258702569471999), (𝒝 10581229015536324731524988882072371199), (𝒝 9193343345212984337780256457422274559), (𝒝 7817824452825888720744181009817272319), (𝒝 6457975384939456329179657228003573759), (𝒝 5116828917276311778887629999995617279), (𝒝 3797136085451053858404027961033359359), (𝒝 2501359883293383630779259739648819199), (𝒝 1231673721699727311443776689112350719), (𝒜 10035835034089055281406780312125440), (𝒜 1222162588623115121494889130067230720), (𝒜 2403371041451222025714820138968023040), (𝒜 3552584109448924296581640742219284480), (𝒜 4668968763234739430667462057866035200), (𝒜 5751920118176412417702433983163269120), (𝒜 6801044455603569182154748099465052160), (𝒜 7816141609392021255799760265192407040), (𝒜 8797187101116126002519152839968686080), (𝒜 9744314353211732040873091788869468160), (𝒜 10657797256136474472013154198004695040), (𝒜 11538033314333466717781454729647226880), (𝒜 12385527547510674462750233366322216960), (𝒜 13200877279957520410572331573963653120), (𝒜 13984757911254106404672588971161681920), (𝒜 14737909727539971010786589244024422400), (𝒜 15461125782776786791238577188209950720), (𝒜 16155240855480800616498123550123622400), (𝒜 16821121465894015280414063593437265920), (𝒜 17459656922606400076888850000699719680), (𝒜 18071751355921002238971177699807068160), (𝒜 18658316685730012715148397116559196160), (𝒜 19220266465770406926895645452895518720), (𝒜 19758510542424945651402980620228362240), (𝒜 20273950464163243690275085779059343360), (𝒜 20767475577733303965930890592717373440), (𝒜 21239959747857203905674359725841448960), (𝒜 21692258639663637960786647869449830400), (𝒜 22125207505490587190704878542389248000), (𝒜 22539619420672483219580653683081216000), (𝒜 22936283917225288648092615968481607680), (𝒜 23315965967167112571287453994760273920), (𝒜 23679405271667934438132736943739371520), (𝒜 24027315815736565217407272449464074240), (𝒜 24360385651840120353757548192800440320), (𝒜 24679276879397214688556681155596779520), (𝒜 24984625790679095153808496339546275840), (𝒜 25277043156351603767777199699253002240), (𝒜 25557114627405419189965417129338470400), (𝒜 25825401232402932442719535120231956480), (𝒜 26082439951904138841170793991451443200), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 28), ([(𝒝 111756512536672940864815215137714601983), (𝒝 107039533035629612652644158009270861823), (𝒝 102160019696851821956311767622581485567), (𝒝 97132241897583837987675041968171253759), (𝒝 91971537708703349038143736507923431423), (𝒝 86694124403246488933664452338417401855), (𝒝 81316896253983670526974402678946267135), (𝒝 75857214785050607081456455469745831935), (𝒝 70332696723200814244878949301373370367), (𝒝 64761004762131884906257173183706693631), (𝒝 59159645924183081071633138121799892991), (𝒝 53545781808839411803233620414045356031), (𝒝 47936054387110232204554439104030310399), (𝒝 42346430280439786909631991418548387839), (𝒝 36792065689211833991904612468331118591), (𝒝 31287193354403427678974088252619751423), (𝒝 25845032178171190689186752811900076031), (𝒝 20477719429778056953002504572995895295), (𝒝 15196264845208529176571716725953789951), (𝒝 10010525407648345818111672501865021439), (𝒝 4929199179757442216374747524501602303), (𝒜 40163745435719257199398814018961408), (𝒜 4891135308998632420703197631877218304), (𝒜 9618370805074533633086899162844233728), (𝒜 14217559707410974417878343639772430336), (𝒜 18685368204730199465627046090784112640), (𝒜 23019375528625260357784856049362141184), (𝒜 27218006003888615225477306868314406912), (𝒜 31280458559036979176656548538538262528), (𝒜 35206635230597174489950158565152915456), (𝒜 38997069979592936138306401785832538112), (𝒜 42652858924740879450786610268369584128), (𝒜 46175592892036902632803058276175446016), (𝒜 49567292987141058629961232261444534272), (𝒜 52830349721716946443058418975699369984), (𝒜 55967466067336982355278207676416262144), (𝒜 58981604673741524231006169696231751680), (𝒜 61875939369249313125747435048013922304), (𝒜 64653810965233579232507984384549191680), (𝒜 67318687304509243539147902876274130944), (𝒜 69874127429617360253756478014122622976), (𝒜 72323749700087451565284472387232858112), (𝒜 74671203649643748357114106727431667712), (𝒜 76920145350711624183121088833759739904), (𝒜 79074216038761639047916579511146119168), (𝒜 81137023740740088594997788897812938752), (𝒜 83112127651897746131823466235987755008), (𝒜 85003025007902949757620903020354076672), (𝒜 86813140209046295255167078898105057280), (𝒜 88545815962951344676784740733917593600), (𝒜 90204306224136207359432444452483891200), (𝒜 91791770725975810232561681590256664576), (𝒜 93311270911917202834176754887419756544), (𝒜 94765767090633120832202856370079268864), (𝒜 96158116653864400712683409691868397568), (𝒜 97491073210457917238906613303317889024), (𝒜 98767286504297667800551868696534974464), (𝒜 99989302998205955762800234691913842688), (𝒜 95329733463162962959721623116239077376), (𝒜 77302223797481523794333704843387994112), (𝒜 58731521067749401580801792380441198592), (𝒜 39642130726918929063515814350133657600), (𝒜 20057490015362754818832045226678288384), (𝒜 0)], 28), ([(𝒝 1101639113741717005306235234331706523647), (𝒝 1055141518218037658164539425546597040127), (𝒝 1007041746419431364137460118783835242495), (𝒝 957480458641608984208905744635626782719), (𝒝 906608849820996790681128774384985571327), (𝒝 854586781623723379994781558428330360831), (𝒝 801580789236505509279207640783222996991), (𝒝 747762013773430792362088495732429422591), (𝒝 693304112006773726169137079003272708095), (𝒝 638381193827668597116309536687368699903), (𝒝 583165834597821974130024714595230285823), (𝒝 527827204675344770126840137500227272703), (𝒝 472529352183943826591066837870234828799), (𝒝 417429667993269940528221466726477332479), (𝒝 362677554252508611074271625890469249023), (𝒝 308413310115598918567708910182704611327), (𝒝 254767240826735751843499569395431112703), (𝒝 201858989440722520727679948948622016511), (𝒝 149797084360219587368364845222219218943), (𝒝 98678690734482487004608770726355271679), (𝒝 48589549661031748563167203118114930687), (𝒜 395913865975679656343443594832510976), (𝒜 48214335296369516764711446887098482688), (𝒜 94813029226054648993151304036322902016), (𝒜 140149504669828317129445982759542587392), (𝒜 184190898604157970293998042734479278080), (𝒜 226913348319820917878819149132016386048), (𝒜 268301321608449333367539352672155992064), (𝒜 308346921912975903647885690120087535616), (𝒜 347049183559084913550051332153023660032), (𝒜 384413370064182268048520094626258878464), (𝒜 420450286411567097642265830976248610816), (𝒜 455175614158407388353790995138034532352), (𝒜 488609276340932357327268421284589993984), (𝒜 520774837412708970183302193073931419648), (𝒜 551698941898874217004313920228890247168), (𝒜 581410794100459091023138930771844136960), (𝒜 609941680009992026864519076769785970688), (𝒜 637324531654402335194791011559627816960), (𝒜 663593533272250354962072786777059360768), (𝒜 688783768102818534432635747726075625472), (𝒜 712930904102227047556059172951465918464), (𝒜 736070916526022750268652190444671729664), (𝒜 758239845084957553958976011232385957888), (𝒜 779473583234595368683624648659169181696), (𝒜 799807697077682726128587193532016492544), (𝒜 819277271358837162331157405432257970176), (𝒜 837916780056485210982706676135607926784), (𝒜 855759979174779121236181462798208860160), (𝒜 872839819432923826947517879596299059200), (𝒜 889188376666949998012277262622549606400), (𝒜 904836797928566789840903620503296540672), (𝒜 919815261377142510551688107941815123968), (𝒜 934152948236648911039049658428458795008), (𝒜 947878025228054087474703503147187306496), (𝒜 961017636033106940415321485408655638528), (𝒜 973597900485343359129536051003636318208), (𝒜 985643920325888434255315836346497499136), (𝒜 997179790468091845277283479919783837696), (𝒜 1008228614853682853713508873319649116160), (𝒜 1018812526069168165631644997307378696192), (𝒜 1028952708006943320787456543975308001280), (𝒝 12869204799808549661845683119824306175), (𝒝 12869204799808549661845683119824306175)], 26), ([(𝒝 1101639113741717005306235234331706523647), (𝒝 1055141518218037658164539425546597040127), (𝒝 1007041746419431364137460118783835242495), (𝒝 957480458641608984208905744635626782719), (𝒝 906608849820996790681128774384985571327), (𝒝 854586781623723379994781558428330360831), (𝒝 801580789236505509279207640783222996991), (𝒝 747762013773430792362088495732429422591), (𝒝 693304112006773726169137079003272708095), (𝒝 638381193827668597116309536687368699903), (𝒝 583165834597821974130024714595230285823), (𝒝 527827204675344770126840137500227272703), (𝒝 472529352183943826591066837870234828799), (𝒝 417429667993269940528221466726477332479), (𝒝 362677554252508611074271625890469249023), (𝒝 308413310115598918567708910182704611327), (𝒝 254767240826735751843499569395431112703), (𝒝 201858989440722520727679948948622016511), (𝒝 149797084360219587368364845222219218943), (𝒝 98678690734482487004608770726355271679), (𝒝 48589549661031748563167203118114930687), (𝒜 395913865975679656343443594832510976), (𝒜 48214335296369516764711446887098482688), (𝒜 94813029226054648993151304036322902016), (𝒜 140149504669828317129445982759542587392), (𝒜 184190898604157970293998042734479278080), (𝒜 226913348319820917878819149132016386048), (𝒜 268301321608449333367539352672155992064), (𝒜 308346921912975903647885690120087535616), (𝒜 347049183559084913550051332153023660032), (𝒜 384413370064182268048520094626258878464), (𝒜 420450286411567097642265830976248610816), (𝒜 455175614158407388353790995138034532352), (𝒜 488609276340932357327268421284589993984), (𝒜 520774837412708970183302193073931419648), (𝒜 551698941898874217004313920228890247168), (𝒜 581410794100459091023138930771844136960), (𝒜 609941680009992026864519076769785970688), (𝒜 637324531654402335194791011559627816960), (𝒜 663593533272250354962072786777059360768), (𝒜 688783768102818534432635747726075625472), (𝒜 712930904102227047556059172951465918464), (𝒜 736070916526022750268652190444671729664), (𝒜 758239845084957553958976011232385957888), (𝒜 779473583234595368683624648659169181696), (𝒜 799807697077682726128587193532016492544), (𝒜 819277271358837162331157405432257970176), (𝒜 837916780056485210982706676135607926784), (𝒜 855759979174779121236181462798208860160), (𝒜 872839819432923826947517879596299059200), (𝒜 889188376666949998012277262622549606400), (𝒜 904836797928566789840903620503296540672), (𝒜 919815261377142510551688107941815123968), (𝒜 934152948236648911039049658428458795008), (𝒜 947878025228054087474703503147187306496), (𝒜 961017636033106940415321485408655638528), (𝒜 973597900485343359129536051003636318208), (𝒜 985643920325888434255315836346497499136), (𝒜 997179790468091845277283479919783837696), (𝒜 1008228614853682853713508873319649116160), (𝒜 1018812526069168165631644997307378696192), (𝒜 1028952708006943320787456543975308001280), (𝒜 1038669420932959518134127793316638490624), (𝒝 9442905992474847385509494130460327935)], 24)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0B : bcell2Pre 64 2 hd0B = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1B : bcell2Pre 64 2 hd1B = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c60B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 60) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 5 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gmB : ([hd0B, hd1B].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 65)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_aposB : ([hd0B, hd1B].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_coverB : coverOK2 12264010351671233566 13091039377642545131 [hd0B, hd1B] = true := by decide +kernel

theorem lf_precB : ∀ cl ∈ [hd0B, hd1B], bcell2Pre 64 2 cl = true := by
  intro cl hcl
  simp only [𝓍, 𝓃, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0B
  · exact lf_pre1B

set_option maxRecDepth 100000 in
theorem lf_cenB : ∀ cl ∈ [hd0B, hd1B], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 65 := by
    have h1 := 𝒤.1 lf_gmB cl hcl
    have h2 := 𝒤.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0B, hd1B] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 65) by omega) with h | h | h | h | h | h | h
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 0 lf_c0B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 10 lf_c10B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 20 lf_c20B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 30 lf_c30B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 40 lf_c40B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 50 lf_c50B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 5 60 lf_c60B g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [3989 / 6000, 2129 / 3000], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_mainB : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (3989 / 6000 : ℝ) ≤ a → a ≤ 2129 / 3000 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 12264010351671233566 ≤ (3989 / 6000 : ℝ) := by norm_num [vz, D]
  have hq : (2129 / 3000 : ℝ) ≤ vz 13091039377642545131 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0B, hd1B], 0 < vz cl.A.lo := fun cl hcl => vz_pos_ofB (by
    have h := 𝒤.1 lf_aposB cl hcl
    simpa using h)
  exact leaf_sound [hd0B, hd1B] lf_precB lf_cenB hA 12264010351671233566 13091039377642545131 lf_coverB m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)


end WDG234HQ

theorem mo234lfCase1Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ


theorem mo234lfCase2Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_mainB m hm a h1 h2 z hz hzg ξ hξ


theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H1_R1.main mo234lfCase1Proof mo234lfCase2Proof

import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 49 / 100 ≤ a → a ≤ 111 / 200 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 111 / 200 ≤ a → a ≤ 31 / 50 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hm a hlo hhi
  rcases le_total a (111 / 200) with ha1 | ha1
  · exact h1 m hm a hlo ha1
  exact h2 m hm a ha1 hhi

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1

open Bool renaming and_eq_true → 𝒤,or_eq_true → 𝓅
open Finset renaming range → 𝒢,Ico → 𝒨,mul_sum → 𝒬,sum_congr → 𝒱,sum_Ico_consecutive → 𝒴,sum_le_sum → 𝓀,mem_Ico → 𝓄,sum_singleton → 𝓏,sum_range_succ' → 𝓐,sum_add_distrib → 𝓑,sum_Ico_succ_top → 𝓒,range_eq_Ico → 𝓓
open Int renaming ofNat → 𝒜,negSucc → 𝒝,ediv_mul_le → 𝒪,toNat_of_nonneg → 𝒭
open List renaming length_cons → 𝒥,all_eq_true → 𝒦,range → 𝒩,mem_cons_of_mem → 𝒼,mem_append_left → 𝒽,mem_cons_self → 𝓁,mem_flatMap → 𝓃,replicate → 𝓆,mem_range → 𝓇,sum_cons → 𝓢,not_mem_nil → 𝓣,mem_map → 𝓥,mem_cons → 𝓦,mem_append_right → 𝓧,length_nil → 𝓨,getLastD_cons → 𝓩
open MeasureTheory renaming volume → 𝒡
open Nat renaming succ_le_of_lt → 𝒲,not_lt_zero → 𝒵,cast_nonneg → 𝒶,lt_floor_add_one → 𝒿,cast_ofNat → 𝓋,cast_zero → 𝓌,floor_le → 𝓍,zero_le → 𝓎
open Option renaming bind_eq_some_iff → 𝒸,bind_eq_bind → 𝒻,pure_def → 𝓂
open Option.some renaming injEq → 𝒺
open Real renaming cos → 𝒞,sin → 𝒠,sqrt → 𝒣,cos_le_one → 𝒧,mul_self_sqrt → 𝒯,sqrt_le_sqrt → 𝒰,sqrt_pos → 𝒹,sin_zero → 𝓈,cos_zero → 𝓉,sqrt_le_left → 𝓔,sin_sq_add_cos_sq → 𝓖,sin_bound → 𝓗,sin_add → 𝓘,le_sqrt → 𝓙,cos_two_mul → 𝓚,cos_neg → 𝓛,cos_add → 𝓜,abs_sin_le_one → 𝓠,abs_cos_le_one → 𝓡
open Set renaming mem_Ici → 𝒳,uIcc_of_le → 𝒷,uIcc → 𝒾

namespace WDG234LC

noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (𝒣 (1 + a ^ 2) - 𝒣 (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * 𝒞 (ξ * t)

def LemmaC : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ

def LemmaC_end1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 157 / 50 → LemmaCcos m a ξ

def LemmaC_small : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

def LemmaC_window : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 10 → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

def LemmaC_large : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 10 ≤ a → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

theorem lemmaCcos_neg (m : ℕ) (a ξ : ℝ) : LemmaCcos m a (-ξ) ↔ LemmaCcos m a ξ := by
  unfold LemmaCcos
  have h : (fun t => Fprof m a t * 𝒞 (-ξ * t)) = (fun t => Fprof m a t * 𝒞 (ξ * t)) := by
    funext t; rw [neg_mul, 𝓛]
  rw [h]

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

def groupOK (N GM : ℕ) (z0c z0s : Iz) (cells : List Cell) : Bool :=
  (cells.all fun cl => cellPre N cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => centres N cells zc zs GM 0 c s)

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
    rw [𝓙 hr0 hx0, div_pow, div_le_iff₀ (pow_pos hDp 2)]
    nlinarith
  · set r := sqHi (I.hi.toNat * D.toNat)
    have hs : ((I.hi.toNat * D.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast isqrt_any_hi _
    push_cast at hs
    rw [hhi, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (𝒶 _) hDp.le
    rw [𝓔 hr0, div_pow, le_div_iff₀ (pow_pos hDp 2)]
    nlinarith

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
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, 𝓈, 𝓉,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * 𝒞 (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * 𝒞 (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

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
      have h := h1 (𝒳.2 le_rfl) (𝒳.2 hy'.le) hy'.le
      simp only [sub_self, mul_zero, add_zero] at h
      exact h
  have h := h2 (𝒳.2 le_rfl) (𝒳.2 hd) hd
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  linarith

lemma taylor2_abs {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, |f'' x| ≤ M) (d : ℝ) :
    |f d - f 0 - d * f' 0| ≤ M * d ^ 2 / 2 := by
  have hlo : ∀ x, -M ≤ f'' x := fun x => by linarith [neg_abs_le (f'' x), hM x]
  have hup : ∀ x, -M ≤ -f'' x := fun x => by linarith [le_abs_self (f'' x), hM x]
  have hnf : ∀ x, HasDerivAt (fun x => -f x) (-f' x) x := fun x => (hf x).neg
  have hnf' : ∀ x, HasDerivAt (fun x => -f' x) (-f'' x) x := fun x => (hf' x).neg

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
    exact mul_le_of_le_one_right (sq_nonneg t) (𝓡 _)
  have h := taylor2_abs hf hf' hM d
  simp only [add_zero] at h
  have e : 𝒞 ((x + d) * t) - 𝒞 (x * t) - d * -(t * 𝒠 (x * t))
      = 𝒞 ((x + d) * t) - 𝒞 (x * t) + d * t * 𝒠 (x * t) := by ring
  rw [e] at h
  exact h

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
  simp only [𝓋] at h1 h2 ⊢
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
    simp only [losOK, 𝒤] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒥]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

lemma mem_zero : (Iz.pt 0).mem 0 := by simpa [vz] using mem_pt 0

lemma rot_sound {C S c s : Iz} {α β : ℝ} (hC : C.mem (𝒞 α)) (hS : S.mem (𝒠 α))
    (hc : c.mem (𝒞 β)) (hs : s.mem (𝒠 β)) :
    (rot C S c s).1.mem (𝒞 (α + β)) ∧ (rot C S c s).2.mem (𝒠 (α + β)) := by
  rw [𝓜, 𝓘]
  exact ⟨mem_sub (mem_mul hC hc) (mem_mul hS hs), mem_add (mem_mul hS hc) (mem_mul hC hs)⟩

lemma zpow_sound {c s : Iz} {θ : ℝ} (hc : c.mem (𝒞 θ)) (hs : s.mem (𝒠 θ)) :
    ∀ k : ℕ, (zpow c s k).1.mem (𝒞 (k * θ)) ∧ (zpow c s k).2.mem (𝒠 (k * θ))
  | 0 => by
    simp only [zpow, 𝓌, zero_mul, 𝓉, 𝓈]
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

noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - 𝒞 (ξ * t))) + wsum ξ N (i + 1) ls

noncomputable def usum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * 𝒠 (ξ * t)) + usum ξ N (i + 1) ls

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

lemma quad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) : ∀ (ls : List ℤ) (i : ℕ), i + ls.length = 64 →
    losBound f 64 i ls → wsum ξ 64 i ls ≤ ∫ t in ((i : ℝ) / 64)..1, f t * (1 - 𝒞 (ξ * t))
  | [], i, hl, _ => by
    simp only [𝓨, add_zero] at hl
    subst hl
    simp [wsum]
  | l :: ls, i, hl, hb => by
    obtain ⟨hb1, hb2⟩ := hb
    simp only [𝒥] at hl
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

lemma diffs_length : ∀ ls : List ℤ, (diffs ls).length = ls.length
  | [] => rfl
  | [_] => rfl
  | l :: l' :: ls => by simp only [diffs, 𝒥, diffs_length (l' :: ls)]

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

lemma sin_enc (y lo hi : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hlo : lo ≤ y - y ^ 3 / 6 - y ^ 5 / 100)
    (hhi : y - y ^ 3 / 6 + y ^ 5 / 100 ≤ hi) : lo ≤ 𝒠 y ∧ 𝒠 y ≤ hi := by
  have h := 𝓗 (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  rw [abs_le, abs_of_pos hy0] at h
  constructor <;> linarith [h.1, h.2]

lemma cos_enc (y lo hi slo shi : ℝ) (hs : slo ≤ 𝒠 (y / 2) ∧ 𝒠 (y / 2) ≤ shi) (hslo : 0 ≤ slo)
    (hlo : lo ≤ 1 - 2 * shi ^ 2) (hhi : 1 - 2 * slo ^ 2 ≤ hi) : lo ≤ 𝒞 y ∧ 𝒞 y ≤ hi := by
  have hc : 𝒞 y = 1 - 2 * 𝒠 (y / 2) ^ 2 := by
    have h1 := 𝓚 (y / 2)
    have h2 := 𝓖 (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h1
    linarith
  rw [hc]
  have hs0 : 0 ≤ 𝒠 (y / 2) := le_trans hslo hs.1
  constructor
  · nlinarith [hs.2, hs0]
  · nlinarith [hs.1, hs0, hslo]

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

def WinPart (lo hi : ℝ) : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, lo ≤ a → a ≤ hi → ∀ ξ : ℝ, 157 / 50 ≤ ξ → WDG234LC.LemmaCcos m a ξ

end WDJ234

namespace WDG234HQ
open WDJ234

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

def G1iv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, g1, g2, bt) => some ((bt.mul g2).sub ((Iz.c 2).mul (B.mul g1)))
  | none => none

def gIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (g, _, _, _) => some g
  | none => none

def MIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, _, g2, bt) => some (bt.mul g2)
  | none => none

def los1OK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match G1iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && los1OK N A E B (i + 1) ls

def zsOK (N : ℕ) (A E B : Iz) : ℕ → List (ℤ × ℤ) → Bool
  | i, [] => i == N
  | i, (zl, zh) :: zs =>
    (match gIv (tpiece N i) A E B with
     | some J => decide (0 ≤ zl) && decide (zl ≤ J.lo) && decide (J.hi ≤ zh)
     | none => false) && zsOK N A E B (i + 1) zs

def MOK (N : ℕ) (A E B : Iz) (j : ℕ) (M : ℤ) : Bool :=
  match MIv ⟨(j : ℤ) * (D / N), D⟩ A E B with
  | some J => decide (J.absUp ≤ M)
  | none => false

def wuRow (N : ℕ) (ix ix2 : Iz) : ℕ → Iz × Iz → List (Iz × Iz) → List (Iz × Iz)
  | _, _, [] => []
  | i, (C0, S0), (C1, S1) :: rs =>
    ((Iz.pt (D / N)).sub ((S1.sub S0).mul ix),
     ((((Iz.pt (((i : ℤ) + 1) * (D / N))).mul C1).sub ((Iz.pt ((i : ℤ) * (D / N))).mul C0)).neg.mul ix).add
       ((S1.sub S0).mul ix2)) :: wuRow N ix ix2 (i + 1) (C1, S1) rs

def prefWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i, (P, Q, L) =>
    (P, Q, L) :: prefWU ls ws (i + 1) ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _, acc => [acc]

def sufWU : List ℤ → List (Iz × Iz) → ℕ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i =>
    match sufWU ls ws (i + 1) with
    | (P, Q, L) :: rest =>
      ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L) :: (P, Q, L) :: rest
    | [] => []
  | _, _, _ => [(Iz.pt 0, Iz.pt 0, 0)]

def cfgOK (N : ℕ) (z : ℤ) (P1 S2 : Iz × Iz × ℤ) : Bool :=
  decide (0 < 96 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.1).add (smul D S2.1)).lo
    - 24 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.2.1).add (smul D S2.2.1)).absUp
    - D * (2 * z * P1.2.2 + D * S2.2.2))

def splitsOK (N : ℕ) : ℕ → List (Iz × Iz × ℤ) → List (Iz × Iz × ℤ) → ℤ × ℤ → List (ℤ × ℤ) → Bool
  | 0, _, _, _, _ => true
  | K + 1, P :: ps, S :: ss, (zl0, zh0), (zl, zh) :: zs =>
    cfgOK N (min zl0 zl) P S && cfgOK N (max zh0 zh) P S && splitsOK N K ps ss (zl, zh) zs
  | _, _, _, _, _ => false

def sclQ (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  2 * min (lo1.getD j 0) (-M) :: 𝓆 (N - 1 - j) (-2 * M)

def cellCentreOK (N KS : ℕ) (lo1 lo2 : List ℤ) (zs : List (ℤ × ℤ)) (Ms : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  let pre := prefWU lo1 wu 0 (Iz.pt 0, Iz.pt 0, 0)
  (match zs with
   | z0 :: _ => splitsOK N (N - KS + 1) pre (sufWU lo2 wu 0) z0 zs
   | [] => false) &&
  (𝒩 KS).all (fun r =>
    cfgOK N D (pre.getD (N - KS + r) (Iz.pt 0, Iz.pt 0, 0))
      ((sufWU (sclQ N (N - KS + r) lo1 (Ms.getD r 0)) (wu.drop (N - KS + r)) (N - KS + r)).headD (Iz.pt 0, Iz.pt 0, 0)))

def tvL : List ℤ → ℤ
  | l :: l' :: ls => |l' - l| + tvL (l' :: ls)
  | _ => 0

def tailCfg (N G : ℕ) (lo1 lo2 : List ℤ) (k : ℕ) (z : ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * (2 * z * (lo1.take k).sum + D * (lo2.drop k).sum)
    - 2 * (N : ℤ) * (2 * z * tvL (lo1.take k) + (if k = 0 then 0 else |D * lo2.getD k 0 - 2 * z * lo1.getD (k - 1) 0|)
      + D * tvL (lo2.drop k) + D * |lo2.getD (N - 1) 0|))

def zhull (zs : List (ℤ × ℤ)) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then zs.getD 0 (0, 0)
  else (min (zs.getD (k - 1) (0, 0)).1 (zs.getD k (0, 0)).1, max (zs.getD (k - 1) (0, 0)).2 (zs.getD k (0, 0)).2)

structure BCell where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ

def sclC (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  lo1.take j ++ (min (lo1.getD j 0) (-M) :: 𝓆 (N - 1 - j) (-M))

def tailOK (N KS G : ℕ) (cl : BCell) : Bool :=
  (𝒩 (N - KS + 1)).all (fun k =>
    tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).1 && tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).2) &&
  (𝒩 KS).all (fun r =>
    decide (0 < (6 + (G : ℤ)) * (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).sum
      - 2 * (N : ℤ) * (tvL (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0))
        + |(sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).getLastD 0|)))

def bcellPre (N KS G : ℕ) (cl : BCell) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (𝒩 KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) && tailOK N KS G cl

def wuCells (N KS : ℕ) (cells : List BCell) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cellCentreOK N KS cl.lo1 cl.lo2 cl.zs cl.Ms wu

def bandCentres (N KS : ℕ) (cells : List BCell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells N KS cells (wuRow N ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩
      ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩
      0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres N KS cells zc zs k (g + 1) c' s')

def bandOK (N KS G : ℕ) (z0c z0s : Iz) (cells : List BCell) : Bool :=
  (cells.all fun cl => bcellPre N KS G cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres N KS cells zc zs G 0 c s)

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
    simp only [los1OK, 𝒤] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒥]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : G1iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := G1iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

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
    simp only [zsOK, 𝒤] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [𝒥]; omega, ?_, hb'⟩
    cases hJ : gIv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, 𝒤, decide_eq_true_eq] at h1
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
      try simp only [𝓋]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - 𝒞 (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [𝒧 (ξ * t)])

noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - 𝒞 (ξ * t))

noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * 𝒠 (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (𝒠 (ξ * (((i : ℝ) + 1) / 64)) - 𝒠 (ξ * ((i : ℝ) / 64))) / ξ := by
  unfold wP; rw [w_closed ξ _ _ hξ]; ring

end WDG234HQ

namespace WDG234S1

lemma ibp_gen (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) (hc2 : Continuous f2) (a b : ℝ) :
    ξ ^ 2 * ∫ t in a..b, f t * 𝒞 (ξ * t) =
      (ξ * f b * 𝒠 (ξ * b) + f1 b * (𝒞 (ξ * b) - 1)) - (ξ * f a * 𝒠 (ξ * a) + f1 a * (𝒞 (ξ * a) - 1))
        + ∫ t in a..b, f2 t * (1 - 𝒞 (ξ * t)) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => 𝒞 (ξ * t)) := by fun_prop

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

noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

theorem huber_I (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (b z T ξ : ℝ) (hξ : ξ ≠ 0) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hgT : g T = z)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t) (hge : ∀ t ∈ Set.Icc T 1, g t ≤ z) (hg1z : g 1 = 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * 𝒞 (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - 𝒞 (ξ * t))) +
        ∫ t in T..1, ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) * (1 - 𝒞 (ξ * t)) := by
  have hcg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hcg1 : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt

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

namespace WDG234HQ
open WDJ234

def sumWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ
  | l :: ls, (W, U) :: ws, i =>
    match sumWU ls ws (i + 1) with
    | (P, Q, L) => ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _ => (Iz.pt 0, Iz.pt 0, 0)

def mkVec (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | i, n + 1 => f i :: mkVec f (i + 1) n

def blkCoef (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) (i : ℕ) : ℤ :=
  if i < s then 2 * z * lo1.getD i 0
  else if i < s + len then min (2 * z * lo1.getD i 0) (D * lo2.getD i 0) else D * lo2.getD i 0

def blkC (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) : List ℤ := mkVec (blkCoef s len z lo1 lo2) 0 lo1.length

def zminB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).1
  | i, n + 1 => min (zs.getD i (0, 0)).1 (zminB zs (i + 1) n)
def zmaxB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).2
  | i, n + 1 => max (zs.getD i (0, 0)).2 (zmaxB zs (i + 1) n)

def zhullB (zs : List (ℤ × ℤ)) (s len : ℕ) : ℤ × ℤ := (zminB zs s (len - 1), zmaxB zs s (len - 1))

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

def sclCoef (j : ℕ) (lo1 : List ℤ) (M : ℤ) (i : ℕ) : ℤ :=
  if i < j then 2 * D * lo1.getD i 0 else if i = j then 2 * D * min (lo1.getD j 0) (-M) else 2 * D * (-M)

def sclC2 (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ := mkVec (sclCoef j lo1 M) 0 N

def blocksCover : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | s, stop, [] => s == stop
  | s, stop, (s', len, _) :: bs => (s == s') && (0 < len) && blocksCover (s + len) stop bs

def expVecs (N KS : ℕ) (cl : BCell2) : List (List ℤ × ℕ) :=
  cl.blocks.flatMap (fun (s, len, G) =>
    [(blkC s len (zhullB cl.zs s len).1 cl.lo1 cl.lo2, G), (blkC s len (zhullB cl.zs s len).2 cl.lo1 cl.lo2, G)]) ++
  (𝒩 KS).map (fun r => (sclC2 N (N - KS + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0))

def bcell2Pre (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (𝒩 KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
  blocksCover 0 (N - KS) cl.blocks && decide (cl.vecs = expVecs N KS cl) &&
  cl.vecs.all (fun (c, G) => vecTail N G c)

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

def band2OK (N KS GM : ℕ) (z0c z0s : Iz) (cells : List BCell2) : Bool :=
  (cells.all fun cl => bcell2Pre N KS cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres2 N KS cells zc zs GM 0 c s)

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
    simp only [wuRow, 𝒥, wuRow_length ix ix2 rs (i + 1) C1 S1]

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
  | l :: ls => by rw [𝓢, ← sumL_eq ls]; rfl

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
  · 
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
    have hab := sumZ_abs (fun j : ℕ => 𝒠 (ξ * ((j : ℝ) / 64))) (fun j => 𝓠 _) (diffs c) 1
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
  · 
    set g := ⌊2 * ξ - 6⌋₊ with hg
    have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := 𝓍 h2ξ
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

lemma wP_nonneg (ξ : ℝ) (i : ℕ) : 0 ≤ wP ξ i := w_nonneg ξ _ _ (by linarith)

lemma pquad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) (κ : ℕ → ℝ) (p : ℕ) : ∀ n : ℕ,
    (∀ i, p ≤ i → i < p + n → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), κ i ≤ f t) →
    ∑ i ∈ 𝒨 p (p + n), κ i * wP ξ i ≤
      ∫ t in ((p : ℝ) / 64)..(((p + n : ℕ) : ℝ) / 64), f t * (1 - 𝒞 (ξ * t))
  | 0, _ => by simp
  | n + 1, h => by
    have ih := pquad f hf ξ κ p n (fun i h1 h2 => h i h1 (by omega))
    have hc : Continuous (fun t => f t * (1 - 𝒞 (ξ * t))) := by fun_prop
    rw [show p + (n + 1) = (p + n) + 1 by ring, 𝓒 (Nat.le_add_right p n),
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

  have hsplit : ∑ i ∈ 𝒢 64, c i * wP ξ i =
      ∑ i ∈ 𝒨 0 j, c i * wP ξ i + c j * wP ξ j + ∑ i ∈ 𝒨 (j + 1) 64, c i * wP ξ i := by
    have s1 := 𝒴 (fun i => c i * wP ξ i) (𝓎 j) (show j ≤ 64 by omega)
    have s2 := 𝒴 (fun i => c i * wP ξ i) (Nat.le_succ j) (show j + 1 ≤ 64 by omega)
    rw [Nat.Ico_succ_singleton, 𝓏] at s2
    rw [𝓓, ← s1, ← s2]
    ring

  have P1 : ∑ i ∈ 𝒨 0 j, c i * wP ξ i ≤ z * ∑ i ∈ 𝒨 0 j, A i * wP ξ i := by
    rw [𝒬]
    apply 𝓀
    intro i hi
    rw [𝓄] at hi
    calc c i * wP ξ i ≤ (z * A i) * wP ξ i := mul_le_mul_of_nonneg_right (hc1 i hi.2) (wP_nonneg ξ i)
      _ = z * (A i * wP ξ i) := by ring
  have Q1 := pquad G1 h1c ξ A 0 j (fun i _ h2 t ht => hA i (by omega) t ht)
  simp only [zero_add, 𝓌, zero_div] at Q1

  have M := mid_piece G1 G2 h1c h2c ξ z (c j) ((j : ℝ) / 64) (((j : ℝ) + 1) / 64) T hT1 hT2
    (fun t ht => le_trans hcj1 (mul_le_mul_of_nonneg_left (hAj t ht) hz)) (fun t ht => le_trans hcj2 (hBj t ht))

  have P3 : ∑ i ∈ 𝒨 (j + 1) 64, c i * wP ξ i ≤ ∑ i ∈ 𝒨 (j + 1) 64, B i * wP ξ i := by
    apply 𝓀
    intro i hi
    rw [𝓄] at hi
    exact mul_le_mul_of_nonneg_right (hc2 i (by omega) hi.2) (wP_nonneg ξ i)
  have Q3 := pquad G2 h2c ξ B (j + 1) (63 - j) (fun i h1 h2 t ht => hB i (by omega) (by omega) t ht)
  rw [show j + 1 + (63 - j) = 64 by omega] at Q3
  have e64 : ((64 : ℕ) : ℝ) / 64 = 1 := by norm_num
  have ej : ((j + 1 : ℕ) : ℝ) / 64 = ((j : ℝ) + 1) / 64 := by push_cast; ring
  rw [e64, ej] at Q3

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
    simp only [blocksCover, 𝒤, beq_iff_eq, decide_eq_true_eq] at h
    have := blocksCover_le bs (s + len) stop h.2
    omega

lemma blocksCover_sound : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true →
    ∀ j, s ≤ j → j < stop → ∃ s' len G, (s', len, G) ∈ bs ∧ s' ≤ j ∧ j < s' + len ∧ s' + len ≤ stop
  | [], s, stop, h, j, h1, h2 => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h, j, h1, h2 => by
    simp only [blocksCover, 𝒤, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, _⟩, hrest⟩ := h
    have hle := blocksCover_le bs (s + len) stop hrest
    rcases lt_or_ge j (s + len) with hj | hj
    · exact ⟨s', len, G, 𝓁 .., by omega, by omega, by omega⟩
    · obtain ⟨s'', len', G', hm, ha, hb, hc⟩ := blocksCover_sound bs (s + len) stop hrest j hj h2
      exact ⟨s'', len', G', 𝒼 _ hm, ha, hb, hc⟩

lemma mkVec_length (f : ℕ → ℤ) : ∀ (n i : ℕ), (mkVec f i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [mkVec, 𝒥, mkVec_length f n (i + 1)]

lemma sumZ_mkVec (g : ℕ → ℝ) (f : ℕ → ℤ) : ∀ (n i : ℕ),
    sumZ g i (mkVec f i n) = ∑ k ∈ 𝒢 n, ((f (i + k) : ℤ) : ℝ) * g (i + k)
  | 0, i => by simp [mkVec, sumZ]
  | n + 1, i => by
    show ((f i : ℤ) : ℝ) * g i + sumZ g (i + 1) (mkVec f (i + 1) n) = _
    rw [sumZ_mkVec g f n (i + 1), 𝓐]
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
  · exact 𝒽 _ (𝓃.2 ⟨(s, len, G), hb, by simp⟩)
  · exact 𝒽 _ (𝓃.2 ⟨(s, len, G), hb, by simp⟩)

lemma mem_expVecs_scl (cl : BCell2) {r : ℕ} (hr : r < 2) :
    (sclC2 64 (64 - 2 + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0) ∈ expVecs 64 2 cl := by
  unfold expVecs
  exact 𝓧 _ (𝓥.2 ⟨r, 𝓇.2 hr, rfl⟩)

noncomputable def G1g (g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ := (1 - b * t) * g2 t - 2 * (b * g1 t)

noncomputable def G2g (g g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))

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

  have vpos : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → v.length = 64 → 0 ≤ sumZ (wP ξ) 0 v := by
    intro v G hv hlen
    have ht : vecTail 64 G v = true := 𝒦.1 h7 (v, G) hv
    refine vec_pos v G ht (fun g' hg' => ?_) ξ hξ
    obtain ⟨wu, w1, w2, w3⟩ := hcen v G hv g' hg'
    exact ⟨wu, w1, by rw [hlen, w2], w3⟩

  have hzI : z ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hgone]; exact hz.le, hzg⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hgT⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hgc.continuousOn hzI
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t := fun t ht => by
    rw [← hgT]; exact (hanti t T ht.1 ht.2 hT1).2
  have hge : ∀ t ∈ Set.Icc T 1, g t ≤ z := fun t ht => by
    rw [← hgT]; exact (hanti T t hT0 ht.1 ht.2).2

  have hI := WDG234S1.huber_I g g1 g2 hg hg1 hc2 b z T ξ hξ0.ne' hT0 hT1 hgT hle hge hgone
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * 𝒞 (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - 𝒞 (ξ * t))) +
        ∫ t in T..1, G2g g g1 g2 b t * (1 - 𝒞 (ξ * t)) := hI

  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = min ⌊T * 64⌋₊ 63 := ⟨_, rfl⟩
  have hj : j < 64 := by rw [hjdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hjT : (j : ℝ) / 64 ≤ T := by
    have h1' : (j : ℝ) ≤ ⌊T * 64⌋₊ := by rw [hjdef]; exact_mod_cast min_le_left _ _
    have h2' : (⌊T * 64⌋₊ : ℝ) ≤ T * 64 := 𝓍 (mul_nonneg hT0 (by norm_num))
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

  suffices hS : ∃ c : ℕ → ℝ, 0 ≤ ∑ i ∈ 𝒢 64, c i * wP ξ i ∧ ∑ i ∈ 𝒢 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - 𝒞 (ξ * t))) + ∫ t in T..1, G2g g g1 g2 b t * (1 - 𝒞 (ξ * t)) by
    obtain ⟨c, hc0, hc1'⟩ := hS
    have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * 𝒞 (ξ * t) := by
      rw [hI']; linarith
    have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2
  rcases lt_or_ge j 62 with hj62 | hj62
  · 
    obtain ⟨s, len, G, hbm, hsj, hjs, hse⟩ := blocksCover_sound cl.blocks 0 (64 - 2) h5 j (𝓎 j) (by omega)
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
        rw [𝒬, 𝒬, ← 𝓑]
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
  · 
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

def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) * 𝒞 (ξ * t)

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
  simp only [𝒤, decide_eq_true_eq] at hpre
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
    exact MOK_sound ha0 ha hE hB (64 - 2 + r) (cl.Ms.getD r 0) (𝒦.1 h4 r (𝓇.2 hr))
  have hcore := hub_core (ggf a e) (g1f a e) (g2f a e) (hd_g ha0 e) (hd_g1 ha0 e) (cont_g2 ha0 e) hanti hg1
    (fun t ht => g1f_nonpos ha0 he0 ht.1 ht.2) b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz
    (by rw [← hg_eq 0]; exact hzg) ξ hξ
  have hgoal : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) * 𝒞 (ξ * t)) = (fun t => (1 - b * t) * WDG234S1.hub z (ggf a e t) * 𝒞 (ξ * t)) := by
    funext t; rw [hg_eq t, hb]; rfl
  unfold HubCos
  rw [hgoal]
  exact hcore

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
    simp only [bandCentres2, 𝒤] at h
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
  have h1 := 𝒦.1 h cl hcl
  unfold cell2CentreOK at h1
  have h2 := 𝒦.1 h1 (v, G) hv
  simp only [𝓅, decide_eq_true_eq] at h2
  rcases h2 with h3 | h3
  · omega
  · exact h3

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
    simp only [coverOK2, 𝒤, 𝓅, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, 𝓁 .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK2_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', 𝒼 _ hm, hmem⟩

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

set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(𝒜 9038904596117680291), (𝒜 9438584051048053911)⟩, [(𝒝 43536671547188051967), (𝒝 41722476729443811327), (𝒝 39783281298809815039), (𝒝 37731235810259238911), (𝒝 35580057389396656127), (𝒝 33344676079800942591), (𝒝 31040850829932232703), (𝒝 28684774533190647807), (𝒝 26292687002625114111), (𝒝 23880512835950739455), (𝒝 21463538116801331199), (𝒝 19056136200579448831), (𝒝 16671548863206653951), (𝒝 14321725233189355519), (𝒝 12017217488908451839), (𝒝 9767129495742971903), (𝒝 7579112489879601151), (𝒝 5459400602222067711), (𝒝 3412878400711294975), (𝒝 1443172604939599871), (𝒜 447239439115091968), (𝒜 2256911181031669760), (𝒜 3985303895982211072), (𝒜 5632664004544430080), (𝒜 7199904340176273408), (𝒜 8688492063286624256), (𝒜 10100345067832082432), (𝒜 11437737999262023680), (𝒜 12703218408401928192), (𝒜 13899533099441586176), (𝒜 15029564380188508160), (𝒜 16096275675903688704), (𝒜 17102665804861669376), (𝒜 18051731121133060096), (𝒜 18946434689637810176), (𝒜 19789681659842920448), (𝒜 20584300032848560128), (𝒜 21333026066082562048), (𝒜 22038493619617267712), (𝒜 22703226815214780416), (𝒜 23329635447741612032), (𝒜 23920012655702573056), (𝒜 24476534422286368768), (𝒜 25001260537488605184), (𝒜 25496136706437414912), (𝒜 25962997538019606528), (𝒜 26403570190603255808), (𝒜 26819478490139590656), (𝒜 27212247368206385152), (𝒜 27583307496059568128), (𝒜 27934000014952497152), (𝒜 28265581282829795328), (𝒜 28579227575286497280), (𝒜 28876039692490899456), (𝒜 29157047435849105408), (𝒜 29423213927618052096), (𝒜 29675439755263737856), (𝒜 29914566927998517248), (𝒜 30141382638652358656), (𝒜 30356622828042715136), (𝒜 30560975551926894592), (𝒜 30755084153691045888), (𝒜 30939550247070728192), (𝒜 31114936515261628416)], [(𝒝 55285523466629939199), (𝒝 52978074240914817023), (𝒝 50408484545293713407), (𝒝 47603093178511523839), (𝒝 44591476684554764287), (𝒝 41405689054470602751), (𝒝 38079440973887176703), (𝒝 34647260043174477823), (𝒝 31143671975517356031), (𝒝 27602438411415191551), (𝒝 24055880366306623487), (𝒝 20534308309649326079), (𝒝 17065571355790934015), (𝒝 13674729844166885375), (𝒝 10383848345314525183), (𝒝 7211900281762611199), (𝒝 4174771110719520767), (𝒝 1285344392063746047), (𝒜 1446346079283970048), (𝒜 4012914801662492672), (𝒜 6409389437041508352), (𝒜 8632956008949350400), (𝒜 10682696340804206592), (𝒜 12559327427702030336), (𝒜 14264950247418494976), (𝒜 15802813487144501248), (𝒜 17177095870600970240), (𝒜 18392709254608846848), (𝒜 19455123434336419840), (𝒜 20351400903773782016), (𝒜 21073683906067169280), (𝒜 21661830047799967744), (𝒜 22122263739224817664), (𝒜 22461382634642604032), (𝒜 22685495813025562624), (𝒜 22800774741872345088), (𝒜 22813215316206682112), (𝒜 22728609379873980416), (𝒜 22552524272890281984), (𝒜 22290289095012777984), (𝒜 21946986524582084608), (𝒜 21527449175450451968), (𝒜 21036259611091402752), (𝒜 20477753260446318592), (𝒜 19856023593460695040), (𝒜 19174929016217927680), (𝒜 18438101034413850624), (𝒜 17648953312499728384), (𝒜 16810691322930266112), (𝒜 15926322337633271808), (𝒜 14998665563008401408), (𝒜 14030362261218918400), (𝒜 13023885734933692416), (𝒜 11981551081684467712), (𝒜 10905524647843856384), (𝒜 9797833131623972864), (𝒜 8660372300467535872), (𝒜 7494915300920393728), (𝒜 6303120549459525632), (𝒜 5086539200551976960), (𝒜 3846622194964627456), (𝒜 2584726895589326848), (𝒜 1302123322410008576), (𝒜 0)], [((𝒜 11278242759321845760), (𝒜 11712400903968391168)), ((𝒜 11265055384227807232), (𝒜 11707510798204010496)), ((𝒜 11243117199579152384), (𝒜 11692858311283048448)), ((𝒜 11212488773742886912), (𝒜 11668496602217054208)), ((𝒜 11173253737198125056), (𝒜 11634513176904597504)), ((𝒜 11125517661801283584), (𝒜 11591028298355834880)), ((𝒜 11069406680306417664), (𝒜 11538192855247880192)), ((𝒜 11005065887261655040), (𝒜 11476185774693548032)), ((𝒜 10932657566311776256), (𝒜 11405211078527811584)), ((𝒜 10852359291285798912), (𝒜 11325494689580187648)), ((𝒜 10764361948700082176), (𝒜 11237281095156236288)), ((𝒜 10668867727076098048), (𝒜 11140829969817534464)), ((𝒜 10566088115787661312), (𝒜 11036412849533485056)), ((𝒜 10456241950464933888), (𝒜 10924309936426975232)), ((𝒜 10339553537586888704), (𝒜 10804807097884082176)), ((𝒜 10216250884032036864), (𝒜 10678193107910000640)), ((𝒜 10086564052022067200), (𝒜 10544757163228659712)), ((𝒜 9950723653349933056), (𝒜 10404786691792437248)), ((𝒜 9808959491985637376), (𝒜 10258565459557220352)), ((𝒜 9661499358884921344), (𝒜 10106371970556755968)), ((𝒜 9508567978715643904), (𝒜 9948478147341058048)), ((𝒜 9350386104861196288), (𝒜 9785148273021943808)), ((𝒜 9187169756359163904), (𝒜 9616638172159016960)), ((𝒜 9019129588034306048), (𝒜 9443194605672595456)), ((𝒜 8846470384346726400), (𝒜 9265054853946671104)), ((𝒜 8669390665848717312), (𝒜 9082446462704418816)), ((𝒜 8488082397277978624), (𝒜 8895587127413178368)), ((𝒜 8302730785912258560), (𝒜 8704684693452226560)), ((𝒜 8113514159481552896), (𝒜 8509937251457695744)), ((𝒜 7920603912799780864), (𝒜 8311533309255483392)), ((𝒜 7724164513653587968), (𝒜 8109652024125030400)), ((𝒜 7524353558603366400), (𝒜 7904463481351438336)), ((𝒜 7321321870307885056), (𝒜 7696129006801780736)), ((𝒜 7115213629359652864), (𝒜 7484801503442501632)), ((𝒜 6906166533215485952), (𝒜 7270625803157635072)), ((𝒜 6694311977071673344), (𝒜 7053739027005964288)), ((𝒜 6479775250912378880), (𝒜 6834270948095426560)), ((𝒜 6262675748805410816), (𝒜 6612344352477806592)), ((𝒜 6043127186116837376), (𝒜 6388075394657943552)), ((𝒜 5821237821809098752), (𝒜 6161573944697552896)), ((𝒜 5597110682836271104), (𝒜 5932943925084946432)), ((𝒜 5370843788472221696), (𝒜 5702283635692929024)), ((𝒜 5142530372659052544), (𝒜 5469686065868570624)), ((𝒜 4912259102832328704), (𝒜 5235239192899878912)), ((𝒜 4680114294182903808), (𝒜 4999026266691600384)), ((𝒜 4446176118080274432), (𝒜 4761126080297828352)), ((𝒜 4210520804389027840), (𝒜 4521613226663739392)), ((𝒜 3973220836688527360), (𝒜 4280558341559681024)), ((𝒜 3734345140278394880), (𝒜 4038028333244481536)), ((𝒜 3493959262902681600), (𝒜 3794086599109640192)), ((𝒜 3252125547555192832), (𝒜 3548793230025818112)), ((𝒜 3008903297936392192), (𝒜 3302205202576179200)), ((𝒜 2764348936226340864), (𝒜 3054376560132882432)), ((𝒜 2518516153307889664), (𝒜 2805358582927720448)), ((𝒜 2271456051842777088), (𝒜 2555199947989319680)), ((𝒜 2023217282099970048), (𝒜 2303946879332777984)), ((𝒜 1773846170922123264), (𝒜 2051643288972165120)), ((𝒜 1523386844031483904), (𝒜 1798330909359865856)), ((𝒜 1271881341960454144), (𝒜 1544049417638641664)), ((𝒜 1019369729741029376), (𝒜 1288836552243281920)), ((𝒜 765890200789319680), (𝒜 1032728222422269952)), ((𝒜 511479175203258368), (𝒜 775758610914344960)), ((𝒜 256171392607715328), (𝒜 517960270367162368)), ((𝒜 0), (𝒜 259364213917483008))], [(𝒜 236981088960905216), (𝒜 172797790152294400)], [(0, 8, 90), (8, 8, 101), (16, 8, 100), (24, 8, 87), (32, 8, 70), (40, 8, 52), (48, 8, 40), (56, 6, 32)], [29, 27], [([(𝒝 1019837902369986176739103557033341747199), (𝒝 977272977040140053225560580489723510783), (𝒝 929872413550576329522408810327287267327), (𝒝 878122076980951035049129628535294525439), (𝒝 822567558268768243114928220265049489407), (𝒝 763800149183416039048386617103175647231), (𝒝 702441702115225953514613935424000753663), (𝒝 639129138871702542258348617661975363583), (𝒝 574499346447929031270329050744552947711), (𝒝 509175117185706075084375793308671148031), (𝒝 443752668585032664516122123271413956607), (𝒝 378791130118748506219238231553374945279), (𝒝 314804227271903890020246855357202169855), (𝒝 252254241712464633091890418140227567615), (𝒝 191548192926229451132478081804579897343), (𝒝 133036078782788693645958933705339699199), (𝒝 77010934245759162080545558947679961087), (𝒝 23710419046977713839626542087372013567), (𝒜 26680375966564619764704730574453997568), (𝒜 74025212335868927426011874218005757952), (𝒜 118232366613842043479862130206239096832), (𝒜 159249930096681692335407101238470246400), (𝒜 197060965415968710456298440742951452672), (𝒜 231678698796740255182873297319389822976), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 90), ([(𝒝 1019837902370120550382455863729872437247), (𝒝 977340748323475720915415483252587102207), (𝒝 931915479694017737487171949832899133439), (𝒝 883846720823849684026763816577565458431), (𝒝 833455792661633262383185084454176555007), (𝒝 781092428519187499780584113160335654911), (𝒝 727125778640892535084095151802148716543), (𝒝 671935158345343258343174633642931519487), (𝒝 574499346447929031270329050744552947711), (𝒝 509175117185706075084375793308671148031), (𝒝 443752668585032664516122123271413956607), (𝒝 378791130118748506219238231553374945279), (𝒝 314804227271903890020246855357202169855), (𝒝 252254241712464633091890418140227567615), (𝒝 191548192926229451132478081804579897343), (𝒝 133036078782788693645958933705339699199), (𝒝 77010934245759162080545558947679961087), (𝒝 23710419046977713839626542087372013567), (𝒜 26680375966564619764704730574453997568), (𝒜 74025212335868927426011874218005757952), (𝒜 118232366613842043479862130206239096832), (𝒜 159249930096681692335407101238470246400), (𝒜 197060965415968710456298440742951452672), (𝒜 231678698796740255182873297319389822976), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 90), ([(𝒝 889563118363544724115375745830647496703), (𝒝 852494579542372847241467140262313590783), (𝒝 812871965477321945245440417532603269119), (𝒝 770943542404364392548184806499534503935), (𝒝 726989585516668387708040625732855005183), (𝒝 681315152956056586304491774545783422975), (𝒝 634242239464803515077633072808708800511), (𝒝 586101706365937226459206309083793588223), (𝒝 574499346447929031270329050744552947711), (𝒝 509175117185706075084375793308671148031), (𝒝 443752668585032664516122123271413956607), (𝒝 389364536610809388571952416022851485695), (𝒝 340641451623836555310803999489110573055), (𝒝 292628676148869365268262670698083778559), (𝒝 245541817589332450535644016280097259519), (𝒝 199566890690679038300705338611688538111), (𝒝 77010934245759162080545558947679961087), (𝒝 23710419046977713839626542087372013567), (𝒜 26680375966564619764704730574453997568), (𝒜 74025212335868927426011874218005757952), (𝒜 118232366613842043479862130206239096832), (𝒜 159249930096681692335407101238470246400), (𝒜 197060965415968710456298440742951452672), (𝒜 231678698796740255182873297319389822976), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 101), ([(𝒝 993089857304431459252164715918208794623), (𝒝 951707307636542744535236738160057647103), (𝒝 907473441218748014856762797822018846719), (𝒝 860665417339427922060563038953554313215), (𝒝 811596129424404137313461079718445973503), (𝒝 760606138070534057569534160180353171455), (𝒝 708054911544944630140377882536309686271), (𝒝 654311816582036822697688466835053215743), (𝒝 599747290173208302651336612747270946815), (𝒝 544724579115021963225076771012485316607), (𝒝 489592365428293009158120642467961241599), (𝒝 434678511417567218541616283003729739775), (𝒝 380285067581724545739770767195489959935), (𝒝 326684598586405086658653787337900687359), (𝒝 274117804075153687302981511833316229119), (𝒝 222792347060527002180849543539035471871), (𝒝 77010934245759162080545558947679961087), (𝒝 23710419046977713839626542087372013567), (𝒜 26680375966564619764704730574453997568), (𝒜 74025212335868927426011874218005757952), (𝒜 118232366613842043479862130206239096832), (𝒜 159249930096681692335407101238470246400), (𝒜 197060965415968710456298440742951452672), (𝒜 231678698796740255182873297319389822976), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 101), ([(𝒝 785325765031550137697056993519681404927), (𝒝 752600848713198965642427110537442623487), (𝒝 717621138942374958339811750755266723839), (𝒝 680605810578817330416772401197117079551), (𝒝 641802296689332059817899423280333324287), (𝒝 601479909269504909079869430126012792831), (𝒝 559922912316002089868160281927781187583), (𝒝 517423397436785441884049918121704685567), (𝒝 474274302588602397083553158293463498751), (𝒝 430762879792312700715406732642826059775), (𝒝 387164863386290030625184723349222195199), (𝒝 343739523680515500857229714830888271871), (𝒝 300725719261013664344991689360793403391), (𝒝 258338991604711275540751461967116369919), (𝒝 216769683640115086106835949472857456639), (𝒝 176182013250436059111444539483602550783), (𝒝 136713995417026941409034588974682734591), (𝒝 98478083008866719813899443635174244351), (𝒝 61562385128436886268140629615177629695), (𝒝 26032321483702579414187111372619251711), (𝒜 8067420916517587047191449213157244928), (𝒜 40710748820816365601538136064613416960), (𝒜 71887944571123108455773102152364326912), (𝒜 101603453165684940473665960952914247680), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 100), ([(𝒝 918167258320689172550005722313687826431), (𝒝 879906770720887384039659732564885635071), (𝒝 839010080904731148323891939539639336959), (𝒝 795733438175401663836036581741914226687), (𝒝 750366130049854391259157512215983030271), (𝒝 703223023896040666080568718092830507007), (𝒝 654636468283280395242188248123227242495), (𝒝 604947963468922234003125113345741422591), (𝒝 554499999222920500147861572185634111487), (𝒝 503628417576931029962567045316391993343), (𝒝 452655594610744428526848400706817228799), (𝒝 401884657409042236874562509238087712767), (𝒝 351594868594829965942538038130295963647), (𝒝 302038229484932207044075601269337620479), (𝒝 253437280396488248162271399424200540159), (𝒝 205984017428835260018350083067185463295), (𝒝 159839801437147453868573048580182376447), (𝒝 115136107214432014384359491238140837887), (𝒝 71975947926257599570759156784718413823), (𝒝 30435809327424420729675323640253513727), (𝒜 9432062558574468104629730496512786432), (𝒜 47597160685909108184549544700401418240), (𝒜 84048123609603011126275358153693462528), (𝒜 118790148219960213933809118226593873920), (𝒜 263141886438328724249323670186508681216), (𝒜 291510456041920201938235079190032416768), (𝒜 316861491454549258855941232844959907840), (𝒜 339285600441918570100934594632894906368), (𝒜 358883682915633171643872484905126461440), (𝒜 375417084013376226135578538695884537856), (𝒜 388740853705472910126350829607169556480), (𝒜 399590235059957548187157005669503074304), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 100), ([(𝒝 655170618971660696999837974365890150399), (𝒝 627869332505873371420491582934509158399), (𝒝 598686948427236776357992229410701311999), (𝒝 567806316878853754256532897890146713599), (𝒝 535433862866437464297705924007978598399), (𝒝 501794264243053542978609099568683417599), (𝒝 467124672808553708926839168645149491199), (𝒝 431668770673096538142705245091161702399), (𝒝 395670946026893513223767832294693273599), (𝒝 359370843476918631596931945381809356799), (𝒝 322998498818746187437307216642703359999), (𝒝 286770212468120819555982888423496089599), (𝒝 250885256032597788746046104934128025599), (𝒝 215523448447375909380755124236845055999), (𝒝 180843586354357840785750758472548351999), (𝒝 146982671157267068523073373430035251199), (𝒝 114055844068561595475771580393036185599), (𝒝 82156920698341953564849360583891353599), (𝒝 51359407478945196475456112194014412799), (𝒝 21717881851312337062401146336418201599), (𝒜 6730375330506831742469828740802150400), (𝒜 33963595352894741687511665898160128000), (𝒜 59973671103699220497869910669105561600), (𝒜 84764310894021941688723562114842624000), (𝒜 108349251687218331053484238231201382400), (𝒜 130750572350575633144193050986990796800), (𝒜 151997134708528579272208184874998169600), (𝒜 172123169234240312103292366649032704000), (𝒜 191167013273949681290053816604531097600), (𝒜 209170002679417156008880252138605772800), (𝒜 226175512456659600476101209539739648000), (𝒜 242228138324493453746488768464106291200), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 87), ([(𝒝 806739300085913176615593003912311865343), (𝒝 773122071081620830484759313919690932223), (𝒝 737188567006927405576542461219905208319), (𝒝 699163938978497638658988976326045597695), (𝒝 659302366838661223619804159069204250623), (𝒝 617880505932878359505943098799618523135), (𝒝 575190371304996373599183550982161170431), (𝒝 531532019046207736446101774853749080063), (𝒝 487206374673944728549931906421066039295), (𝒝 442508522730922365832494074756855758847), (𝒝 397721716023879131592397421511547289599), (𝒝 353112294405294994615927387923001901055), (𝒝 308925629435723831815182034265771606015), (𝒝 265383139777303116932412726382333788159), (𝒝 222680358453088155880283702756607262719), (𝒝 180985981087318247884887625249201324031), (𝒝 140441785925933677654353003011287023615), (𝒝 101163292098513895668088072060163588095), (𝒝 63241011184879871065444869056399147007), (𝒝 26742146696957002738265011360288997375), (𝒜 8287395872499339034478291200816185344), (𝒜 41820811785487972111917079901325230080), (𝒜 73848118411845127866577826671782526976), (𝒜 104373881951910132436932629761768816640), (𝒜 133415017309803772409308626651514404864), (𝒜 160998711128861731133374201641721397248), (𝒜 187160502194507908683686389717040889856), (𝒜 211942539936465797948018100364839485440), (𝒜 235392030751017981129764184026498727936), (𝒜 257559873221147371868598840593490116608), (𝒜 278499476826739057774140462455880417280), (𝒜 298265754162990410503985143390176018432), (𝒜 408083737528585110843642877432796545024), (𝒜 414339377002916090746586899609353715712), (𝒜 418473535448092143745655849361168400384), (𝒜 420600056345620113238822168746900062208), (𝒜 420829544436495587886301524458567892992), (𝒜 419268840381849675240688415048525152256), (𝒜 416020643478129623810359205404442886144), (𝒜 411183258264699606784090382991196422144), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 87), ([(𝒝 506874638092342281860997687369239887871), (𝒝 485752919113976605298167731375216525311), (𝒝 463175883544604601692389176548429660159), (𝒝 439284993924557914349415499504338075647), (𝒝 414239951554588238106188459188275904511), (𝒝 388214579103420793940022734183221690367), (𝒝 361392349744671731102028463418759970815), (𝒝 333961788845351668199252564175048671231), (𝒝 306111968033339641587531661007753576447), (𝒝 278028289049668212293743778806653517823), (𝒝 249888719750730293256791405011717324799), (𝒝 221860601576717251348007057597638115327), (𝒝 194098101581274117406738082045318135807), (𝒝 166740337201999221640599076901832622079), (𝒝 139910161918679287060706885731992207359), (𝒝 113713567262252437656266418128594927615), (𝒝 88239632563665728838493535428681924607), (𝒝 63560938540124942839686517929277390847), (𝒝 39734353654911878541843503946770939903), (𝒝 16802101902546318698140756407629119487), (𝒜 5206974276762922016096245247348047872), (𝒜 26276033454970795651283126070584279040), (𝒜 46398803541389602888222597809111564288), (𝒜 65578153481593467346196552772558520320), (𝒜 83824710916883212371284340484847173632), (𝒜 101155557226584541535220597759645057024), (𝒜 117593021444374210639000707826584649728), (𝒜 133163586074494443751838963120964894720), (𝒜 147896910915381773442435952093081632768), (𝒜 161824975567913620624205683535804104704), (𝒜 174981337230536337187346589673995632640), (𝒜 187400497509672735196713809973205794816), (𝒜 199117370074043802006710643841516437504), (𝒜 210166839902936269851698821131229200384), (𝒜 220583404407511108100770652082829000704), (𝒜 230400886719678944328896118517024161792), (𝒜 239652211773368624099755060185123520512), (𝒜 248369236379038360537695375779998728192), (𝒜 256582625188429088066737659150858190848), (𝒜 264321765227677620956785053965079281664), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 70), ([(𝒝 670127681507831458087309757690618576895), (𝒝 642203126786169617416977023770417954815), (𝒝 612354530379050078734187639333590138879), (𝒝 580768916763628437976532580795326398463), (𝒝 547657423476415293333402276628493500415), (𝒝 513249857600331047834752836073815015423), (𝒝 477788784936097170704170977183072780287), (𝒝 441523450676915107920589545751630053375), (𝒝 404703822215326617595611061193606692863), (𝒝 367575015068125481344272583753551839231), (𝒝 330372316578620784752371624990631526399), (𝒝 293316965141689946143329710205990600703), (𝒝 256612781588875964739987052075463737343), (𝒝 220443689989187192612349092432382525439), (𝒝 184972112194867985934614322785791508479), (𝒝 150338177250753471733443112608032882687), (𝒝 116659654958352132527961348150074015743), (𝒝 84032502669024731209175413915138392063), (𝒝 52531904912802936905232957730740764671), (𝒝 22213685093394682892593193705835331583), (𝒜 6884024840718836467888698869621456896), (𝒜 34738959212226197104726519958963486720), (𝒜 61342825829577682764275678136431017984), (𝒜 86699417661885331291262481948485877760), (𝒜 110822785277257307058582798621606936576), (𝒜 133735511587254484379313755421862264832), (𝒜 155467117310499578489277199137483259904), (𝒜 176052614376638850058260669765999656960), (𝒜 195531215345280858939675167443201818624), (𝒜 213945199735227703300577714418401411072), (𝒜 231338932771927209177101229702533611520), (𝒜 247758028261600635311067810436416012288), (𝒜 263248644788865634957599083812955881472), (𝒜 277856903008677147309485829307406221312), (𝒜 291628411180794089759738600144683139072), (𝒜 304607886115380621980075746178373779456), (𝒜 316838857135033303273636030967936188416), (𝒜 328363441420072975817556851047222214656), (𝒜 339222180024304848582916982432872792064), (𝒜 349453924881148967169952378272037732352), (𝒜 404850443608117957799455970242255126528), (𝒜 397111345499324198296673921385824780288), (𝒜 388050497313915930778357325242388447232), (𝒜 377747873600024575739644659454204444672), (𝒜 366278985550108111415654661118115184640), (𝒜 353715008193719380177525361433515130880), (𝒜 340122930987031652412318970875041808384), (𝒜 325565724924530924725254603306428268544), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 70), ([(𝒝 345961621102704229626161820186139688959), (𝒝 331545227799356705229695623780011868159), (𝒝 316135524416544353526082133063158988799), (𝒝 299829064630660677577271250231377264639), (𝒝 282734850780248805158932909289279324159), (𝒝 264971523585789251260509478480762634239), (𝒝 246664310612054229043240939413181562879), (𝒝 227941887741971015025232633199864053759), (𝒝 208933303702719448911799641042468208639), (𝒝 189765102381214628669139561887375032319), (𝒝 170558753749466968064394950831243263999), (𝒝 151428474837833625045367323853104087039), (𝒝 132479490646327217563645644904008253439), (𝒝 113806754227671611501857732112574054399), (𝒝 95494117851897685558749007734164684799), (𝒝 77613924854242170312034862855230586879), (𝒝 60226975336791793484591663142079037439), (𝒝 43382808457157228032303235294969200639), (𝒝 27120239149580669148856179976013086719), (𝒝 11468086929768157113273437302648995839), (𝒜 3553962116961946799231280513768488960), (𝒜 17934413062060686727066674032489267200), (𝒜 31668984960104976973837285176733859840), (𝒜 44759635977842743116834302651373977600), (𝒜 57213619893105065090184881104496885760), (𝒜 69042595410506621273515780676591288320), (𝒜 80261802962509254385470795584414679040), (𝒜 90889317886504041315809919185295769600), (𝒜 100945384146535623978541179897894666240), (𝒜 110451829061886357979127791879947550720), (𝒜 119431556723433345027418503171486515200), (𝒜 127908115817166490569905637883253882880), (𝒜 135905336277593496396099997433300254720), (𝒜 143447028457569250148261892665240453120), (𝒜 150556738179654558685929535865324830720), (𝒜 157257551044641386559152237117502914560), (𝒜 163571939598324474584467118785466204160), (𝒜 169521647350757441086934888233891266560), (𝒜 175127604117380984498000737560313200640), (𝒜 180409867684554160373153976737616363520), (𝒜 185387587346628508748733297693074391040), (𝒜 190078985394981481299817752774909624320), (𝒜 194501353153104373551046417399634984960), (𝒜 198671058622056674288391248362843668480), (𝒜 202603563234152679910035909453167984640), (𝒜 206313445601904873972220713437925212160), (𝒜 209814430488545855727388744033773813760), (𝒜 213119421532284773728645413603712696320), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 52), ([(𝒝 516601261948615977330438878095424356351), (𝒝 495074229702903409159346127033589563391), (𝒝 472063954203438499343055703268455874559), (𝒝 447714612572850276070212321881219923967), (𝒝 422188970685189298631032205941609070591), (𝒝 395664186763160657639309981886854463487), (𝒝 368327254721828915414260210339997024255), (𝒝 340370317618249668057214355014116442111), (𝒝 311986075252769199543575895354814496767), (𝒝 283363487115934051228954442889097641983), (𝒝 254683936161811298712142464676580556799), (𝒝 226117975013638346411216012221609934847), (𝒝 197822729099437524351877405863762198527), (𝒝 169939985437973149331386039463607009279), (𝒝 142594954994487947947067689116903669759), (𝒝 115895663214572522641655615704642093055), (𝒝 89932898808733244399846619654890979327), (𝒝 64780635275117029469732931047593607167), (𝒝 40496832349107410099465023140621451263), (𝒝 17124524278650832832125884369268113407), (𝒜 5306893026712567323928805400066916352), (𝒜 26780254961916273774735508850228592640), (𝒜 47289169078570056868179051132074590208), (𝒜 66836559375613047091128290241538949120), (𝒜 85433257432483121859143870154132160512), (𝒜 103096672410050298627258723447743709184), (𝒜 119849561822912109321029517955456565248), (𝒜 135718916358869745817300543089431019520), (𝒜 150734964970310963807446192443661221888), (𝒜 164930300927698190677053289476143448064), (𝒜 178339125372225015422592466511189770240), (𝒜 190996601975690759937288659862087008256), (𝒜 202938314379424174455018295734109732864), (𝒜 214199816984786516326773460104793554944), (𝒜 224816269187810676720016280293488984064), (𝒜 234822143166260068347278744345034883072), (𝒜 244250995664029456198845580758422126592), (𝒜 253135294804886698998387736526792425472), (𝒜 261506293677063241393300603395446407168), (𝒜 269393943226308374304310783420005351424), (𝒜 276826837808250042732215356000093339648), (𝒜 283832187547211234295921325668653072384), (𝒜 290435812415672980918627485418155671552), (𝒜 296662153650718045522596732902075006976), (𝒜 302534298771186350075701798856155987968), (𝒜 308074017040377690172134984641195016192), (𝒜 313301802725787135422095745816945754112), (𝒜 318236923964040151580680140416335478784), (𝒜 310102520536224468588111102351079636992), (𝒜 293788792197724609323426579610733641728), (𝒜 276676545087976764110305015824623075328), (𝒜 258814501894138226966183940880492134400), (𝒜 240248286997558458792674599474619744256), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 52), ([(𝒝 176168292558761816779808669592534908927), (𝒝 168827271942049110656156702655526207487), (𝒝 160980444524793120722382081664839843839), (𝒝 152676976732611517043952424380952215551), (𝒝 143972374016672116552483085000311308287), (𝒝 134927049821357494080532854010734968831), (𝒝 125604771700412182886015111336332099583), (𝒝 116071063137384839065746529021033709567), (𝒝 106391637473112782840643784735564234751), (𝒝 96630932550211405965066180282103627775), (𝒝 86850802505847797560464514173055795199), (𝒝 77109408182126404283207159503097167871), (𝒝 67460331558827623506338226187001659391), (𝒝 57951924002551855251021695408846929919), (𝒝 48626884212627169775490632556100976639), (𝒝 39522050384591093181449771249811062783), (𝒝 30668382745008286778808344210772590591), (𝒝 22091107296645343073895935599655780351), (𝒝 13809989124049597411160493249785757695), (𝒝 5839703510734062123566969480609267711), (𝒜 1809725124908702809745639595130748928), (𝒜 9132443411255856733696530070854696960), (𝒜 16126271433543101654436149904027942912), (𝒜 22792206316513430331197642906460487680), (𝒜 29133941781022436135810934874117767168), (𝒜 35157414595659849765587950113260568576), (𝒜 40870385392822126863437452721333993472), (𝒜 46282058376476921544933772463733473280), (𝒜 51402742044338512948439677017293586432), (𝒜 56243551159821557383808515550421712896), (𝒜 60816148792863028799233113059607183360), (𝒜 65132526249867438810844613462231875584), (𝒜 69204818052752646844666671505757700096), (𝒜 73045148752196550068869089808368009216), (𝒜 76665508196507199708141237235819216896), (𝒜 80077651882902034962367997531293483008), (𝒜 83293023132780376004232008457454092288), (𝒜 86322694032774754428324876871803076608), (𝒜 89177322325319159051079661557594980352), (𝒜 91867121703956013907916516080993959936), (𝒜 94401843245925804218429534940872835072), (𝒜 96790765986134892944235894988263653376), (𝒜 99042694898169175131024538262965321728), (𝒜 101165964787461864204673663095395057664), (𝒜 103168448822495177023440038923497111552), (𝒜 105057570628080484184778637571090546688), (𝒜 106840319037536214671076900976164077568), (𝒜 108523264756317661919238278793161342976), (𝒜 110112578320269170915724125723103854592), (𝒜 111614048847010739424811645865230860288), (𝒜 113033103176865427938617965444010606592), (𝒜 114374825080045366579449709421540671488), (𝒜 115643974278775328301292615413666938880), (𝒜 116845005088904584962423638100358987776), (𝒜 117982084534437055674810746088789639168), (𝒜 119059109826562760408923536531407241216), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 40), ([(𝒝 351604626485408425316088881539968925695), (𝒝 336953086333255321341018071286327279615), (𝒝 321292034148058700058125253745710202879), (𝒝 304719598500311218575484953966793457663), (𝒝 287346559673696756603699838454874505215), (𝒝 269293493546191465624029304310279962623), (𝒝 250687670278563670036699818918766706687), (𝒝 231659864595507164954032953241869746175), (𝒝 212341230147458265331166318452554072063), (𝒝 192860374887955222748459919301077368831), (𝒝 173340750094633354969014052917241446399), (𝒝 153898435800211317699365249592961531903), (𝒝 134640373337396591531756477319210860543), (𝒝 115663064545122093853900079952759357439), (𝒝 97051729413946859126440767978450452479), (𝒝 78879891276556012510810206528589529087), (𝒝 61209341949961916547115977921416658943), (𝒝 44090428628609389647542120446651531263), (𝒝 27562599359980644439591351792563126271), (𝒝 11655143737016698183975855879863926783), (𝒜 3611931053782223199438731018235805696), (𝒜 18226942589244295546667013535139102720), (𝒜 32185540097131572781277636335117533184), (𝒜 45489713683993463535960779772406005760), (𝒜 58146835444563411815995661395087589376), (𝒜 70168754249442387461618336708723474432), (𝒜 81570959118904207246242315118107951104), (𝒜 92371820218494200930364143711509544960), (𝒜 102591911713039707279514085291483725824), (𝒜 112253416948829221317966888677169692672), (𝒜 121379613607046461632322143449010667520), (𝒜 129994434478026125134176844868839538688), (𝒜 138122098188085912183267374809137283072), (𝒜 145786803462492933365186625121300774912), (𝒜 153012480181447184906820103447009820672), (𝒜 159822590496668785735276959787705696256), (𝒜 166239973505295595569267546118963593216), (𝒜 172286727377368893694436816512620691456), (𝒜 177984123316084512816704626876705931264), (𝒜 183352546271826317128243248428012797952), (𝒜 188411457884490870713787239393398882304), (𝒜 193179377670587130912671999735766188032), (𝒜 197673878993652408912775495624526135296), (𝒜 201911596834412285951568156099763765248), (𝒜 205908244817737839139977003963110129664), (𝒜 209678639348959778773670019252162134016), (𝒜 213236729056930685421666609621081522176), (𝒜 216595628052049190979876688851980255232), (𝒜 219767651768149917339755132445937106944), (𝒜 222764354387366862682409455574860169216), (𝒜 225596567042459908758314834173513170944), (𝒜 228274436151383225358028214024710127616), (𝒜 230807461382497720128534065470148444160), (𝒜 221020606409911222554691633043149422592), (𝒜 201171422168307102618220651244939116544), (𝒜 180738120255979618625546965721991348224), (𝒜 159755671409767873636689264289515569152), (𝒜 138256784410208313710361565801058664448), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 40), ([(𝒝 44536201708101822394566489664229736447), (𝒝 42680355970026122711691642076458385407), (𝒝 40696639811188915018085590694824509439), (𝒝 38597482743262082936508216316350431231), (𝒝 36396916814426399644846478458468958207), (𝒝 34110214837432809445294997912223219711), (𝒝 31753497560202232740746820740022534143), (𝒝 29343329638255566233231382612633714687), (𝒝 26896323723960249701550020020437778431), (𝒝 24428770017525817247266455660439535615), (𝒝 21956305545850484500409183919878963199), (𝒝 19493633652866660310123146047863652351), (𝒝 17054300123827518063694178658048540671), (𝒝 14650528419518769355987567675933982719), (𝒝 12293112978930133224694044044809994239), (𝒝 9991366677172064165710957233353785343), (𝒝 7753116410192664564270707693292879871), (𝒝 5584739434257430433587544513453228031), (𝒝 3491232458929657322834305311976718335), (𝒝 1476305467300888751565994817111457791), (𝒜 457507318873910256683070715171176448), (𝒜 2308726138762180362189395503465103360), (𝒜 4076799899302626999327623159052500992), (𝒜 5761980678482934882439258883101818880), (𝒜 7365202266911440966477249130463756288), (𝒜 8887965508579798160316921525007548416), (𝒜 10332232329126104431151503946339581952), (𝒜 11700329596107012880036896275148308480), (𝒜 12994863347912533484185470024718221312), (𝒜 14218643450825543743492726634930241536), (𝒜 15374618385686178451651231401912565760), (𝒜 16465819613110977605082039782310150144), (𝒜 17495314799295235163009668366242676736), (𝒜 18466169089656256100767633811917766656), (𝒜 19381413576196699184122905214935105536), (𝒜 20244020105823011955505747093228617728), (𝒜 21056881605875571330612958245534302208), (𝒜 21822797153739040761781504230270435328), (𝒜 22544461078568224302779432439520428032), (𝒜 23224455451797108331552461273669042176), (𝒜 23865245393207157924880685894626967552), (𝒜 24469176687980507693995119385526665216), (𝒜 25038475276290387904344313088859701248), (𝒜 25575248237512887532411559816592359424), (𝒜 26081485946956258611155643298303967232), (𝒜 26559065133100991977463875149766852608), (𝒜 27009752607022185238610530222041202688), (𝒜 27435209475036253784170932177853218816), (𝒜 27836995678634480193902269066349903872), (𝒜 28216574734924803445313937296964190208), (𝒜 28575318575551420324492059537280335872), (𝒜 28914512402364882603807250040286609408), (𝒜 29235359496307510346134949139138478080), (𝒜 29538985930103591301923501756557295616), (𝒜 29826445147700759472162304518980108288), (𝒜 30098722383054210890823232392743878656), (𝒜 30356738899632560000680751132380758016), (𝒜 30601356037790704112884125044496662528), (𝒜 30833379063007439523142001879538466816), (𝒜 31053560812087384833081599425664516096), (𝒜 31262605137413023442801362900155891712), (𝒜 31461170152473395136926571126815981568), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 32), ([(𝒝 178643440007947551226030097976073912319), (𝒝 171199278762521448161213033673884958719), (𝒝 163242204179989995706377302431078809599), (𝒝 154822073469489200886044385767986298879), (𝒝 145995171928400285352449911592551710719), (𝒝 136822761804148574534861870854129582079), (𝒝 127369506578433054387997718701104168959), (𝒝 117701850333400526151774685626284113919), (𝒝 107886429675962973926296729263412346879), (𝒝 97988587794183962660725524530661949439), (𝒝 88071047869867428589779451524415487999), (𝒝 78192787899316717686169807118590279679), (𝒝 68408142683938920077489269000089108479), (𝒝 58766142922352515631168615103646924799), (𝒝 49310087226475918692356067344095641599), (𝒝 40077331364926310996597372244417576959), (𝒝 31099270552453200869670338030972436479), (𝒝 22401485214719003896787211559769210879), (𝒝 14004018133794768206542850507396874239), (𝒝 5921750779505615582912555676629729279), (𝒜 1835151587648307357291933721763512320), (𝒜 9260753356739737015347131672061542400), (𝒜 16352843985413053907084196961352417280), (𝒜 23112434607917321898629838908109619200), (𝒜 29543270841528431882464146325682257920), (𝒜 35651372865859845608648964784458301440), (𝒜 41444610349441599615171801946710343680), (𝒜 46932316814415699541900370004620083200), (𝒜 52124945591890969259530089650014126080), (𝒜 57033767606631616179253176491562762240), (𝒜 61670609793577702400821833475974758400), (𝒜 66047631935827408076042018778733608960), (𝒜 70177139044156353796497579360638730240), (𝒜 74071426018005242104886183104390103040), (𝒜 77742651161889678704464806348576522240), (𝒜 81202735136624530234120289924960747520), (𝒜 84463282041166532837251690525328670720), (𝒜 87535519523893113450238031374602731520), (𝒜 90430255067487294449116744950617210880), (𝒜 93157845866896611480161485273788579840), (𝒜 95728180001052421856725638412165447680), (𝒜 98150666874402881817009317494590013440), (𝒜 100434235169560038241172375103413944320), (𝒜 102587336795166245305628958698671964160), (𝒜 104617955536958406994052089792828538880), (𝒜 106533619320957542325361438813291806720), (𝒜 108341415172913360864412907517950033920), (𝒜 110048006116056453754307781789682237440), (𝒜 111659649381662184848051408764120596480), (𝒜 113182215423892457679787148880610590720), (𝒜 114621207329651301794712423928147476480), (𝒜 115981780295629982901593880757241118720), (𝒜 117268760917689570053555926605181747200), (𝒜 118486666094385632925520859393100349440), (𝒜 119639721396005784420891278729721937920), (𝒜 120731878789179833418242413156148183040), (𝒜 121766833642369275785565305744853565440), (𝒜 122748040960673671466234282608447979520), (𝒜 116272051641619397177199393474779021312), (𝒜 93830086853473501424911561423962767360), (𝒜 70957655178763368963199686762242768896), (𝒜 47679795543370102021087842041350586368), (𝒜 24019935680905817482854480647674658816), (𝒜 0)], 32), ([(𝒝 1606219675704260906217376976387572760575), (𝒝 1539287700698704603976427020105963012095), (𝒝 1467744017063079978157398682116586209279), (𝒝 1392036901153274454672546961849879363583), (𝒝 1312672425580197013386444535929237405695), (𝒝 1230201411729665363152417121980953657343), (𝒝 1145205262179909260985124240555222499327), (𝒝 1058281389251658504711751023544506515455), (𝒝 970028936295149955476359008272708009983), (𝒝 881035417267438361707185668730799521791), (𝒝 791864789113888052375927917807822438399), (𝒝 703047335051681998286280041582269825023), (𝒝 615071590383833112000658541499188772863), (𝒝 528378400141264580216734634006429040639), (𝒝 443357070992001526616408796798260346879), (𝒝 360343476285500856437806431654251593727), (𝒝 279619896813329153098599653477674123263), (𝒝 201416331410092569431677424623822045183), (𝒝 125912988825224825934237744295346962431), (𝒝 53243671395019079831618762655141986303), (𝒜 16500222946051013184633905559766040576), (𝒜 83265325907169558292485644610772664320), (𝒜 147031762050282878850992500058781384704), (𝒜 207808622690054152980424895094126018560), (𝒜 265629585436844702047737998611008454656), (𝒜 320548778955810020957308466400059195392), (𝒜 372636961044905931453562618484541620224), (𝒜 421978051309058558347573248699148533760), (𝒜 468666037784452702855260284284299116544), (𝒜 512802259658907671148402002033568120832), (𝒜 554493055321357066433861860059114373120), (𝒜 593847755866543153873536011944568291328), (𝒜 630976998160933996612722293220397023232), (𝒜 665991328157919112717676531100283830272), (𝒜 699000063658002685464596107026164088832), (𝒜 730110385758611990974043222428075687936), (𝒜 759426629284817010400609340532191133696), (𝒜 787049744317599781813915492389157339136), (𝒜 813076903142321196913590785165108445184), (𝒜 837601229415294056271989310398515904512), (𝒜 860711628874863727038794861407501287424), (𝒜 882492703399277825612423418830485716992), (𝒜 903024732598517833466418462876212658176), (𝒜 922383709310372813598802285643786354688), (𝒜 940641417383925898950374803859344195584), (𝒜 957865541940397711474963883591253098496), (𝒜 974119803876569570535277588314855571456), (𝒜 989464111795926574358339937007086600192), (𝒜 1003954725743558956077027583404240011264), (𝒜 1017644428172490179257155371082968989696), (𝒜 1030582698461655006134317897226873995264), (𝒜 1042815888037992305021996650543863300096), (𝒜 1054387393811225584173693834496007208960), (𝒜 1065337828139316565547787970124596641792), (𝒜 1075705183988235526066543271716801478656), (𝒜 1085524994297553284999896645806977974272), (𝒜 1094830484880272366161703514379850350592), (𝒜 1103652720393288790206067549325844545536), (𝒜 1112020743125944729009536742069152776192), (𝒜 1119961704502066088819551175139552919552), (𝒜 1127500989298579872267355946375230521344), (𝒜 1134662332697077682938204991597121110016), (𝒝 8743058996741628673192869649671258111), (𝒝 8743058996741628673192869649671258111)], 29), ([(𝒝 1606219675704260906217376976387572760575), (𝒝 1539287700698704603976427020105963012095), (𝒝 1467744017063079978157398682116586209279), (𝒝 1392036901153274454672546961849879363583), (𝒝 1312672425580197013386444535929237405695), (𝒝 1230201411729665363152417121980953657343), (𝒝 1145205262179909260985124240555222499327), (𝒝 1058281389251658504711751023544506515455), (𝒝 970028936295149955476359008272708009983), (𝒝 881035417267438361707185668730799521791), (𝒝 791864789113888052375927917807822438399), (𝒝 703047335051681998286280041582269825023), (𝒝 615071590383833112000658541499188772863), (𝒝 528378400141264580216734634006429040639), (𝒝 443357070992001526616408796798260346879), (𝒝 360343476285500856437806431654251593727), (𝒝 279619896813329153098599653477674123263), (𝒝 201416331410092569431677424623822045183), (𝒝 125912988825224825934237744295346962431), (𝒝 53243671395019079831618762655141986303), (𝒜 16500222946051013184633905559766040576), (𝒜 83265325907169558292485644610772664320), (𝒜 147031762050282878850992500058781384704), (𝒜 207808622690054152980424895094126018560), (𝒜 265629585436844702047737998611008454656), (𝒜 320548778955810020957308466400059195392), (𝒜 372636961044905931453562618484541620224), (𝒜 421978051309058558347573248699148533760), (𝒜 468666037784452702855260284284299116544), (𝒜 512802259658907671148402002033568120832), (𝒜 554493055321357066433861860059114373120), (𝒜 593847755866543153873536011944568291328), (𝒜 630976998160933996612722293220397023232), (𝒜 665991328157919112717676531100283830272), (𝒜 699000063658002685464596107026164088832), (𝒜 730110385758611990974043222428075687936), (𝒜 759426629284817010400609340532191133696), (𝒜 787049744317599781813915492389157339136), (𝒜 813076903142321196913590785165108445184), (𝒜 837601229415294056271989310398515904512), (𝒜 860711628874863727038794861407501287424), (𝒜 882492703399277825612423418830485716992), (𝒜 903024732598517833466418462876212658176), (𝒜 922383709310372813598802285643786354688), (𝒜 940641417383925898950374803859344195584), (𝒜 957865541940397711474963883591253098496), (𝒜 974119803876569570535277588314855571456), (𝒜 989464111795926574358339937007086600192), (𝒜 1003954725743558956077027583404240011264), (𝒜 1017644428172490179257155371082968989696), (𝒜 1030582698461655006134317897226873995264), (𝒜 1042815888037992305021996650543863300096), (𝒜 1054387393811225584173693834496007208960), (𝒜 1065337828139316565547787970124596641792), (𝒜 1075705183988235526066543271716801478656), (𝒜 1085524994297553284999896645806977974272), (𝒜 1094830484880272366161703514379850350592), (𝒜 1103652720393288790206067549325844545536), (𝒜 1112020743125944729009536742069152776192), (𝒜 1119961704502066088819551175139552919552), (𝒜 1127500989298579872267355946375230521344), (𝒜 1134662332697077682938204991597121110016), (𝒜 1141467930326781697527384480941860716544), (𝒝 6375113222883886883589761155255500799)], 27)]⟩

set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(𝒜 9438584051048053910), (𝒜 9838263505978427529)⟩, [(𝒝 41440266324845527039), (𝒝 39710455689188999167), (𝒝 37871576834461663231), (𝒝 35934054980280909823), (𝒝 33909575867642675199), (𝒝 31810811613239312383), (𝒝 29651123378386370559), (𝒝 27444254654116921343), (𝒝 25204028710263455743), (𝒝 22944062568654700543), (𝒝 20677507925671935999), (𝒝 18416827005455564799), (𝒝 16173608633886572543), (𝒝 13958427135690407935), (𝒝 11780744181582921727), (𝒝 9648851607625924607), (𝒝 7569851585799389183), (𝒝 5549669381144838143), (𝒝 3593093267496894463), (𝒝 1703835941791072255), (𝒜 115388102637256704), (𝒜 1862774395290779648), (𝒜 3537334081320648704), (𝒜 5138797196279283712), (𝒜 6667516818959106048), (𝒜 8124376599555473408), (𝒜 9510703510258188288), (𝒜 10828187087098871808), (𝒜 12078805938161582080), (𝒜 13264761885963583488), (𝒜 14388421790529486848), (𝒜 15452266854231310336), (𝒜 16458849033641787392), (𝒜 17410754064479682560), (𝒜 18310570534137495552), (𝒜 19160864402442289152), (𝒜 19964158364941811712), (𝒜 20722915469181321216), (𝒜 21439526423997972480), (𝒜 22116300080950542336), (𝒜 22755456612938285056), (𝒜 23359122961149722624), (𝒜 23929330169783779328), (𝒜 24468012273233821696), (𝒜 24977006444062703616), (𝒜 25458054149791809536), (𝒜 25912803103118196736), (𝒜 26342809822671405056), (𝒜 26749542650597081088), (𝒜 27134385098336501760), (𝒜 27498639414603546624), (𝒜 27843530288317595648), (𝒜 28170208615843495936), (𝒜 28479755275798052864), (𝒜 28773184866678210560), (𝒜 29051449372078768128), (𝒜 29315441727142625280), (𝒜 29565999266312224768), (𝒜 29803907038339661824), (𝒜 30029900978891784192), (𝒜 30244670935482236928), (𝒜 30448863541458894848), (𝒜 30643084939248009216), (𝒜 30827903354163691520)], [(𝒝 51610435069669277695), (𝒝 49453719536787259391), (𝒝 47066401083750350847), (𝒝 44471272872939094015), (𝒝 41693753350796869631), (𝒝 38761291900793126911), (𝒝 35702727905571241983), (𝒝 32547632916922892287), (𝒝 29325664883899891711), (𝒝 26065960655225094143), (𝒝 22796588663741349887), (𝒝 19544078344846835711), (𝒝 16333037008014278655), (𝒝 13185859104465223679), (𝒝 10122527564783157247), (𝒝 7160502440041644031), (𝒝 4314688660508246015), (𝒝 1597472386117009407), (𝒜 981185879462641664), (𝒜 3413613630174789632), (𝒜 5694256019509608448), (𝒜 7819483800504631296), (𝒜 9787389224989753344), (𝒜 11597578104255545344), (𝒜 13250964690105794560), (𝒜 14749574534315114496), (𝒜 16096359099251294208), (𝒜 17295024669346234368), (𝒜 18349877075915046912), (𝒜 19265682899264864256), (𝒜 19998821542799605760), (𝒜 20602666754068447232), (𝒜 21083994300539207680), (𝒜 21448399286708469760), (𝒜 21701464591146418176), (𝒜 21848709205170585600), (𝒜 21895546661790285824), (𝒜 21847252289114341376), (𝒜 21708938095513042944), (𝒜 21485534184959115264), (𝒜 21181775701350547456), (𝒜 20802194404485890048), (𝒜 20351114083475390464), (𝒜 19832649110997958656), (𝒜 19250705534927503360), (𝒜 18608984187721482240), (𝒜 17910985371055816704), (𝒜 17160014741356150784), (𝒜 16359190082223079424), (𝒜 15511448703083741184), (𝒜 14619555248448995328), (𝒜 13686109742722711552), (𝒜 12713555728174940160), (𝒜 11704188383101190144), (𝒜 10660162531114352640), (𝒜 9583500472463917056), (𝒜 8476099585691877376), (𝒜 7339739661406830592), (𝒜 6176089941433384960), (𝒜 4986715846308003840), (𝒜 3773085380987846656), (𝒜 2536575215182282752), (𝒜 1278476439213047808), (𝒜 0)], [((𝒜 11063825225148792832), (𝒜 11486949429815017472)), ((𝒜 11051172416297369600), (𝒜 11482279598461288448)), ((𝒜 11030120423827177472), (𝒜 11468285618979602432)), ((𝒜 11000722799051407360), (𝒜 11445013771555176448)), ((𝒜 10963053564255010816), (𝒜 11412540321788067840)), ((𝒜 10917206296541265920), (𝒜 11370970254164361216)), ((𝒜 10863292995604578304), (𝒜 11320435567658795008)), ((𝒜 10801442766702247936), (𝒜 11261093196500828160)), ((𝒜 10731800353084276736), (𝒜 11193122629907120128)), ((𝒜 10654524555126636544), (𝒜 11116723310556086272)), ((𝒜 10569786572809437184), (𝒜 11032111893476016128)), ((𝒜 10477768308382760960), (𝒜 10939519444400996352)), ((𝒜 10378660662791372800), (𝒜 10839188650726522880)), ((𝒜 10272661857399472128), (𝒜 10731371109338316800)), ((𝒜 10159975807624151040), (𝒜 10616324745269870592)), ((𝒜 10040810571630116864), (𝒜 10494311403651858432)), ((𝒜 9915376892121186304), (𝒜 10365594645806710784)), ((𝒜 9783886845153640448), (𝒜 10230437769738452992)), ((𝒜 9646552605215686656), (𝒜 10089102064698261504)), ((𝒜 9503585332461830144), (𝒜 9941845301956444160)), ((𝒜 9355194183880540160), (𝒜 9788920455841710080)), ((𝒜 9201585447438909440), (𝒜 9630574644528414720)), ((𝒜 9042961796167630848), (𝒜 9467048275505840128)), ((𝒜 8879521656498814976), (𝒜 9298574378398646272)), ((𝒜 8711458684263202816), (𝒜 9125378106280902656)), ((𝒜 8538961340444704768), (𝒜 8947676385753694208)), ((𝒜 8362212558555316224), (𝒜 8765677696911933440)), ((𝒜 8181389494386163712), (𝒜 8579581964544114688)), ((𝒜 7996663350014509056), (𝒜 8389580543284477952)), ((𝒜 7808199262923128832), (𝒜 8195856281097994240)), ((𝒜 7616156252447440896), (𝒜 7998583646384553984)), ((𝒜 7420687215463759872), (𝒜 7797928906505322496)), ((𝒜 7221938964423245824), (𝒜 7594050346154983424)), ((𝒜 7020052300685115392), (𝒜 7387098516117520384)), ((𝒜 6815162117595856896), (𝒜 7177216504285364224)), ((𝒜 6607397527509532672), (𝒜 6964540221694148608)), ((𝒜 6396882008252874752), (𝒜 6749198697969483776)), ((𝒜 6183733564505325568), (𝒜 6531314381286801408)), ((𝒜 5968064900587585536), (𝒜 6311003438918402048)), ((𝒜 5749983601387110400), (𝒜 6088376055263920128)), ((𝒜 5529592318652317696), (𝒜 5863536724847624192)), ((𝒜 5306988960222806016), (𝒜 5636584538218954752)), ((𝒜 5082266880366870528), (𝒜 5407613459581894656)), ((𝒜 4855515069464707072), (𝒜 5176712594844549120)), ((𝒜 4626818341745459200), (𝒜 4943966449317183488)), ((𝒜 4396257519769485312), (𝒜 4709455174907723776)), ((𝒜 4163909615085420544), (𝒜 4473254806093299712)), ((𝒜 3929848004139286528), (𝒜 4235437485036929024)), ((𝒜 3694142598848446464), (𝒜 3996071675497021440)), ((𝒜 3456860011739742208), (𝒜 3755222366066573312)), ((𝒜 3218063714980724736), (𝒜 3512951262674944000)), ((𝒜 2977814193421418496), (𝒜 3269316970889084928)), ((𝒜 2736169091545956352), (𝒜 3024375168198770688)), ((𝒜 2493183354065649664), (𝒜 2778178766822703104)), ((𝒜 2248909360455483392), (𝒜 2530778067303923712)), ((𝒜 2003397053316595712), (𝒜 2282220903414628352)), ((𝒜 1756694060917063680), (𝒜 2032552778773037056)), ((𝒜 1508845813692891136), (𝒜 1781816995507863552)), ((𝒜 1259895655313178624), (𝒜 1530054775440146432)), ((𝒜 1009884948091371520), (𝒜 1277305374319312896)), ((𝒜 758853173145239552), (𝒜 1023606189264470016)), ((𝒜 506838025641132032), (𝒜 768992859847131136)), ((𝒜 253875504887627776), (𝒜 513499363419357184)), ((𝒜 0), (𝒜 257158104670535680))], [(𝒜 250582326298279936), (𝒜 182841100858294272)], [(0, 8, 84), (8, 8, 93), (16, 8, 92), (24, 8, 82), (32, 8, 67), (40, 8, 50), (48, 8, 39), (56, 6, 31)], [29, 27], [([(𝒝 952044487262993358015026004382749556735), (𝒝 912260107788124649265827754965804777471), (𝒝 868221855262508602065293736688765370367), (𝒝 820350189319209578162208663996628729855), (𝒝 769113997534519914778213024871126925311), (𝒝 715019631660281655169528267458102689791), (𝒝 658599084407360940028607130984874246143), (𝒝 600397854623521290244858840994344337407), (𝒝 540963034904672633472323443522474606591), (𝒝 480832105242319846387206392905627336703), (𝒝 420522836833665092377128169243051819007), (𝒝 360524611383918549135957412527936110591), (𝒝 301291353633266181100162742259439108095), (𝒝 243236168292063000389580860917945466879), (𝒝 186727675366625285286367425018900512767), (𝒝 132087955950620980998175313966202355711), (𝒝 79591957478132290674874364509978361855), (𝒝 29468164271518599894593938774533603327), (𝒜 18099684807184979566683956076320129024), (𝒜 62970057002360949665807999481845645312), (𝒜 105040483482073810565255498905805651968), (𝒜 144244016456426649135472191359560974336), (𝒜 180545464183168453825176397180676603904), (𝒜 213937555164059637437375484787796475904), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 84), ([(𝒝 952044487263133592888828784797296885759), (𝒝 912303992673248181347419821808226926591), (𝒝 870057775849630053594978803552519979007), (𝒝 825545344733358572022269694941232889855), (𝒝 779035166356174208529821601081642188799), (𝒝 730818368645304510986063949692451946495), (𝒝 681201909569460107726773938826132848639), (𝒝 630501530701613018361642640404419444735), (𝒝 540963034904672633472323443522474606591), (𝒝 480832105242319846387206392905627336703), (𝒝 420522836833665092377128169243051819007), (𝒝 360524611383918549135957412527936110591), (𝒝 301291353633266181100162742259439108095), (𝒝 243236168292063000389580860917945466879), (𝒝 186727675366625285286367425018900512767), (𝒝 132087955950620980998175313966202355711), (𝒝 79591957478132290674874364509978361855), (𝒝 29468164271518599894593938774533603327), (𝒜 18099684807184979566683956076320129024), (𝒜 62970057002360949665807999481845645312), (𝒜 105040483482073810565255498905805651968), (𝒜 144244016456426649135472191359560974336), (𝒜 180545464183168453825176397180676603904), (𝒜 213937555164059637437375484787796475904), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 84), ([(𝒝 832187728411352997010469617245744005119), (𝒝 797450326576516442139694671574077538303), (𝒝 760522658087529809007547311671943888895), (𝒝 721614078255084819890590276482731343871), (𝒝 680959255702640131208337241539189145599), (𝒝 638812667076694760386135095329844887551), (𝒝 595442626156821550636874189915218247679), (𝒝 551125124523132440356560573181231890431), (𝒝 540963034904672633472323443522474606591), (𝒝 480832105242319846387206392905627336703), (𝒝 420522836833665092377128169243051819007), (𝒝 369839742584522525984247344366249574399), (𝒝 324792281105072859933402987694267564031), (𝒝 280307845494737879440409667559026065407), (𝒝 236576441440215579157706527766409641983), (𝒝 193764582451881264267708074534186778623), (𝒝 79591957478132290674874364509978361855), (𝒝 29468164271518599894593938774533603327), (𝒜 18099684807184979566683956076320129024), (𝒜 62970057002360949665807999481845645312), (𝒜 105040483482073810565255498905805651968), (𝒜 144244016456426649135472191359560974336), (𝒜 180545464183168453825176397180676603904), (𝒜 213937555164059637437375484787796475904), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 93), ([(𝒝 927691965580012866667606704457504522239), (𝒝 888968000437170661785836851626936107007), (𝒝 847802407392158198761430351380209467391), (𝒝 804428567968217810161988527383006674943), (𝒝 759108082029327190937397670771372851199), (𝒝 712124630687722341880271738160812130303), (𝒝 663777320177569089309322078271685263359), (𝒝 614373815659859832204093261585070424063), (𝒝 564223568243357305579352583728439230463), (𝒝 513631411918427631440766141842549899263), (𝒝 462891763785844761016192570140655615999), (𝒝 412283606251698526574797135679376588799), (𝒝 362066369614433954591379181999189131263), (𝒝 312476773300811857633377879918553071615), (𝒝 263726628592044872807090676225034682367), (𝒝 216001558563866866404430777877054619647), (𝒝 79591957478132290674874364509978361855), (𝒝 29468164271518599894593938774533603327), (𝒜 18099684807184979566683956076320129024), (𝒜 62970057002360949665807999481845645312), (𝒜 105040483482073810565255498905805651968), (𝒜 144244016456426649135472191359560974336), (𝒜 180545464183168453825176397180676603904), (𝒜 213937555164059637437375484787796475904), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 93), ([(𝒝 735939484565088827317350016028329902079), (𝒝 705219702563180586381547712574899879935), (𝒝 672562973334722350920174205419980324863), (𝒝 638154438806446873036325302102233448447), (𝒝 602201626558845456761524982812927590399), (𝒝 564929581261124959711350953586162925567), (𝒝 526575584355800168238247367419227013119), (𝒝 487383707095399195713455692170802495487), (𝒝 447599437527604503440917937389240844287), (𝒝 407464600932866484572337947336285093887), (𝒝 367212758856859689366259745079427071999), (𝒝 327065228477869813816067556449556889599), (𝒝 287227816256664069109217072668515237887), (𝒝 247888312084047400551746843188052099071), (𝒝 209214746180075922939454732623524397055), (𝒝 171354373620515607973689595696634658815), (𝒝 134433322185175147335988505921263239167), (𝒝 98556818912567933142853087510646489087), (𝒝 63809898965117528075653474752269385727), (𝒝 30258496288509760818050454080781811711), (𝒜 2049182312539657858493741127023198208), (𝒜 33081091168311924133640883702276816896), (𝒜 62819669162716080924028550511180382208), (𝒜 91260121985434582690005970532196941824), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 92), ([(𝒝 859106005475245870548223269194663198719), (𝒝 823244973748804254021506346405985255423), (𝒝 785122828127106554589714798407661387775), (𝒝 744955695811447538265647619568704684031), (𝒝 702985836110426726719775613484898713599), (𝒝 659475957073918704654530348305835098111), (𝒝 614703051466311904809560897698744238079), (𝒝 568952038201740526551141826650169147391), (𝒝 522509490103730990320032064219583086591), (𝒝 475657704229402663031738948362270932991), (𝒝 428669330885941692916535482434715647999), (𝒝 381802726800997282457387853913941606399), (𝒝 335298142117575692801284465568086228991), (𝒝 289374795163191189154613572174660763647), (𝒝 244228837624468988924078287416411029503), (𝒝 200032169124381515849892188358489145343), (𝒝 156932026134627174954970376390691520511), (𝒝 115051246446384752744484572153398689791), (𝒝 74489096670899897793952173461237399551), (𝒝 35322545431125146228022646767676817407), (𝒜 2392132597773086590431047806586191872), (𝒜 38617528596343877860047871435618648064), (𝒜 73333142427533832568241380702784847872), (𝒜 106533377407278160569140770172531900416), (𝒜 244437154368143590952059148621012008960), (𝒜 272081626630614657889540119151861825536), (𝒜 296925416822414627779593289379377840128), (𝒜 319036893823923146315667387123329138688), (𝒜 338495486203434647608069828791125409792), (𝒜 355389121847981587206034504332865437696), (𝒜 368913142775813539523805733911170908160), (𝒜 380052120848224933102467997244076326912), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 92), ([(𝒝 615030509044389143924242131279685877759), (𝒝 589357741706009871384206398315919572991), (𝒝 562066252089886306757052170018758852607), (𝒝 533310764783884794755241474848043565055), (𝒝 503264712245628865217979647984979148799), (𝒝 472116166103782136130623895153143709695), (𝒝 440063424356260697054922122354900336639), (𝒝 407310459299474458716220169351055015935), (𝒝 374062427256867164899550436564230209535), (𝒝 340521423548033063193027280192967540735), (𝒝 306882637423368608376773685106704383999), (𝒝 273331025417583660593320496066671411199), (𝒝 240038581634792750614520313411048308735), (𝒝 207162243587600477501157696912054288383), (𝒝 174842435473842924286061896115926597631), (𝒝 143202219537233290855278159480175460351), (𝒝 112347001771399192550014808611300048895), (𝒝 82364721253424352880534356622244315135), (𝒝 53326442548166224550054998594044297215), (𝒝 25287267180993329659028868320370622463), (𝒜 1712518036113821955510432782956363776), (𝒜 27646132280855049512841459384673370112), (𝒜 52498899588160763508107241987848011776), (𝒜 76266813314581388281953163141057609728), (𝒜 98955113634678869209482197028109811712), (𝒜 120576915131868472107815440649186967552), (𝒜 141151911897278483640743252014789558272), (𝒜 160705178967768736248109120722044977152), (𝒜 179266081606766796482047524841476587520), (𝒜 196867297886681832438663311990112387072), (𝒜 213543955263364687562644427905708326912), (𝒜 229332878190257389122961418759631273984), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 82), ([(𝒝 756316198078390274317686907150511636479), (𝒝 724745845873126412755565832320545980415), (𝒝 691184916191062948946692704248092688383), (𝒝 655823677173899295445001697079316185087), (𝒝 618875402431715424052807006245250662399), (𝒝 580571367676960604878245664632558583807), (𝒝 541155424207521637654798767689008414719), (𝒝 500878401127752641641886998008145379327), (𝒝 459992583565426870289621600084456112127), (𝒝 418746492466281548666338354787388489727), (𝒝 377380156234753054017631026814124031999), (𝒝 336121019885494178405418526884600217599), (𝒝 295180588254448616805523182988692553727), (𝒝 254751850764292998058761914397891756031), (𝒝 215007490060625849380932152331270619135), (𝒝 176098838421965806199563649049685917695), (𝒝 138155515857699035967647331617926545407), (𝒝 101285662935593184166513473238679420927), (𝒝 65576669274082943213747602621378592767), (𝒝 31096294399829506465207601459596623871), (𝒜 2105920131062632022169857273414811648), (𝒜 33997041367454256757391121166867890176), (𝒜 64559021960569435575602329665193115648), (𝒜 93786934855089324055854827168956678144), (𝒜 121687224005978230446243338264537726976), (𝒜 148276016697528810669975572295289143296), (𝒜 173577531175677999374001741727694585856), (𝒜 197622602750651252732909624146941444096), (𝒜 220447342516230919344984201286868008960), (𝒜 242091935398402920639346106898113888256), (𝒜 262599578382465686653524316779840536576), (𝒜 282015555288024951200800487055485304832), (𝒜 388931046913597592202838465120703610880), (𝒜 395653132432645638598676974519095132160), (𝒜 400321363337547867033522191157392572416), (𝒜 403037547048683827794782013368146329600), (𝒜 403901545624010911109924623911521091584), (𝒜 403010671691057412363927444580116463616), (𝒜 400459225159932744928741712881992597504), (𝒜 396338150396878540745076813401501466624), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 82), ([(𝒝 476561703609952554822639105901330431999), (𝒝 456668938032892457183253746223048294399), (𝒝 435521891513653073008407693340809625599), (𝒝 413240453735916112516796662676665139199), (𝒝 389959010337874956811445796507484159999), (𝒝 365823290245881393408883860593390387199), (𝒝 340986946376855213586731371644059647999), (𝒝 315608028426928362522927885624488755199), (𝒝 289845503545809585106461649204884275199), (𝒝 263855967037928699996285455066936115199), (𝒝 237790662980331274540063138827468799999), (𝒝 211792906541905560806011101343907839999), (𝒝 185995968840201554259608271192273715199), (𝒝 160521454262753399513736451256536268799), (𝒝 135478171712476829500193639982589542399), (𝒝 110961477032133447687662136266745446399), (𝒝 87053044966561401118272414901547827199), (𝒝 63821015869405945335604014591718195199), (𝒝 41320454732723146516891429357433651199), (𝒝 19594057449505257306334385106898124799), (𝒜 1326959395918797668388921203176243200), (𝒜 21421844452011547887550648547698278400), (𝒜 40679225920442938563671143904129843200), (𝒜 59095999218919882796393917882931609600), (𝒜 76676224741975221536827811947767398400), (𝒜 93430064437874293321992282682320486400), (𝒜 109372778443278820344215432918885990400), (𝒜 124523796367140350792325799426287206400), (𝒜 138905872137532696892919150767243264000), (𝒜 152544326641190728837548994954946150400), (𝒜 165466378690771028395291531027048038400), (𝒜 177700562032175250191180048345386188800), (𝒜 189276224082292732890562488732064153600), (𝒜 200223100717084310575776108535349248000), (𝒜 210570960606665244773817244620265881600), (𝒜 220349312204890393712150783765092761600), (𝒜 229587166427821447987091411241114009600), (𝒜 238312848241447747967908695488908492800), (𝒜 246553850718987956534107450411843584000), (𝒜 254336725577644081389826057519811788800), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 67), ([(𝒝 629398937657895754762321623783487569919), (𝒝 603126399544915699964909806004379582463), (𝒝 575197322338357290081578056072860532735), (𝒝 545770045323508898610380373980717514751), (𝒝 515022052711281059962561303622031769599), (𝒝 483145809885981933789112154457355845631), (𝒝 450344247511038277798961962128643194879), (𝒝 416826103112124242824561922380463603711), (𝒝 382801325903352673023979643474555174911), (𝒝 348476732583387653596099857576007565311), (𝒝 314052072441142757682795260283977727999), (𝒝 279716622991712557331173181825115750399), (𝒝 245646396489483109594066007328987021311), (𝒝 212001996843137712332811515763756105727), (𝒝 178927128860226187293478233674658873343), (𝒝 146547729781779442135540169349827395583), (𝒝 114971668110963403274565753553689772031), (𝒝 84288937369857341492629971758965850111), (𝒝 54572262343603863711225402314794729471), (𝒝 25878031847099588907161691293732569087), (𝒜 1752526121549252057475210115905748992), (𝒜 28292005082733170220851705426953109504), (𝒜 53725386209437785150621240324094164992), (𝒜 78048569254449905540933455603906379776), (𝒜 101266916814021146459689925958596296704), (𝒜 123393849856295379966961566629425577984), (𝒜 144449522568507221424976361585821876224), (𝒜 164459595794028218200446429894681821184), (𝒜 183454120831669663401318427872030883840), (𝒜 201466539183530363892155241112560205824), (𝒜 218532798957988711992618640105332015104), (𝒜 234690584906508918093529307239759740928), (𝒜 249978656402480059925217866062984380416), (𝒜 264436285860362435868146287483163770880), (𝒜 278102789006124175650026397878867460096), (𝒜 291017137895991131103335733054350032896), (𝒜 303217647483958546244114751783778123776), (𝒜 314741726784153746223556456749799047168), (𝒜 325625686123121433658344319248016343040), (𝒜 335904592570819907896691280963780476928), (𝒜 390734795389533192557916042617889488896), (𝒜 383732756351104087511122806436756717568), (𝒜 375411793112736652168483042071962189824), (𝒜 365847802454262601178936610825065988096), (𝒜 355112838241151586312215539731933429760), (𝒜 343275168782606006688010988601307299840), (𝒜 330399363247822361150871409760522993664), (𝒜 316546400234880118647159382052326866944), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 67), ([(𝒝 325707895815389361724510163515463434239), (𝒝 312112110067241928514734887003811217407), (𝒝 297659081273033612227905569497381076991), (𝒝 282430748489776645172629655380132102143), (𝒝 266518958089330564816993673146479411199), (𝒝 250023309056678698498130128382149525503), (𝒝 233048816058078834225390860075647631359), (𝒝 215703498755143417341326368512109707263), (𝒝 198096003846596235040731299383726833663), (𝒝 180333356984549173422917578091306942463), (𝒝 162518926504552272670150140064956415999), (𝒝 144750661699936128660678403758542028799), (𝒝 127119647219218159332568972022947774463), (𝒝 109708994040233215282613323096618172415), (𝒝 92593068018538314935155835247177760767), (𝒝 75837040464929772078033431586876162047), (𝒝 59496732292168685348045759519920226303), (𝒝 43618714282249903189498075492399448063), (𝒝 28240620811917956543117735073345961983), (𝒝 13391632550456853765750131159870734335), (𝒜 906915409700884804877739891489767424), (𝒜 14640840478990473554527949679165964288), (𝒜 27802370558903655951925619257375719424), (𝒜 40389383810949409083437573589142863872), (𝒜 52404655327103135056903093294819442688), (𝒜 63855130329278001336840811732793294848), (𝒜 74751238415497295278068505164411568128), (𝒜 85106258825364592218434213357706805248), (𝒜 94935742816940111416164955581820436480), (𝒜 104256996045873733629693514860963299328), (𝒜 113088621312453046614718893793359167488), (𝒜 121450120113057132956179061339183906816), (𝒜 129361550050574005940431370659091709952), (𝒜 136843234221710902580945746700649103360), (𝒜 143915518136463733103970390876107046912), (𝒜 150598569459042666050546067568708288512), (𝒜 156912215809574441271283849446788431872), (𝒜 162875815993018723281040420197258756096), (𝒜 168508160254079854096275726771557498880), (𝒜 173827395464138059744657634651396898816), (𝒜 178850971507267297294350883655449051136), (𝒜 183595605494636836266927332496920018944), (𝒜 188077260816229599240864188890630586368), (𝒜 192311138394447002587835242280413822976), (𝒜 196311677847147827927216605329931370496), (𝒜 200092566579658447385516518434213462016), (𝒜 203666755112886711988059749081956745216), (𝒜 207046477210092027250322607838263771136), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 50), ([(𝒝 485973046966396067372074032684188303359), (𝒝 465687430587987938631748148374129344511), (𝒝 444122763193508991690058034040000217087), (𝒝 421401302099141569814201117397185724415), (𝒝 397660086847859132381354732622236876799), (𝒝 373047724282876012509256357356247187455), (𝒝 347720901724312882270259006099465175039), (𝒝 321840790100969800533203063967471108095), (𝒝 295569495913487345881549212876271517695), (𝒝 269066706977017100821840325863219920895), (𝒝 242486654201010430120497869618151423999), (𝒝 215975483003308401329329535811007283199), (𝒝 189669096396213061824512871456514768895), (𝒝 163691500262460677099514996105804775423), (𝒝 138153652309492859542836928765390487551), (𝒝 113152791507839294882210259152217833471), (𝒝 88772205549961489422251038294363078655), (𝒝 65081380454210291290880067445557559295), (𝒝 42136468659541578046517981937114546175), (𝒝 19981009235614582143709491995611234303), (𝒜 1353164754848083363567030957649166336), (𝒜 21844892153786623532652857712372088832), (𝒜 41482576587757512075840965693287694336), (𝒜 60263052163855170054150265501445521408), (𝒜 78190459463011852645950258593956626432), (𝒜 95275161115972357107430702197266972672), (𝒜 111532718623072200253257698141999726592), (𝒜 126982945297450109591406583664735158272), (𝒜 141649044421435995391358637792003358720), (𝒜 155556836929413009968380583814881083392), (𝒜 168734079162734911864951510987421253632), (𝒜 181209868363861916305325950937306497024), (𝒜 193014131514962900894765569327159574528), (𝒜 204177191728733317976875280540672983040), (𝒜 214729405559655966777191909464335187968), (𝒜 224700864207091779881041052434188730368), (𝒜 234121151507020421398898311534800273408), (𝒜 243019151798915223290610909362408914944), (𝒜 251422901100906335600050572705996472320), (𝒜 259359475484807977601995970607027585024), (𝒜 266854911081280726993138534320915349504), (𝒜 273934150685865563188021649612384239616), (𝒜 280621012503062848759008480479204605952), (𝒜 286938177096257829772619730492288139264), (𝒜 292907189123034858633742072667694956544), (𝒜 298548470900927469494717859180339789824), (𝒜 303881345277758048533857174105698074624), (𝒜 308924065661821028442973579072193429504), (𝒜 301773792699936662787772812829795549184), (𝒜 286135724438259713002392175172432953344), (𝒜 269683194139595876061326957072558850048), (𝒜 252464163788708735489046875517623468032), (𝒜 234523708784487200515642257201231298560), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 50), ([(𝒝 166042614887700960349503812086488104959), (𝒝 159111619827160969771907787596320735231), (𝒝 151743610869227087585872703407278522367), (𝒝 143980359722422631150179058555474149375), (𝒝 135868688744901759736301072233057484799), (𝒝 127459372499145961531686746165205794815), (𝒝 118805946407572154385700076157078077439), (𝒝 109963477809056215761063719352303353855), (𝒝 100987353699697371011839645821704339455), (𝒝 91932134682308858139085761265748934655), (𝒝 82850516896443419942636715312676863999), (𝒝 73792433908342363802687133644436275199), (𝒝 64804319757248421023949959187614662655), (𝒝 55928543585153145113548475840136740863), (𝒝 47203016358519710714125939951032860671), (𝒝 38660961757213749461532108909856161791), (𝒝 30330836722068910985932322919747158015), (𝒝 22236382570133808065879478078648877055), (𝒝 14396784928789953954270400705237876735), (𝒝 6826919810238281705005993288263532543), (𝒜 462336369622545974617729351859306496), (𝒜 7463753469038302821696062347387338752), (𝒜 14173369350228309527398891977489514496), (𝒜 20590102321235001421502688627301285888), (𝒜 26715367096083029637296019644300132352), (𝒜 32552704279167478659398941222205652992), (𝒜 38107430774838115269498811377738842112), (𝒜 43386316206109383400562510316900974592), (𝒜 48397288448191823885983408579328081920), (𝒜 53149169750571463917951528768909606912), (𝒜 57651443634046139804428913379274391552), (𝒜 61914051765657418268400403433037758464), (𝒜 65947219309961311494583378816645726208), (𝒜 69761306777597076197160669379234365440), (𝒜 73366686105273485202117777932364546048), (𝒜 76773638565703471195434680257974632448), (𝒜 79992272080540582064662386907061157888), (𝒜 83032455574173514848924101790960451584), (𝒜 85903768124681657355111106847724011520), (𝒜 88615460824883807451256660791304126464), (𝒜 91176429450468403880645289474726559744), (𝒜 93595196216854771924539543689495576576), (𝒜 95879899099969472951406593772798083072), (𝒜 98038287377421873865126124420652335104), (𝒜 100077722221409685820586926943904989184), (𝒜 102005181333734485135295179999636619264), (𝒜 103827266759920265599848267847579992064), (𝒜 105550215149638732216897894387489439744), (𝒜 107179909847545582886482767552354189312), (𝒜 108721894299130185596406696140592906240), (𝒜 110181386346864683588734744226300952576), (𝒜 111563293067093707490944599640613322752), (𝒜 112872225864589272242642765368854052864), (𝒜 114112515597423179460005701413383438336), (𝒜 115288227552873583769182185654258237440), (𝒜 116403176133197737700181514599134134272), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 39), ([(𝒝 331196548971536520395497647253959475199), (𝒝 317371654401295422333080550397276323839), (𝒝 302675070989202803936237862168727388159), (𝒝 287190118584906446084508049210469253119), (𝒝 271010191305608459230939943666712575999), (𝒝 254236566524474653219520098611411025919), (𝒝 236976028558074653280026293544209612799), (𝒝 219338417356887868977754450749523230719), (𝒝 201434210474995039859181873506518302719), (𝒝 183372237102864965433616698654295326719), (𝒝 165257607483285587113683357196615679999), (𝒝 147189921498059221693778905345818623999), (𝒝 129261798704896415918243656564966686719), (𝒝 111557750622842916554721469493076295679), (𝒝 94153396280599705236809639273315696639), (𝒝 77115005220615714884165660859999191039), (𝒝 60499339019458299772488118326704209919), (𝒝 44353753244731942894076975005795614719), (𝒝 28716516467326765015840637764050616319), (𝒝 13617301093370191206785407423642337279), (𝒜 922198257276169350979792649343467520), (𝒜 14887559997725153504763645838743306240), (𝒜 28270881058271443515077850241192427520), (𝒜 41070003844350306826349499665413570560), (𝒜 53287750212284970944634529178179338240), (𝒜 64931182421108868467075766306251735040), (𝒜 76010905822785683417150243829385789440), (𝒜 86540423431476801390048250176775127040), (𝒜 96535548566625450487882408956159590400), (𝒜 106013878509423054223426476905531965440), (𝒜 114994329544478039526468348631308042240), (𝒜 123496731796830402109957297512571207680), (𝒜 131541480869234939081973142427491368960), (𝒜 139149242332223802295242065353428172800), (𝒜 146340704547314425329768553594497269760), (𝒜 153136375033277585838827151342446837760), (𝒜 159556415534561803088875764746614210560), (𝒜 165620511080229092875649865383757742080), (𝒜 171347768558016484761862053678179942400), (𝒜 176756640640557889236968175841239367680), (𝒜 181864871267928138497954995739327201280), (𝒜 186689459259005033886321548788362117120), (𝒜 191246637010178583172585425780489584640), (𝒜 195551861601566324450732816632098324480), (𝒜 199619815979651099107070002403035054080), (𝒜 203464418202504911933863987351576903680), (𝒜 207098837026203897733110654863860039680), (𝒜 210535512370763831696887350375512801280), (𝒜 213786179437101027561952321004309053440), (𝒜 216861895446981910913626795418635468800), (𝒜 219773068158806454757190573944335237120), (𝒜 222529485461978717783318593932613386240), (𝒜 225140345485228695988348307929489735680), (𝒜 215904167693552058429275893070198472704), (𝒜 196645289995614298197926741916505866240), (𝒜 176784380545816449906305144936774762496), (𝒜 156356439800533624748375394518214639616), (𝒜 135394299101627403202461590695991836672), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 39), ([(𝒝 42007005532254795021014161674532290559), (𝒝 40253537917636422675382933337252298751), (𝒝 38389510461389964683289061148063694847), (𝒝 36425490958970927935812954492539764735), (𝒝 34373324966168380368728782801784012799), (𝒝 32245857904192414460459840102073368575), (𝒝 30056633662285921448432205276475555839), (𝒝 27819583688170138572385489093725782015), (𝒝 25548720299424674561122828472985583615), (𝒝 23257846744967097575328226532252450815), (𝒝 20960294584452847026497106586107903999), (𝒝 18668696476038760818983442691863347199), (𝒝 16394799734982874140873255825300258815), (𝒝 14149323301017856245511394725833211903), (𝒝 11941858243153483755919085567939182591), (𝒝 9780809797026772809562589879611686911), (𝒝 7673377264285909578733812663793483775), (𝒝 5625566944200985622222396331147657215), (𝒝 3642232595285139743045994202787741695), (𝒝 1727137689507571648836956549896208383), (𝒜 116966156246286975971637099082285056), (𝒜 1888249793448064781425727973172969472), (𝒜 3585710843619290336548260694307373056), (𝒜 5209075650264753986982377611558125568), (𝒜 6758702120900548943334605970915459072), (𝒜 8235485990567420196113980325586010112), (𝒜 9640772379194888118498832603448082432), (𝒜 10976273928995985513845519734341107712), (𝒜 12243996307600395575139586926570373120), (𝒜 13446171449763043237849031519326175232), (𝒜 14585198584807613836278086917551030272), (𝒜 15663592848157006942239788387484565504), (𝒜 16683941097072914809102352621489881088), (𝒜 17648864429928394186698923804815523840), (𝒜 18560986835769873235305725381289443328), (𝒜 19422909366622597878985790813506633728), (𝒜 20237189218547997015433780209351917568), (𝒜 21006323123855868231456984495317581824), (𝒜 21732734486840024234206131319964958720), (𝒜 22418763735031562822957424198763413504), (𝒜 23066661404528163964022029177097027584), (𝒜 23678583524675118227731512644322983936), (𝒜 24256588916335970935583453282400468992), (𝒜 24802638063857633958684259430164332544), (𝒜 25318593265069145143305627809479655424), (𝒜 25806219803891017788448923249545314304), (𝒜 26267187927223652567107522819054895104), (𝒜 26703075440725188705513863983696707584), (𝒜 27115370767663756568109487622436421632), (𝒜 27505476340454053585228850386320752640), (𝒜 27874712217430152588047279842903719936), (𝒜 28224319836419899805567042318313193472), (𝒜 28555465833505848562074828686862843904), (𝒜 28869245869456197566540959308679479296), (𝒜 29166688418468966062899188452913315840), (𝒜 29448758483515415501788903747922952192), (𝒜 29716361211565251627461625799161937920), (𝒜 29970345388489692444980938023897137152), (𝒜 30211506799407825918147733782827892736), (𝒜 30440591444680420047910359014244876288), (𝒜 30658298606211093442413309323108155392), (𝒜 30865283760738547275738505396745142272), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 31), ([(𝒝 168459056943318975771281285995539988479), (𝒝 161427194114809317168694407296834338815), (𝒝 153951957462803263997784203971457449983), (𝒝 146075726605506109110474367310692876287), (𝒝 137846005313584476976085689793144422399), (𝒝 129314307079030324246756262841583403007), (𝒝 120534946432962759525171979216454942719), (𝒝 111563792117160406872975073575098646527), (𝒝 102457037182642784475737591289456099327), (𝒝 93270036260523075788435877642190716927), (𝒝 84056252384851981771432616454520831999), (𝒝 74866345812242038237915360303618457599), (𝒝 65747426343187473528883170218688380927), (𝒝 56742479723897006035269343372568952831), (𝒝 47889968644581311590445903232983105535), (𝒝 39223600294097517774697945864492548095), (𝒝 30772245751232059241771288746795204607), (𝒝 22559991843835163340242223240868528127), (𝒝 14606303410483008381230481555186515967), (𝒝 6926272956121637059761370063723036671), (𝒜 469064817305409038348908940752846848), (𝒜 7572374546751075851712053414069272576), (𝒜 14379636432873705512779757156300750848), (𝒜 20889753041697100057337087141026463744), (𝒜 27104159675782583277635267335475429376), (𝒜 33026448466450230417782362992013213696), (𝒜 38662013695723516688160639476098400256), (𝒜 44017723505914259443288820134755434496), (𝒜 49101621147741168904021531406851112960), (𝒜 53922657262155906604471251933547462656), (𝒜 58490453384998451610508053876337278976), (𝒜 62815095865820691511076533386327621632), (𝒜 66906958677469061245219734520179195904), (𝒜 70776553108584255953263119315993886720), (𝒜 74434402040161719915140481033462349824), (𝒜 77890936369754886017312101343925633024), (𝒜 81156411121054902823061855346301599744), (𝒜 84240838842326498778647850662013960192), (𝒜 87153938017350066438866299671816437760), (𝒜 89905094371428738419667956674049605632), (𝒜 92503333141753986442260457914758070272), (𝒜 94957300568771844875939666848947109888), (𝒜 97275253061542982557934012224541556736), (𝒜 99465052674028359011268025223009533952), (𝒜 101534167706623402740205412661426388992), (𝒜 103489677408627579650974668929244332032), (𝒜 105338279906082936523298975665652498432), (𝒜 107086302611520839759643661175747510272), (𝒜 108739714490757936448139333340921593856), (𝒜 110304139663843090007756418195778437120), (𝒜 111784871909260399432668821122751397888), (𝒜 113186889716742301326701950953456664576), (𝒜 114514871601497695226492002526226808832), (𝒜 115773211449198789379434902057037856768), (𝒜 116966033709834189253755224141301022720), (𝒜 118097208297205805377018158195551502336), (𝒜 119170365086925567566333836357124751360), (𝒜 120188907931888974596173935430930006016), (𝒜 113928750525833465733712745734718095360), (𝒜 91988670985155681055261892078406205440), (𝒜 69601140391337706015986772159124996096), (𝒜 46791553818182305013104265357250527232), (𝒜 23583727678430579459951185824451657728), (𝒜 0)], 31), ([(𝒝 1528875974481579453007891517163207393279), (𝒝 1465057226297705837170932758706154110975), (𝒝 1397214571066283253827956923144626765823), (𝒝 1325732631503700143903221281703138951167), (𝒝 1251042535356883891164449103797446246399), (𝒝 1173611801212826533673186042257592025087), (𝒝 1093933368918159039882022239166445649919), (𝒝 1012514283796414198182366753409160183807), (𝒝 929864534489315591630415272241799364607), (𝒝 846486500430304499033631858857982558207), (𝒝 762865393573942138227897316149297151999), (𝒝 679460988838842936005161734440065433599), (𝒝 596700838435289538346084603242592862207), (𝒝 514975066087207247774615087109376049151), (𝒝 434632745831006086431463355388207824895), (𝒝 355979792422152809229008042226201133055), (𝒝 279278229758411467645112851358640242687), (𝒝 204746661535361795730066720694267281407), (𝒝 132561743876968053268179307227825307647), (𝒝 62860451123615589377158951883235131391), (𝒜 4257069597000809176369909496260067328), (𝒜 68724245073976166331430043586276622336), (𝒜 130504593002664995213520146188183011328), (𝒜 189588153452920272643875347842344157184), (𝒜 245987952732985301707844133276547547136), (𝒜 299736591780868976137880563644582854656), (𝒜 350883027229327729092765174201965346816), (𝒜 399489591955918811870424262454286483456), (𝒜 445629283714539810046631916947961282560), (𝒜 489383335418134137666290670010122633216), (𝒜 530839068788966373956470525585298292736), (𝒜 570088024037339919657829402429412605952), (𝒜 607224351742823644215645392450244050944), (𝒜 642343448715510145549663187679230033920), (𝒜 675540816973683170306598212862228824064), (𝒜 706911123725809212879835993421081739264), (𝒜 736547440010178674036284726444434653184), (𝒜 764540636242209058925892314867655770112), (𝒜 790978914010047868859759147187815055360), (𝒜 815947454901312987010245925317170429952), (𝒜 839528168838548271968161439515506900992), (𝒜 861799526101282717050584996915621920768), (𝒜 882836458994596219804183115873539588096), (𝒜 902710320793457149125215399076505321472), (𝒜 921488891202037918508061545848123686912), (𝒜 939236419031697840408706329295666020352), (𝒜 956013694151296149550326553722069450752), (𝒜 971878141962443011046014803964950740992), (𝒜 986883934728685193372312947349746876416), (𝒜 1001082115012983265593050104431189688320), (𝒜 1014520727312827734730968800116781088768), (𝒜 1027244954674350021145150580434545934336), (𝒜 1039297257678945519198872926144956465152), (𝒜 1050717513709052136786319418342609256448), (𝒜 1061543154842291271331088559469672529920), (𝒜 1071809303074134181006851961097023389696), (𝒜 1081548901896691850321495692539812904960), (𝒜 1090792843498291966729228907017379250176), (𝒜 1099570091065765101829728100312225415168), (𝒜 1107907795832913365840127482757113708544), (𝒜 1115831408680804949172050761391114551296), (𝒜 1123364786169195397283359755481944948736), (𝒝 9244856085238297068137606309218353151), (𝒝 9244856085238297068137606309218353151)], 29), ([(𝒝 1528875974481579453007891517163207393279), (𝒝 1465057226297705837170932758706154110975), (𝒝 1397214571066283253827956923144626765823), (𝒝 1325732631503700143903221281703138951167), (𝒝 1251042535356883891164449103797446246399), (𝒝 1173611801212826533673186042257592025087), (𝒝 1093933368918159039882022239166445649919), (𝒝 1012514283796414198182366753409160183807), (𝒝 929864534489315591630415272241799364607), (𝒝 846486500430304499033631858857982558207), (𝒝 762865393573942138227897316149297151999), (𝒝 679460988838842936005161734440065433599), (𝒝 596700838435289538346084603242592862207), (𝒝 514975066087207247774615087109376049151), (𝒝 434632745831006086431463355388207824895), (𝒝 355979792422152809229008042226201133055), (𝒝 279278229758411467645112851358640242687), (𝒝 204746661535361795730066720694267281407), (𝒝 132561743876968053268179307227825307647), (𝒝 62860451123615589377158951883235131391), (𝒜 4257069597000809176369909496260067328), (𝒜 68724245073976166331430043586276622336), (𝒜 130504593002664995213520146188183011328), (𝒜 189588153452920272643875347842344157184), (𝒜 245987952732985301707844133276547547136), (𝒜 299736591780868976137880563644582854656), (𝒜 350883027229327729092765174201965346816), (𝒜 399489591955918811870424262454286483456), (𝒜 445629283714539810046631916947961282560), (𝒜 489383335418134137666290670010122633216), (𝒜 530839068788966373956470525585298292736), (𝒜 570088024037339919657829402429412605952), (𝒜 607224351742823644215645392450244050944), (𝒜 642343448715510145549663187679230033920), (𝒜 675540816973683170306598212862228824064), (𝒜 706911123725809212879835993421081739264), (𝒜 736547440010178674036284726444434653184), (𝒜 764540636242209058925892314867655770112), (𝒜 790978914010047868859759147187815055360), (𝒜 815947454901312987010245925317170429952), (𝒜 839528168838548271968161439515506900992), (𝒜 861799526101282717050584996915621920768), (𝒜 882836458994596219804183115873539588096), (𝒜 902710320793457149125215399076505321472), (𝒜 921488891202037918508061545848123686912), (𝒜 939236419031697840408706329295666020352), (𝒜 956013694151296149550326553722069450752), (𝒜 971878141962443011046014803964950740992), (𝒜 986883934728685193372312947349746876416), (𝒜 1001082115012983265593050104431189688320), (𝒜 1014520727312827734730968800116781088768), (𝒜 1027244954674350021145150580434545934336), (𝒜 1039297257678945519198872926144956465152), (𝒜 1050717513709052136786319418342609256448), (𝒜 1061543154842291271331088559469672529920), (𝒜 1071809303074134181006851961097023389696), (𝒜 1081548901896691850321495692539812904960), (𝒜 1090792843498291966729228907017379250176), (𝒜 1099570091065765101829728100312225415168), (𝒜 1107907795832913365840127482757113708544), (𝒜 1115831408680804949172050761391114551296), (𝒜 1123364786169195397283359755481944948736), (𝒜 1130530291006503259040332127063991386112), (𝒝 6745645987376540546982143087402287103)], 27)]⟩

set_option maxRecDepth 100000 in
def hd2 : BCell2 := ⟨⟨(𝒜 9838263505978427528), (𝒜 10237942960908801147)⟩, [(𝒝 39535536079496019967), (𝒝 37882381067947606015), (𝒝 36133497275135557631), (𝒝 34297899844695490559), (𝒝 32385627094702358527), (𝒝 30407525394368430079), (𝒝 28375016204782272511), (𝒝 26299855241201319935), (𝒝 24193893604872159231), (𝒝 22068849990262849535), (𝒝 19936101810871205887), (𝒝 17806501449820012543), (𝒝 15690221998338736127), (𝒝 13596634958448820223), (𝒝 11534220600486658047), (𝒝 9510510094056423423), (𝒝 7532057248369999871), (𝒝 5604436742418464767), (𝒝 3732265101206487039), (𝒝 1919240357543935999), (𝒝 168196290369290239), (𝒜 1518832706497019904), (𝒜 3140539747789701120), (𝒜 4696269769676947456), (𝒜 6185942746532937728), (𝒜 7609978027857936384), (𝒜 8969221527006347264), (𝒜 10264877045532065792), (𝒜 11498442618149273600), (𝒜 12671652422511230976), (𝒜 13786424514625667072), (𝒜 14844814425273139200), (𝒜 15848974479502868480), (𝒜 16801118573371064320), (𝒜 17703492055012999168), (𝒜 18558346302144380928), (𝒜 19367917559247536128), (𝒜 20134409590181724160), (𝒜 20859979708734898176), (𝒜 21546727768726700032), (𝒜 22196687720270528512), (𝒜 22811821370142359552), (𝒜 23394014016500137984), (𝒜 23945071661751992320), (𝒜 24466719540875624448), (𝒜 24960601733159976960), (𝒜 25428281655925145600), (𝒜 25871243265150287872), (𝒜 26290892813356761088), (𝒜 26688561036853772288), (𝒜 27065505664502595584), (𝒜 27422914157536608256), (𝒜 27761906605057114112), (𝒜 28083538713062146048), (𝒜 28388804836408164352), (𝒜 28678641012717912064), (𝒜 28953927965334306816), (𝒜 29215494050037104640), (𝒜 29464118125255458816), (𝒜 29700532331448631296), (𝒜 29925424768397344768), (𝒜 30139442063426453504), (𝒜 30343191825693540352), (𝒜 30537244984211406848)], [(𝒝 48298904244684062719), (𝒝 46277967931517173759), (𝒝 44052915613417340927), (𝒝 41643631623719092223), (𝒝 39072148314145161215), (𝒝 36362175612073279487), (𝒝 33538594408927068159), (𝒝 30626935390875942911), (𝒝 27652864542655905791), (𝒝 24641694817052524543), (𝒝 21617940615745503231), (𝒝 18604928102278627327), (𝒝 15624470329290653695), (𝒝 12696612066555854847), (𝒝 9839445371112128511), (𝒝 7068993587458867199), (𝒝 4399158757293031423), (𝒝 1841725431091298303), (𝒜 593587394175827968), (𝒜 2899035089230888960), (𝒜 5068725872446406656), (𝒜 7098477452594249728), (𝒜 8985659587927474176), (𝒜 10729029359739338752), (𝒜 12328564895690784768), (𝒜 13785302190983741440), (𝒜 15101178629297537024), (𝒜 16278885843769229312), (𝒜 17321733709186990080), (𝒜 18233526534457524224), (𝒜 18989023198730780672), (𝒜 19603675833857736704), (𝒜 20101044302417756160), (𝒜 20485986968101978112), (𝒜 20763411937704804352), (𝒜 20938224670609506304), (𝒜 21015284594904137728), (𝒜 20999369756160032768), (𝒜 20895148550255542272), (𝒜 20707157637798559744), (𝒜 20439785199743533056), (𝒜 20097258761998041088), (𝒜 19683636891388739584), (𝒜 19202804137901162496), (𝒜 18658468670904205312), (𝒜 18054162124430639104), (𝒜 17393241230590083072), (𝒜 16678890877703159808), (𝒜 15914128282711228416), (𝒜 15101808014207746048), (𝒜 14244627643759591424), (𝒜 13345133840146890752), (𝒜 12405728752439394304), (𝒜 11428676555727962112), (𝒜 10416110056348057600), (𝒜 9370037274588217344), (𝒜 8292347938630270976), (𝒜 7184819839221891072), (𝒜 6049125005722124288), (𝒜 4886835674730201088), (𝒜 3699430030594539520), (𝒜 2488297704212398080), (𝒜 1254745021781901312), (𝒜 0)], [((𝒜 10855342629340577792), (𝒜 11267806307861659648)), ((𝒜 10843182777726140416), (𝒜 11263337659906392064)), ((𝒜 10822948339008405504), (𝒜 11249945299226984448)), ((𝒜 10794686888590442496), (𝒜 11227669764140695552)), ((𝒜 10758464252097331200), (𝒜 11196577921869283328)), ((𝒜 10714363750686654464), (𝒜 11156761949709008896)), ((𝒜 10662485265785815040), (𝒜 11108337959533805568)), ((𝒜 10602944146861719552), (𝒜 11051444312473600000)), ((𝒜 10535869989234147328), (𝒜 10986239678998380544)), ((𝒜 10461405310336630784), (𝒜 10912900905107980288)), ((𝒜 10379704154019856384), (𝒜 10831620747089149952)), ((𝒜 10290930651804729344), (𝒜 10742605536496189440)), ((𝒜 10195257568381632512), (𝒜 10646072833353973760)), ((𝒜 10092864857494781952), (𝒜 10542249119861178368)), ((𝒜 9983938250290495488), (𝒜 10431367579741192192)), ((𝒜 9868667896329142272), (𝒜 10313666000016375808)), ((𝒜 9747247073199128576), (𝒜 10189384823508828160)), ((𝒜 9619870977735262208), (𝒜 10058765372519088128)), ((𝒜 9486735608219959296), (𝒜 9922048255644925952)), ((𝒜 9348036743875526656), (𝒜 9779471963310260224)), ((𝒜 9203969025237843968), (𝒜 9631271651584770048)), ((𝒜 9054725136116088832), (𝒜 9477678108791275520)), ((𝒜 8900495086031208448), (𝒜 9318916895925075968)), ((𝒜 8741465590213902336), (𝒜 9155207649342521344)), ((𝒜 8577819542514827264), (𝒜 8986763531693064192)), ((𝒜 8409735575942201344), (𝒜 8813790817236811776)), ((𝒜 8237387704619237376), (𝒜 8636488595877658624)), ((𝒜 8060945040517627904), (𝒜 8455048581936578560)), ((𝒜 7880571577920651264), (𝒜 8269655013001789440)), ((𝒜 7696426039005675520), (𝒜 8080484625819893760)), ((𝒜 7508661773566738432), (𝒜 7887706696762523648)), ((𝒜 7317426706434752512), (𝒜 7691483135879413760)), ((𝒜 7122863326421319680), (𝒜 7491968624421240832)), ((𝒜 6925108711014793216), (𝒜 7289310786923528192)), ((𝒜 6724294581459877888), (𝒜 7083650390352199680)), ((𝒜 6520547383456038912), (𝒜 6875121563348238336)), ((𝒜 6313988388961648640), (𝒜 6663852030068523008)), ((𝒜 6104733815144448000), (𝒜 6449963353556123648)), ((𝒜 5892894957156433920), (𝒜 6233571184865181696)), ((𝒜 5678578331277066240), (𝒜 6014785514350051328)), ((𝒜 5461885826143092736), (𝒜 5793710922434347008)), ((𝒜 5242914859414192128), (𝒜 5570446827662082048)), ((𝒜 5021758537911500800), (𝒜 5345087730302844928)), ((𝒜 4798505819568078848), (𝒜 5117723449950732288)), ((𝒜 4573241675765252096), (𝒜 4888439356412395520)), ((𝒜 4346047252628766720), (𝒜 4657316592676241408)), ((𝒜 4117000030513004544), (𝒜 4424432289828569088)), ((𝒜 3886173980750512128), (𝒜 4189859773312663552)), ((𝒜 3653639718878314496), (𝒜 3953668760430182400)), ((𝒜 3419464654089355264), (𝒜 3715925548967395328)), ((𝒜 3183713134204420096), (𝒜 3476693197147602944)), ((𝒜 2946446586147766272), (𝒜 3236031694708408320)), ((𝒜 2707723651406364672), (𝒜 2993998125657489408)), ((𝒜 2467600316640526336), (𝒜 2750646822639763456)), ((𝒜 2226130039194255360), (𝒜 2506029513335373824)), ((𝒜 1983363867505328128), (𝒜 2260195459073048576)), ((𝒜 1739350556431876096), (𝒜 2013191586145370112)), ((𝒜 1494136677713575936), (𝒜 1765062609859510272)), ((𝒜 1247766725299011584), (𝒜 1515851151927410688)), ((𝒜 1000283216109633536), (𝒜 1265597851363180544)), ((𝒜 751726785904771072), (𝒜 1014341469139369984)), ((𝒜 502136280818122752), (𝒜 762118987189321728)), ((𝒜 251548844280512512), (𝒜 508965701688492032)), ((𝒜 0), (𝒜 254915311235497984))], [(𝒜 263915836396273664), (𝒜 192703499102846976)], [(0, 8, 79), (8, 8, 86), (16, 8, 86), (24, 8, 77), (32, 8, 65), (40, 8, 49), (48, 8, 38), (56, 6, 30)], [28, 26], [([(𝒝 890957525642290841295565094672421355519), (𝒝 853677830684035101885995312453160796159), (𝒝 812632860021433310502016225281885339647), (𝒝 768189414862583836814730974169592233983), (𝒝 720753920361057900699770847567393325055), (𝒝 670763747479198756103758859195130052607), (𝒝 618677867653423696730969781719070146559), (𝒝 564967238917526129689945977524733345791), (𝒝 510105315123330820570292969702657359871), (𝒝 454559037832623030840137470859074863103), (𝒝 398780617939308376919792600798998822911), (𝒝 343200347212500563257895440246844162047), (𝒝 288220605451693092532275779271693172735), (𝒝 234211153394928398550342122265659834367), (𝒝 181505730588151536410766639878889275391), (𝒝 130399915566547681476369182155289395199), (𝒝 81150155735402703150152572184437981183), (𝒝 33973837681383576167046079547141259263), (𝒜 10949754745741650183346321386832396288), (𝒜 53477758351745942083805615538684559360), (𝒜 93501488948809028625571107604157956096), (𝒜 130943796881003850791493675430809960448), (𝒜 165756162751972545891428392240379068416), (𝒜 197915658758427432068709710046253023232), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 79), ([(𝒝 890957525642474966557156357518055702527), (𝒝 853702664708478299498091082388378484735), (𝒝 814290497043749054217827697530945667071), (𝒝 772924184432934570667493065966233845759), (𝒝 729829946523485419504508266020012556287), (𝒝 685252212890256392729950154410090823679), (𝒝 639448373155845000495026644066659991551), (𝒝 592683349565313526082340241570378285055), (𝒝 510105315123330820570292969702657359871), (𝒝 454559037832623030840137470859074863103), (𝒝 398780617939308376919792600798998822911), (𝒝 343200347212500563257895440246844162047), (𝒝 288220605451693092532275779271693172735), (𝒝 234211153394928398550342122265659834367), (𝒝 181505730588151536410766639878889275391), (𝒝 130399915566547681476369182155289395199), (𝒝 81150155735402703150152572184437981183), (𝒝 33973837681383576167046079547141259263), (𝒜 10949754745741650183346321386832396288), (𝒜 53477758351745942083805615538684559360), (𝒜 93501488948809028625571107604157956096), (𝒜 130943796881003850791493675430809960448), (𝒜 165756162751972545891428392240379068416), (𝒜 197915658758427432068709710046253023232), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 79), ([(𝒝 780326151343769784575839679910449774591), (𝒝 747697275763522854147259447514134216703), (𝒝 713178969082453636078840217637966839807), (𝒝 676949166217717324530309165342145904639), (𝒝 639205996823952792325701021075328991231), (𝒝 600163539332433734241233665523208683519), (𝒝 560047222955907983421553058383845654527), (𝒝 519089074193894393265176170218267869183), (𝒝 510105315123330820570292969702657359871), (𝒝 454559037832623030840137470859074863103), (𝒝 398780617939308376919792600798998822911), (𝒝 351452898407554170229710280687601319935), (𝒝 309683180242565531752653077045556805631), (𝒝 268361349825100786850885597976493817855), (𝒝 227654785098401847657642019887211610111), (𝒝 187712131285857754314495721611938758655), (𝒝 81150155735402703150152572184437981183), (𝒝 33973837681383576167046079547141259263), (𝒜 10949754745741650183346321386832396288), (𝒜 53477758351745942083805615538684559360), (𝒜 93501488948809028625571107604157956096), (𝒜 130943796881003850791493675430809960448), (𝒜 165756162751972545891428392240379068416), (𝒜 197915658758427432068709710046253023232), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 86), ([(𝒝 868693750414062493667801507930973405183), (𝒝 832369836047246070913447069411503505407), (𝒝 793942523010148253503012956396759023615), (𝒝 753609896360211984245902078119279329279), (𝒝 711592522834128189714170708418535358463), (𝒝 668128724055522652080776163999392727039), (𝒝 623469457842402079473764943536173613055), (𝒝 577873026405598930499374891238443450367), (𝒝 531599827822623365061685589360997564415), (𝒝 484907350865777483360960215661483655167), (𝒝 438045585518289420091259607424794886143), (𝒝 391252985544309624747117227315531087871), (𝒝 344753078980884570615975762511490187263), (𝒝 298751780962733851767166396806790643711), (𝒝 253435424054774100388571009741408436223), (𝒝 208969486725674598465877921313494925311), (𝒝 81150155735402703150152572184437981183), (𝒝 33973837681383576167046079547141259263), (𝒜 10949754745741650183346321386832396288), (𝒜 53477758351745942083805615538684559360), (𝒜 93501488948809028625571107604157956096), (𝒜 130943796881003850791493675430809960448), (𝒜 165756162751972545891428392240379068416), (𝒜 197915658758427432068709710046253023232), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 86), ([(𝒝 691197056459149413229282762987715690495), (𝒝 662295061161669159430834314184860106751), (𝒝 631719446169370558201182026748294856703), (𝒝 599627822618016751310168466078899896319), (𝒝 566195689731679399305473558467697442815), (𝒝 531612673836854104080951351277529333759), (𝒝 496078455551732221711783289083410776063), (𝒝 459798559237136177911359616041187540991), (𝒝 422980176880572333269092885442177531903), (𝒝 385828185610950225680084534019533832191), (𝒝 348541495965463425879673150109160308735), (𝒝 311309839411391207205696496845421805567), (𝒝 274311071402590548329610158594133590015), (𝒝 237709033263959587487087115484715286527), (𝒝 201651984978180910622143974426600800255), (𝒝 166271593465152418410072457692397436927), (𝒝 131682438520295124219408959289881001983), (𝒝 97981981872763010522533746046817796095), (𝒝 65250933911505428337320595192419450879), (𝒝 33553947089640286905972726266068991999), (𝒝 2940564169329553210198734169996001279), (𝒜 26553647682270301584548036589008191488), (𝒜 54905840280005439370435057412619632640), (𝒜 82104561187985609354164240132375314432), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 86), ([(𝒝 805685582635404922857575438463281397759), (𝒝 771996317464246981507673021027052421119), (𝒝 736356217511127694272029717352929034239), (𝒝 698949000311532051676888926203884339199), (𝒝 659979234437153029465102734762925096959), (𝒝 619667955547673952648116876959390105599), (𝒝 578247918967651109677344864597799075839), (𝒝 535958691710351681188185110281212395519), (𝒝 493041784638143344999966007506491146239), (𝒝 449736010326154458353424911547519467519), (𝒝 406273226463235863369787403025944412159), (𝒝 362874591265167962532504938051880878079), (𝒝 319747419814714151810102415009471528959), (𝒝 277082691792815990321560500001497415679), (𝒝 235053224675203272346923453646226063359), (𝒝 193812494432412077387974901638029639679), (𝒝 153494059632681882029943025380139991039), (𝒝 114211525375027920915001194883852533759), (𝒝 76058970759090039237202609001254092799), (𝒝 39111757143647677147620302148075519999), (𝒝 3427633456918660091370918386650316799), (𝒜 30951941858059145911882431350471393280), (𝒜 64000336087509246898217598895679078400), (𝒜 95704199836499176653806410512906321920), (𝒜 227421881426927600304520947832442585088), (𝒜 254293941495824629894345339488478167040), (𝒜 278567577386023670950892791092199030784), (𝒜 300292440965144344548039847965404168192), (𝒜 319529588646320079052225098697439969280), (𝒜 336349197542330193467229140348498345984), (𝒜 350285651156720221580799871630759165952), (𝒜 361623991011138357137160459984425713664), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 86), ([(𝒝 578596775122637778316759983566180319231), (𝒝 554403093859876146400152255391684624383), (𝒝 528808435915928575788618518026065543167), (𝒝 501944736596398266350641339512064573439), (𝒝 473958905214823924292182322060745244671), (𝒝 445009676794688960639182364221552721919), (𝒝 415264202744785350735496609719321100287), (𝒝 384894526234669076306970501111783358463), (𝒝 354074086393865011399800312913951981567), (𝒝 322974384598103406249208115584108068863), (𝒝 291761927626142386866079301192554381311), (𝒝 260595538514164199835922984930751021055), (𝒝 229624098961067837609859319453106307071), (𝒝 198984759525195537288446284719640805375), (𝒝 168801627719821919154297505793706033151), (𝒝 139184921108131525574827895394639282175), (𝒝 110230553727236185683692093963583356927), (𝒝 82020110186994120145989637442142994431), (𝒝 54621152654125505430276689422670888959), (𝒝 28087801296718760842657640652734463999), (𝒝 2461528054142997528376559558994165759), (𝒜 22227894018255738978800988695555997696), (𝒜 45961338846192441983267059459298426880), (𝒜 68729219666512558772979748541976018944), (𝒜 90530365315912923175291075871975145472), (𝒜 111370912912858665468413429852160393216), (𝒜 131263242275291474581308235393936654336), (𝒜 150224970862490794573292090263242539008), (𝒜 168278022192906063494938030177150566400), (𝒜 185447775702284619701188976142056423424), (𝒜 201762301859137253029899028662455369728), (𝒜 217251683055123060976193617506651340800), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 77), ([(𝒝 710593027690300426952585887708675571711), (𝒝 680880001350262601178476414315626758143), (𝒝 649446391169437871003464691065383026687), (𝒝 616454231075941289215847146022020055039), (𝒝 582083945051363914787840879923405258751), (𝒝 546530480606281934477669699647407390719), (𝒝 509999121680674124170199384212906180607), (𝒝 472701159940869437104736423853554663423), (𝒝 434849601475854331651914516986842841087), (𝒝 396655072557798022002271602594570829823), (𝒝 358322065436114821410904119305664724991), (𝒝 320045635712564327568096136806474448895), (𝒝 282008629717677654902643618929707057151), (𝒝 244379486396661797480829472211799638015), (𝒝 207310626117912749357320175909634834431), (𝒝 170937410562130079753884818493528866815), (𝒝 135377634796551846430207130620655566847), (𝒝 100731495464893868681140282436628774911), (𝒝 67081967804266362256787220811072143359), (𝒝 34495518507458803085305990216679423999), (𝒝 3023080576913589754536853923598172159), (𝒜 27298780754980187591919702548347355136), (𝒜 56446576150538039050703215425308590080), (𝒜 84408531802250754924638413651238191104), (𝒜 111183209367366873751337017711685271552), (𝒜 136778146035478416035328652149528723456), (𝒜 161208545853154038936240978858791141376), (𝒜 184496045380201628132358519880446640128), (𝒜 206667569584098419090054144885941862400), (𝒜 227754287753828005041093850326613622784), (𝒜 247790674120954396251990362727433371648), (𝒜 266813673823591562782976775597903052800), (𝒜 370798819860997891482507351270421954560), (𝒜 377899758697926269955683429198166228992), (𝒜 383017346111846257397952740954925432832), (𝒜 386242071856565038861970179094965387264), (𝒜 387663576558367537782173822433988968448), (𝒜 387369999601080676448054661269147353088), (𝒜 385447457688707153461810831088053911552), (𝒜 381979637438430059890235108060827746304), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 77), ([(𝒝 449011276992897509437916833510997360639), (𝒝 430236136539255686101052534023708999679), (𝒝 410373789319687389769497853270803087359), (𝒝 389526621732797736274594837748829388799), (𝒝 367808640529592523921730326328969789439), (𝒝 345343029624435390422997549153936998399), (𝒝 322259504340224460618756463471110389759), (𝒝 298691576176818791602783699227409121279), (𝒝 274773839947699661144157553262183055359), (𝒝 250639386701821423314738337497250529279), (𝒝 226417431506693421512863378135308042239), (𝒝 202231226577603174973525527232637829119), (𝒝 178196309305386191576465284466674237439), (𝒝 154419113306663448842221873991799275519), (𝒝 130995950340186175158173876807050199039), (𝒝 108012353079001238438258969859871211519), (𝒝 85542754161064490249765191250671042559), (𝒝 63650466089021045562782949495684464639), (𝒝 42387919460585527840501662135563059199), (𝒝 21797113413722888119143539964641279999), (𝒝 1910231619784474116936713796530995199), (𝒜 17249620991897754820216506200012881920), (𝒜 35667601920625878928978143040084377600), (𝒜 53336271503838105001954467564622970880), (𝒜 70254720877964962915260652120902205440), (𝒜 86427712660977319790440217584148152320), (𝒜 101864854023364086714052486953141534720), (𝒜 116579816727963480118370862840844124160), (𝒜 130589614189710405300833473190166528000), (𝒜 143913941735893639831483318360583700480), (𝒜 156574583029080516829581150830261698560), (𝒜 168594883054370527867549729702281216000), (𝒜 179999286104536416739525447437936230400), (𝒜 190812935743923164441754669671881113600), (𝒜 201061332743065033954556306877201776640), (𝒜 210770046351385903203407037457697341440), (𝒜 219964473947807326832742268864498237440), (𝒜 228669644023726188653933536379456716800), (𝒜 236910057529802560700200995300814356480), (𝒜 244709562834834578220073805914948239360), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 65), ([(𝒝 592397991714516266889652811248017866751), (𝒝 567627220758865364133977880149176090623), (𝒝 541422055751851995161871147155375259647), (𝒝 513917579040001527952480777340285091839), (𝒝 485264204151432990425577979541394030591), (𝒝 455624452401800791503365391042866053119), (𝒝 425169462247346119690875260679611219967), (𝒝 394075380587801627862361785506677653503), (𝒝 362519783580575852737423528753048322047), (𝒝 330678263408216549935452946202470907903), (𝒝 298721298520629113463176303050208837631), (𝒝 266811500345525739825331615580569993215), (𝒝 235101301843515506727272319392774356991), (𝒝 203731125012815125300643836473152372735), (𝒝 172828037691998331816907250786078031871), (𝒝 142504886453824456726062749268140097535), (𝒝 112859873164265248491766051035842347007), (𝒝 83976528463505451032746326046070013951), (𝒝 55924026072522735810838835529053634559), (𝒝 28757777082884345236967698154389503999), (𝒝 2520242660381533993047806335894159359), (𝒜 22758093965640936846450217131763040256), (𝒜 47057650508376475435331325481640263680), (𝒜 70368611532475315083047572523171446784), (𝒜 92689777938981851819951492151893819392), (𝒜 114027433234493381588545223832398462976), (𝒜 134394252531630249378329417853536567296), (𝒜 153808273517336083293210678969801637888), (𝒜 172291942649764768589529969422919270400), (𝒜 189871244738051102338164686979348824064), (𝒜 206574919813054663482680122187928567808), (𝒜 222433767819004386991544239567719628800), (𝒜 237480039059376913932502253569803550720), (𝒜 251746906413753945922606751717764628480), (𝒜 265268014037696210802706340744687255552), (𝒜 278077096433619318134678850956471304192), (𝒜 290207661348519518854094578569017556992), (𝒜 301692729841775222625079368712705802240), (𝒜 312564626967811182152874871998187044864), (𝒜 322854816804492653205959469340188213248), (𝒜 377047486501265222140018483753434218496), (𝒜 370728988965694724509420340866824798208), (𝒜 363099012175275933025134582288030367744), (𝒜 354229213429433524640677142905315393536), (𝒜 344187996379497483487436566836325384192), (𝒜 333040508174632340302229783648155992064), (𝒜 320848669592988243623636654333311844352), (𝒜 307671231454319065016957753394072649728), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 65), ([(𝒝 307283943254321087255690735507428343807), (𝒝 294435047270267569863365868127147524095), (𝒝 280842113888302665948626008413717921791), (𝒝 266575211941685292471961821864379023359), (𝒝 251712362731442214927208452130936455167), (𝒝 236337868013210096202573616150720020479), (𝒝 220540499356798025590578529759314051071), (𝒝 204411626271723107600208842363152367615), (𝒝 188043359640600794015626757506326331391), (𝒝 171526781234491357592326447529214345215), (𝒝 154950320270001695294539993009858019327), (𝒝 138398325244973607454211815902768267263), (𝒝 121949864964286602934970333512511520767), (𝒝 105677778002573251505022374330807353343), (𝒝 89647975971695596581975741214425612287), (𝒝 73918993742374357062534148032030572543), (𝒝 58541769800277582457723447390588895231), (𝒝 43559632490297595597484412999049412607), (𝒝 29008463051143653530843670311589642239), (𝒝 14917003880587107909738120521711615999), (𝒝 1307280094583787355125434247744061439), (𝒜 11804896290203196130191951507618791424), (𝒜 24409367706746224347406178968110366720), (𝒜 36501042771007507255673421175493492736), (𝒜 48079299495977325731801034312665530368), (𝒜 59147397211889216631433982874488930304), (𝒜 69711910651678887133875867749223235584), (𝒜 79782196179899808103238231499579850752), (𝒜 89369897043609006916508061502380441600), (𝒜 98488491874954681803192927087394553856), (𝒜 107152888472638551230664526155252498432), (𝒜 115379063137132682432069713364464435200), (𝒜 123183744487645876771135081210057850880), (𝒜 130584139694677588597142870432856145920), (𝒜 137597700385229862847364295426475819008), (𝒜 144241925050301950681970327467031789568), (𝒜 150534194560137480604125967716364320768), (𝒜 156491637334275596979360501012061224960), (𝒜 162131020766138415541520218195866157056), (𝒜 167468665650280479809534669702867976192), (𝒜 172520380554719459599348441698451587072), (𝒜 177301413324351470373696549780625293312), (𝒜 181826417152471236283631603981330939904), (𝒜 186109428918214040910235635128645713920), (𝒜 190163857748141935787742421855594610688), (𝒜 194002481998564879924531766545361141760), (𝒜 197637453092903694870806465665931673600), (𝒜 201080304853387942709219162701254623232), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 49), ([(𝒝 458114934416146585899873673834018111487), (𝒝 438959129922376335942861988251624800255), (𝒝 418694075657409191426220277911741530111), (𝒝 397424233893543115199694094631656488959), (𝒝 375265922856925566347242289786360168447), (𝒝 352344824003104296644434562829810401279), (𝒝 328793282619797288550506942842055688191), (𝒝 304747517138780590297736905263704702975), (𝒝 280344851269524653310616176977837555711), (𝒝 255721074468302007941674660043031576575), (𝒝 231008021624815340122703197773609566207), (𝒝 206331443880330484476053580310017736703), (𝒝 181809221134389604680607602047396610047), (𝒝 157549944934235207245747471826848579583), (𝒝 133651879749613606910820287046135840767), (𝒝 110202292419713618559585286050791030783), (𝒝 87277124696564122970918448610727165951), (𝒝 64940972737284460702857045903868428287), (𝒝 43247330164561115041342611432029552639), (𝒝 22239047644558206810002101660286975999), (𝒝 1948961369250991664709203421655203839), (𝒜 17599355281964610039951428488437694464), (𝒜 36390758878216801562034327869372497920), (𝒜 54417658918551131221334691372173623296), (𝒜 71679128112282809342150698183214235648), (𝒜 88180025638971834959415642730889478144), (𝒜 103930153453499893282212031078254772224), (𝒜 118943460512289479025095425537628700672), (𝒜 133237305175512072061078165371066777600), (𝒜 146831782091189943778899249785645039616), (𝒜 159749116583406736591055342233454641152), (𝒜 172013126954431880292397939988575027200), (𝒜 183648753102557977775891933623411015680), (𝒜 194681648375309018585890906602335109120), (𝒜 205137830568716993873730360971454578688), (𝒜 215043387346105947986492742912178126848), (𝒜 224424231015640858418866040129137410048), (𝒜 233305897518805439587850427170354626560), (𝒜 241713384560512456276557585519860514816), (𝒜 249671024032782657493906215265225408512), (𝒜 257202384173591413466993306147531784192), (𝒜 264330197265630079180850442698942840832), (𝒜 271076309053958115291169517625875103744), (𝒜 277461646450331355584543369884461957120), (𝒜 283506200480217954472204564470240903168), (𝒜 289229021783885301534196014995849871360), (𝒜 294648226337340920265985231326648729600), (𝒜 299781009364514523841817432383083773952), (𝒜 293563851587356916593626235351917920256), (𝒜 278579187488386151482636030672076013568), (𝒜 262767000569721497101521520362398941184), (𝒜 246174268578590447710847024906457055232), (𝒜 228845303344109586052972996362464395264), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 49), ([(𝒝 156826707485051328022739758419760119807), (𝒝 150269091650470372661069656844293636095), (𝒝 143331745804212190140684470456829345791), (𝒝 136050430566571282234790116989452943359), (𝒝 128464965212268426675973058656278151167), (𝒝 120618374334882094781673159749250580479), (𝒝 112555963760886651446360828640149635071), (𝒝 104324365212038648498952807972775919615), (𝒝 95970588780343341478800980096048955391), (𝒝 87541119336165296509704919391945097215), (𝒝 79081087981178981113363610832971235327), (𝒝 70633543164508505154246361047592075263), (𝒝 62238838769284587546095239226896416767), (𝒝 53934148992494396983425492631204921343), (𝒝 45753112757681692583941820832743948287), (𝒝 37725604164192419881137313966450540543), (𝒝 29877620388797325564454136221355999231), (𝒝 22231274665264097484008957699694788607), (𝒝 14804879491368126075864376634758922239), (𝒝 7613103956421299328840479713263615999), (𝒝 667188889933769330001231891335741439), (𝒜 6024795821703028618185442547334119424), (𝒜 12457666120460778775595185689298206720), (𝒜 18628823546469654116763630749389684736), (𝒜 24537950659860198166193884176861626368), (𝒜 30186710905925772768297639541739618304), (𝒜 35578459792630707533862657590070083584), (𝒜 40717972472986288366576854469288394752), (𝒜 45611191242841268307363604905695641600), (𝒜 50264995112790270633647619200155385856), (𝒜 54686992488796458386331168772490002432), (𝒜 58885337101817236357943915441238835200), (𝒜 62868566639320108141064342119257210880), (𝒜 66645463024193670305217112044386385920), (𝒜 70224932941160862528669709082461995008), (𝒜 73615906992648568290634941952130285568), (𝒜 76827255751667096777050346992349216768), (𝒜 79867720949438386338593409139170344960), (𝒜 82745860062398231641071195871097389056), (𝒜 85470002638932474099025648029576200192), (𝒜 88048216805367560738357939461079171072), (𝒜 90488284515052487141607082459830157312), (𝒜 92797684232479137574687199934392827904), (𝒜 94983579877489331440816969838671953920), (𝒜 97052814987518529310233438398277746688), (𝒜 99011911177480736361175582003439861760), (𝒜 100867070098220972414398858268350873600), (𝒜 102624178199079296436368247266037727232), (𝒜 104288813700934605141826065545484566528), (𝒜 105866255272412615812864346912066633728), (𝒜 107361491981470467839671712011207573504), (𝒜 108779234163516848840433914586947649536), (𝒜 110123924907055583790961875822598684672), (𝒜 111399751910349086885134542052196876288), (𝒜 112610659508384921687387506239824986112), (𝒜 113760360707562236455923516366739472384), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 38), ([(𝒝 312620827848727564975563976680564326399), (𝒝 299548773198112441655543048780434636799), (𝒝 285719758763585147106058501654944153599), (𝒝 271205070328671531220195277996556287999), (𝒝 256084084262532006399154546314471014399), (𝒝 240442566467403848379501317072093183999), (𝒝 224370830291095732007026509173332377599), (𝒝 207961832141947316698081924106472652799), (𝒝 191309282677509253931185098943207833599), (𝒝 174505845570244326506229889208470732799), (𝒝 157641485868794150453117160639587942399), (𝒝 140802017029416269494615956008416051199), (𝒝 124067881118092580565870229601019494399), (𝒝 107513181764384063273668832002257715199), (𝒝 91204975328108718842453944414135910399), (𝒝 75202813309253594052572904407905075199), (𝒝 59558518889304375758343202705873305599), (𝒝 44316172936613962097808009316427366399), (𝒝 29512279872567761756132239780872191999), (𝒝 15176081290756627027648936987852799999), (𝒝 1329984837706613538246121123479551999), (𝒜 12009922847993783452844765310300979200), (𝒜 24833307783450850587761159046168576000), (𝒜 37134990157848790099031502082591948800), (𝒜 48914337181553915806370216221763174400), (𝒜 60174664792604022822918715545432883200), (𝒜 70922661913405785484015055842521907200), (𝒜 81167847409153991086493902518720921600), (𝒜 90922066745951639381500948151009280000), (𝒜 100199032651824193020074410256420044800), (𝒜 109013911843008680363695150565267865600), (𝒜 117382958095171485638380023353180160000), (𝒜 125323190568931402637791959139221504000), (𝒜 132852115287640980801023967479463936000), (𝒜 139987486976857653810068031386576486400), (𝒜 146747108040066467673722008428242534400), (𝒜 153148661217168339909768417131259494400), (𝒜 159209572412814708348833264270573568000), (𝒜 164946900235265324350574122442214604800), (𝒜 170377248937416563916213794167691673600), (𝒜 175516701649315663444280379449121177600), (𝒜 180380771039290975557618248187484569600), (𝒜 184984364796204826356563697596576563200), (𝒜 189341763590661774597936766921998336000), (𝒜 193466609437933303115541237413078630400), (𝒜 197371902627868137096173376145195008000), (𝒜 201070005628902232575586618709114880000), (𝒜 204572652581828886766638931834935705600), (𝒜 207890963199974032834003548842124902400), (𝒜 211035460064485834845199134183810662400), (𝒜 214016088461980114566688154429109043200), (𝒜 216842238049222123290776717574851788800), (𝒜 219522765748789307384617725211548057600), (𝒜 210821871524718075208762651748956372992), (𝒜 192143316453044995280778220128541081600), (𝒜 172846679565447796896232107462994427904), (𝒜 152966820194065567745201302845538697216), (𝒜 132536532789837232591856369248713572352), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 38), ([(𝒝 39704454094217674641379627338534223871), (𝒝 38044235875988151942803709811243352063), (𝒝 36287879869376683270352985085892886527), (𝒝 34444439735775727142672328277874442239), (𝒝 32523996682592936764879708039636058111), (𝒝 30537443420821569573923775437938360319), (𝒝 28496250210446669749246007416662786047), (𝒝 26412222993743686941772251464145567743), (𝒝 24297263506519741459874696958132092927), (𝒝 22163140512087303551431563491508486143), (𝒝 20021280034644618722753102237298327551), (𝒝 17882580824790263476032469774343602175), (𝒝 15757259438913013479974700138482368511), (𝒝 13654727419354323135627362345624272895), (𝒝 11583501268928289923400037323025416191), (𝒝 9551144334625414518610885389840285695), (𝒝 7564238427211390407169135939040575487), (𝒝 5628382043836886626063785143222403071), (𝒝 3748211433894199819852841794834268159), (𝒝 1927440430266312325322777762463743999), (𝒝 168914919386880878614044054871080959), (𝒜 1525322012850673998694934647318511616), (𝒜 3153957897433211527871459595103764480), (𝒜 4716334871728328690827628167324237824), (𝒜 6212372568195785503435074625351974912), (𝒜 7642492128032433422298158199038017536), (𝒜 9007543078809621901010426130182701056), (𝒜 10308734365397583189884913459992199168), (𝒜 11547570422956148497361153728865894400), (𝒜 12725792838519489865603528633985531904), (𝒜 13845327863107851240396774309560844288), (𝒜 14908239809883745064687869987966156800), (𝒜 15916690199837826490850217505503313920), (𝒜 16872902388033661322420357317294817280), (𝒜 17779131315994824787839970630195740672), (𝒜 18637637980587081622736504532303347712), (𝒜 19450668180785142809120482292517568512), (𝒜 20220435096165188155006378299768176640), (𝒜 20949105257771298564499557228377800704), (𝒜 21638787491177987418979736652116656128), (𝒜 22291524436675878047283892661463810048), (𝒜 22909286282981315146674048776911454208), (𝒜 23493966383304826068556251631699623936), (𝒜 24047378456311143261806245396642529280), (𝒜 24571255108150747852378231606232481792), (𝒜 25067247442542679314177837613543587840), (𝒜 25536925556603896674037930448545382400), (𝒜 25981779746606943861442830734865727488), (𝒜 26403222273373751813155056758242148352), (𝒜 26802589558866430246108380491679793152), (𝒜 27181144705670334750817279460650254336), (𝒜 27540080248520152863817478334289281024), (𝒜 27880521062166911800462973348974952448), (𝒜 28203527363177590806376725423631368192), (𝒜 28510097754851062696190095549853073408), (𝒜 28801172274088507524257854274987360256), (𝒜 29077635407177610018347896344636555264), (𝒜 29340319049099251958312641900377538560), (𝒜 29590005386003231090893042299137163264), (𝒜 29827429686464047953869498525033693184), (𝒜 30053282990211150259942362742177923072), (𝒜 30268214687324493401533067620585046016), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 30), ([(𝒝 159185217177976199655843933148604792831), (𝒝 152528981658289561397856808945355587583), (𝒝 145487305384619124359997270360292589567), (𝒝 138096486779595115738645188457204285439), (𝒝 130396943958192631201744123747759030271), (𝒝 122432348558888401186614979459987537919), (𝒝 114248687760412406533616995845367922687), (𝒝 105893294576855421458492962779288305663), (𝒝 97413886082849817189141942970475347967), (𝒝 88857646232603003618109826884974936063), (𝒝 80270384852366776752970016771027238911), (𝒝 71695797794925967156167504774725369855), (𝒝 63174845823617077759934369785731612671), (𝒝 54745262196478337666632511212461490175), (𝒝 46441191731288676856036473725886922751), (𝒝 38292957802610008328000446542932606975), (𝒝 30326948557567463925834871381665251327), (𝒝 22565609789841640317834658844384428031), (𝒝 15027529398025795906644247592262696959), (𝒝 7727597079196167532507156042481663999), (𝒝 677222713184637315057777767098613759), (𝒜 6115402450964401770920125310221418496), (𝒜 12645016392410658014230833848521850880), (𝒜 18908981573164971637966914542993670144), (𝒜 24906975779394184191521274754416771072), (𝒜 30640687472869468979638624712461910016), (𝒜 36113522624886213636825288860957147136), (𝒜 41330328201763800142856103231548817408), (𝒜 46297135865266916789515725471901286400), (𝒜 51020928079116413446542593808477978624), (𝒜 55509427671745321929516670104662704128), (𝒜 59770910997698603849735886152191180800), (𝒜 63814044142335742963942165950517739520), (𝒜 67647741099482661667250086715515207680), (𝒜 71281042501087155336941900597016133632), (𝒜 74723013256498220643811972607348047872), (𝒜 77982657342868625137830399941302812672), (𝒜 81068847957916993334127018202984611840), (𝒜 83990271273576490598132933324307431424), (𝒜 86755382105930793333883282466084487168), (𝒜 89372369917489769248112502864177266688), (𝒜 91849133694043493799549435472037019648), (𝒜 94193264368369866789871995061499068416), (𝒜 96412033598174093413355065519563079680), (𝒜 98512387840538639942278345264151396352), (𝒜 100500946788646416554725437049185239040), (𝒜 102384005359686324640068610958976614400), (𝒜 104167538529041264200844776073569763328), (𝒜 105857208408199219742862946046639603712), (𝒜 107458373051442338779215675546258112512), (𝒜 108976096557092959789309865936673570816), (𝒜 110415160099078900660809632804549689344), (𝒜 111780073585309117304461908153716441088), (𝒜 113075087692648975774021864323916234752), (𝒜 114304206074759813347532677603129294848), (𝒜 115471197577774473629518579610299662336), (𝒜 116579608331340323820548460950568566784), (𝒜 117632773613229643382477573091345039360), (𝒜 111586660850432853717829487559503249408), (𝒜 90146207022021754944293415969995358208), (𝒜 68242438992972967113211549917191864320), (𝒜 45900990928805137072469576904899297280), (𝒜 23145960294571850283680227051482120192), (𝒜 0)], 30), ([(𝒝 1458603831750746733372852710195725336575), (𝒝 1397613176926338832509754345639968243711), (𝒝 1333090753445014158805899893345693466623), (𝒝 1265369161401640582475434570469521489919), (𝒝 1194818749365136431831448896153107562495), (𝒝 1121839677729477067877380145405294018559), (𝒝 1046853324033959756636672539530083958783), (𝒝 970293397620099077432290411339843633151), (𝒝 892597126951269847080554675984949837823), (𝒝 814196855542932631128302778562067300351), (𝒝 735512335865117354874941784659398230015), (𝒝 656943950185935710383687569043470942207), (𝒝 578867019326084637779629937758039965695), (𝒝 501627290684315780095687971190465363967), (𝒝 425537631013771770257795096216795611135), (𝒝 350875891430980398260944826375358906367), (𝒝 277883864818420734884424410862194786303), (𝒝 206767220529375759584432234976746930175), (𝒝 137696278274387489376345560697830113279), (𝒝 70807471383095604684558091159601151999), (𝒝 6205347845179271331146965293130055679), (𝒜 56035036455060281415207286328134729728), (𝒜 115865465961577918077915753235706019840), (𝒜 173261773084659102825893308306703777792), (𝒜 228221005399826112011096021012259536896), (𝒜 280758634172896578169908287623384793088), (𝒜 330905868098184942908642215230856757248), (𝒜 378707119614051691751441267357063839744), (𝒜 424217656446468907102492921624212275200), (𝒜 467501458458132666472490327930340114432), (𝒜 508629289425630211334603843924031176704), (𝒜 547676985049450688016753257521505894400), (𝒜 584723952108286929147625076493238927360), (𝒜 619851868950048314418009657231791882240), (𝒜 653143574299550347473471131449322110976), (𝒜 684682129333862861365624818993563959296), (𝒜 714550036912289301223512468695281565696), (𝒜 742828601570650964006640487582788485120), (𝒜 769597414139613963136893134328752504832), (𝒜 794933945551184568159914029212105703424), (𝒜 818913235319763898854157637677727350784), (𝒜 841607661340388949898357561332349272064), (𝒜 863086778838304210020336984805540364288), (𝒜 883417217541948178835466901803751178240), (𝒜 902662627387522213809529948172175015936), (𝒜 920883664194786335687585241036981534720), (𝒜 938138007882108966539053743671030579200), (𝒜 954480406761818445447552571796885602304), (𝒜 969962742394643746632682215277032636416), (𝒜 984634110284835940267539757413292834816), (𝒜 998540912437231109728745888329643327488), (𝒜 1011726958438768379365600491310407483392), (𝒜 1024233572283430754533760014532932009984), (𝒜 1036099702647943821136912359081572827136), (𝒜 1047362034751418725434095828695110385664), (𝒜 1058055102286795676125570135458314190848), (𝒜 1068211398210287760197924101899065229312), (𝒜 1077861483456037252926886022354546196480), (𝒜 1087034092828268638309466997567428493312), (𝒜 1095756237542337943150579865130129948672), (𝒜 1104053303999349501623888643548487090176), (𝒜 1111949148536848622135529392745824124928), (𝒝 9736775782002121597761922133338882047), (𝒝 9736775782002121597761922133338882047)], 28), ([(𝒝 1458603831750746733372852710195725336575), (𝒝 1397613176926338832509754345639968243711), (𝒝 1333090753445014158805899893345693466623), (𝒝 1265369161401640582475434570469521489919), (𝒝 1194818749365136431831448896153107562495), (𝒝 1121839677729477067877380145405294018559), (𝒝 1046853324033959756636672539530083958783), (𝒝 970293397620099077432290411339843633151), (𝒝 892597126951269847080554675984949837823), (𝒝 814196855542932631128302778562067300351), (𝒝 735512335865117354874941784659398230015), (𝒝 656943950185935710383687569043470942207), (𝒝 578867019326084637779629937758039965695), (𝒝 501627290684315780095687971190465363967), (𝒝 425537631013771770257795096216795611135), (𝒝 350875891430980398260944826375358906367), (𝒝 277883864818420734884424410862194786303), (𝒝 206767220529375759584432234976746930175), (𝒝 137696278274387489376345560697830113279), (𝒝 70807471383095604684558091159601151999), (𝒝 6205347845179271331146965293130055679), (𝒜 56035036455060281415207286328134729728), (𝒜 115865465961577918077915753235706019840), (𝒜 173261773084659102825893308306703777792), (𝒜 228221005399826112011096021012259536896), (𝒜 280758634172896578169908287623384793088), (𝒜 330905868098184942908642215230856757248), (𝒜 378707119614051691751441267357063839744), (𝒜 424217656446468907102492921624212275200), (𝒜 467501458458132666472490327930340114432), (𝒜 508629289425630211334603843924031176704), (𝒜 547676985049450688016753257521505894400), (𝒜 584723952108286929147625076493238927360), (𝒜 619851868950048314418009657231791882240), (𝒜 653143574299550347473471131449322110976), (𝒜 684682129333862861365624818993563959296), (𝒜 714550036912289301223512468695281565696), (𝒜 742828601570650964006640487582788485120), (𝒜 769597414139613963136893134328752504832), (𝒜 794933945551184568159914029212105703424), (𝒜 818913235319763898854157637677727350784), (𝒜 841607661340388949898357561332349272064), (𝒜 863086778838304210020336984805540364288), (𝒜 883417217541948178835466901803751178240), (𝒜 902662627387522213809529948172175015936), (𝒜 920883664194786335687585241036981534720), (𝒜 938138007882108966539053743671030579200), (𝒜 954480406761818445447552571796885602304), (𝒜 969962742394643746632682215277032636416), (𝒜 984634110284835940267539757413292834816), (𝒜 998540912437231109728745888329643327488), (𝒜 1011726958438768379365600491310407483392), (𝒜 1024233572283430754533760014532932009984), (𝒜 1036099702647943821136912359081572827136), (𝒜 1047362034751418725434095828695110385664), (𝒜 1058055102286795676125570135458314190848), (𝒜 1068211398210287760197924101899065229312), (𝒜 1077861483456037252926886022354546196480), (𝒜 1087034092828268638309466997567428493312), (𝒜 1095756237542337943150579865130129948672), (𝒜 1104053303999349501623888643548487090176), (𝒜 1111949148536848622135529392745824124928), (𝒜 1119466187976088850794322351147045617664), (𝒝 7109504260117072702302505740043026431)], 26)]⟩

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
  simp only [𝓦, 𝓣, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact lf_pre0
  · exact lf_pre1
  · exact lf_pre2

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1, hd2], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 101 := by
    have h1 := 𝒦.1 lf_gm cl hcl
    have h2 := 𝒦.1 h1 (v, G) hv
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

theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (49 / 100 : ℝ) ≤ a → a ≤ 111 / 200 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 9038904596117680291 ≤ (49 / 100 : ℝ) := by norm_num [vz, D]
  have hq : (111 / 200 : ℝ) ≤ vz 10237942960908801147 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1, hd2], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := 𝒦.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1, hd2] lf_prec lf_cen hA 9038904596117680291 10237942960908801147 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem resultH1 : OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

namespace WDG234HQ
open WDJ234
set_option maxRecDepth 100000 in
def hd0_b : BCell2 := ⟨⟨(𝒜 10237942960908801146), (𝒜 10637622415839174766)⟩, [(𝒝 37797510958494515199), (𝒝 36214319470237188095), (𝒝 34546651599678210047), (𝒝 32802358509621477375), (𝒝 30990128634499432447), (𝒝 29119316975673147391), (𝒝 27199760574856560639), (𝒝 25241587448570445823), (𝒝 23255026230309683199), (𝒝 21250223298553315327), (𝒝 19237073331647676415), (𝒝 17225068121719570431), (𝒝 15223167202543796223), (𝒝 13239692512819412991), (𝒝 11282248021628157951), (𝒝 9357664070876004351), (𝒝 7471965197230407679), (𝒝 5630359418290831359), (𝒝 3837246416514711551), (𝒝 2096241722752237567), (𝒝 410213867210145791), (𝒜 1218668501535817728), (𝒜 2788882365500358656), (𝒜 4299491532089589760), (𝒜 5750085534735138816), (𝒜 7140718151611711488), (𝒜 8471847100873703424), (𝒜 9744276130772287488), (𝒜 10959100409515343872), (𝒜 12117655840660389888), (𝒜 13221472690537234432), (𝒜 14272233714766315520), (𝒜 15271736810095509504), (𝒜 16221862093542916096), (𝒜 17124543217702797312), (𝒜 17981742666110468096), (𝒜 18795430730199465984), (𝒜 19567567846449872896), (𝒜 20300089963149524992), (𝒜 20994896609662730240), (𝒜 21653841351872086016), (𝒜 22278724334605303808), (𝒜 22871286632612364288), (𝒜 23433206154693443584), (𝒜 23966094869686910976), (𝒜 24471497146347028480), (𝒜 24950889023031738368), (𝒜 25405678244646092800), (𝒜 25837204924838969344), (𝒜 26246742710643851264), (𝒜 26635500343431004160), (𝒜 27004623525590859776), (𝒜 27355197016343838720), (𝒜 27688246891648122880), (𝒜 28004742914266628096), (𝒜 28305600969114124288), (𝒜 28591685526706192384), (𝒜 28863812105316335616), (𝒜 29122749707094851584), (𝒜 29369223209493200896), (𝒜 29603915697196367872), (𝒜 29827470722936602624), (𝒜 30040494489353584640), (𝒜 30243557945894764544)], [(𝒝 45302713850294960127), (𝒝 43404635133202923519), (𝒝 41324857494243115007), (𝒝 39080854607739486207), (𝒝 36691872448839155711), (𝒝 34178552653989019647), (𝒝 31562527595177181183), (𝒝 28866003113743482879), (𝒝 26111344679678115839), (𝒝 23320681621441478655), (𝒝 20515542162946916351), (𝒝 17716529518367211519), (𝒝 14943046469890867199), (𝒝 12213072924487188479), (𝒝 9542998130270666751), (𝒝 6947506702178582527), (𝒝 4439515484659908607), (𝒝 2030156636466708479), (𝒜 271198821248139264), (𝒜 2456883417304793088), (𝒜 4520848263779188736), (𝒜 6458557251882844160), (𝒜 8266866555195752448), (𝒜 9943894992990765056), (𝒜 11488890092299223040), (𝒜 12902093916655845376), (𝒜 14184611954236063744), (𝒜 15338287617603010560), (𝒜 16365584229733498880), (𝒜 17269475772314157056), (𝒜 18041002515226427392), (𝒜 18662255411230408704), (𝒜 19171425536517865472), (𝒜 19572700606139203584), (𝒜 19870367389354819584), (𝒜 20068760017623318528), (𝒜 20172216193433731072), (𝒜 20185040577336705024), (𝒜 20111474621956489216), (𝒜 19955672133845123072), (𝒜 19721679874440560640), (𝒜 19413422552578523136), (𝒜 19034691608923602944), (𝒜 18589137245214605312), (𝒜 18080263204620992512), (𝒜 17511423861634105344), (𝒜 16885823231439667200), (𝒜 16206515555778166784), (𝒜 15476407166910332928), (𝒜 14698259371721228288), (𝒜 13874692134554042368), (𝒜 13008188370063458304), (𝒜 12101098686654709760), (𝒜 11155646446273822720), (𝒜 10173933029030887424), (𝒜 9157943210465558528), (𝒜 8109550575923757056), (𝒜 7030522910926176256), (𝒜 5922527518891442176), (𝒜 4787136427743772672), (𝒜 3625831455877234688), (𝒜 2440009115297120256), (𝒜 1230985335916199936), (𝒜 0)], [((𝒜 10652636438664839168), (𝒜 11054796295439908864)), ((𝒜 10640932607065325568), (𝒜 11050512120792743936)), ((𝒜 10621454742305374208), (𝒜 11037671556573560832)), ((𝒜 10594245299264290816), (𝒜 11016310311039795200)), ((𝒜 10559363069367025664), (𝒜 10986487333657772032)), ((𝒜 10516882554626244608), (𝒜 10948283988287946752)), ((𝒜 10466893189682823168), (𝒜 10901802933641281536)), ((𝒜 10409498430417141760), (𝒜 10847166746087915520)), ((𝒜 10344814729951707136), (𝒜 10784516327264485376)), ((𝒜 10272970424576901120), (𝒜 10714009142047014912)), ((𝒜 10194104552853078016), (𝒜 10635817335962730496)), ((𝒜 10108365631226118144), (𝒜 10550125779822313472)), ((𝒜 10015910408403025920), (𝒜 10457130088045477888)), ((𝒜 9916902619559755776), (𝒜 10357034652975235072)), ((𝒜 9811511759624732672), (𝒜 10250050732745031680)), ((𝒜 9699911892180402176), (𝒜 10136394624223150080)), ((𝒜 9582280508511879168), (𝒜 10016285946535739392)), ((𝒜 9458797448546746368), (𝒜 9889946054311280640)), ((𝒜 9329643892292714496), (𝒜 9757596593430724608)), ((𝒜 9195001429037678592), (𝒜 9619458207218925568)), ((𝒜 9055051207818608640), (𝒜 9475749395375849472)), ((𝒜 8909973171759742976), (𝒜 9326685524255047680)), ((𝒜 8759945376145866752), (𝒜 9172477983590449152)), ((𝒜 8605143389257596928), (𝒜 9013333482155278336)), ((𝒜 8445739772965552128), (𝒜 8849453473075298304)), ((𝒜 8281903639694409728), (𝒜 8681033698142846976)), ((𝒜 8113800281243779072), (𝒜 8508263839756713984)), ((𝒜 7941590864415948800), (𝒜 8331327269196791808)), ((𝒜 7765432188383789056), (𝒜 8150400879556558848)), ((𝒜 7585476497993891840), (𝒜 7965654992629530624)), ((𝒜 7401871347904675840), (𝒜 7777253329213587456)), ((𝒜 7214759511838425088), (𝒜 7585353033135947776)), ((𝒜 7024278931863764992), (𝒜 7390104740559847424)), ((𝒜 6830562702943846400), (𝒜 7191652686133985280)), ((𝒜 6633739087733850112), (𝒜 6990134839307403264)), ((𝒜 6433931557601280000), (𝒜 6785683064350572544)), ((𝒜 6231258855876067328), (𝒜 6578423298747531264)), ((𝒜 6025835079488503808), (𝒜 6368475745076903936)), ((𝒜 5817769776109322240), (𝒜 6155955072640483328)), ((𝒜 5607168053470035968), (𝒜 5940970624997392384)), ((𝒜 5394130698648944640), (𝒜 5723626631021461504)), ((𝒜 5178754304739115008), (𝒜 5504022416629694464)), ((𝒜 4961131403086397440), (𝒜 5282252615504101376)), ((𝒜 4741350599201652736), (𝒜 5058407377196285952)), ((𝒜 4519496711055343616), (𝒜 4832572571155169280)), ((𝒜 4295650908210987008), (𝒜 4604829985922875392)), ((𝒜 4069890850992160768), (𝒜 4375257522576031744)), ((𝒜 3842290828475105280), (𝒜 4143929381892390912)), ((𝒜 3612921894853935104), (𝒜 3910916244856897536)), ((𝒜 3381852003205382144), (𝒜 3676285446305873920)), ((𝒜 3149146136619515904), (𝒜 3440101141357002752)), ((𝒜 2914866435706585088), (𝒜 3202424464809656320)), ((𝒜 2679072322714861568), (𝒜 2963313683498795008)), ((𝒜 2441820621689061376), (𝒜 2722824341468217344)), ((𝒜 2203165674736451584), (𝒜 2481009398416146432)), ((𝒜 1963159453947658240), (𝒜 2237919361278935040)), ((𝒜 1721851669425160192), (𝒜 1993602409489760256)), ((𝒜 1479289872882597888), (𝒜 1748104513694203904)), ((𝒜 1235519557183995904), (𝒜 1501469548593807360)), ((𝒜 990584251705458688), (𝒜 1253739399867269120)), ((𝒜 744525613670334464), (𝒜 1004954065521606656)), ((𝒜 497383515407515648), (𝒜 755151751891386368)), ((𝒜 249196127818088448), (𝒜 504368964621565952)), ((𝒜 0), (𝒜 252640594717835264))], [(𝒜 276941601517862912), (𝒜 202355122817204224)], [(0, 8, 74), (8, 8, 81), (16, 8, 81), (24, 8, 73), (32, 8, 63), (40, 8, 47), (48, 8, 37), (56, 6, 30)], [28, 26], [([(𝒝 835687568240888178864617692379477966847), (𝒝 800674195914936423949486806599540408319), (𝒝 762309070078820932810891260534800252927), (𝒝 720914523130822990677071843729896112127), (𝒝 676845580648930468750799795235525230591), (𝒝 630483013617941815267003544041494151167), (𝒝 582225868867628852851001685147431993343), (𝒝 532483771870129056815834690326972334079), (𝒝 481669292726439713732726025774107197439), (𝒝 430190645495192853444639307317794308095), (𝒝 378444955813279465524717901515778424831), (𝒝 326812285899640695893766477575429816319), (𝒝 275650553911625790249104265765401395199), (𝒝 225291430591566626287769609597280583679), (𝒝 176037244204991753538032691007279071231), (𝒝 128158878085470158043627000497331765247), (𝒝 81894605956791956921743141747218710527), (𝒝 37449779902444371237396916572184903679), (𝒜 5002735248656128992344494623764250624), (𝒜 45321499617962463129627585724136030208), (𝒜 83394930918008865587811679362797797376), (𝒜 119139352710883703333964654796404162560), (𝒜 152496771635204942348414740049814355968), (𝒜 183432486031542478602114419106561130496), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 74), ([(𝒝 835687568241629051037120114663725465599), (𝒝 800683849442910859747128055091731365887), (𝒝 763812392247951755782160792615538130943), (𝒝 725246782667710556434238878204955721727), (𝒝 685179118447741134577139393393688838143), (𝒝 643816234856823921142589605089038565375), (𝒝 601375624879553584990143930708179025919), (𝒝 558081214834958131203421410652818767871), (𝒝 481669292726439713732726025774107197439), (𝒝 430190645495192853444639307317794308095), (𝒝 378444955813279465524717901515778424831), (𝒝 326812285899640695893766477575429816319), (𝒝 275650553911625790249104265765401395199), (𝒝 225291430591566626287769609597280583679), (𝒝 176037244204991753538032691007279071231), (𝒝 128158878085470158043627000497331765247), (𝒝 81894605956791956921743141747218710527), (𝒝 37449779902444371237396916572184903679), (𝒜 5002735248656128992344494623764250624), (𝒜 45321499617962463129627585724136030208), (𝒜 83394930918008865587811679362797797376), (𝒜 119139352710883703333964654796404162560), (𝒜 152496771635204942348414740049814355968), (𝒜 183432486031542478602114419106561130496), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 74), ([(𝒝 733265052082240039259102029252290150399), (𝒝 702551416193147965815642387201279393791), (𝒝 670198953373463568279929841616888528895), (𝒝 636359974798084763342278373693930340351), (𝒝 601203034563962905819578955800768413695), (𝒝 564909618049005250477549521036571049983), (𝒝 527670562129021609481076530614663905279), (𝒝 489682348539800086298751471047879426047), (𝒝 481669292726439713732726025774107197439), (𝒝 430190645495192853444639307317794308095), (𝒝 378444955813279465524717901515778424831), (𝒝 334163286234970408986789641423436120063), (𝒝 295326761169210468265906058764220366847), (𝒝 256847701707817711736887261725598941183), (𝒝 218873623511039569227865159882825007103), (𝒝 181537034008238856864143206790572539903), (𝒝 81894605956791956921743141747218710527), (𝒝 37449779902444371237396916572184903679), (𝒜 5002735248656128992344494623764250624), (𝒜 45321499617962463129627585724136030208), (𝒜 83394930918008865587811679362797797376), (𝒜 119139352710883703333964654796404162560), (𝒜 152496771635204942348414740049814355968), (𝒜 183432486031542478602114419106561130496), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 81), ([(𝒝 815255748123684814824142425293219430399), (𝒝 781107839215090206971103693789506568191), (𝒝 745137856458094816693346693119104516095), (𝒝 707515141839591906950874308026933706751), (𝒝 668427096485571561063747054917591760895), (𝒝 628075498725873906727351128850153078783), (𝒝 586672524034450845615792965733874401279), (𝒝 544436623930364553091538006948496539647), (𝒝 501588420143477310186021851115185766399), (𝒝 458346760242528795867994388233145286655), (𝒝 414925062867877153386450504856824184831), (𝒝 371528056793855418516258115232532004863), (𝒝 328348990497021582823529226697544040447), (𝒝 285567360144924642534314695298576809983), (𝒝 243347175994992616332808923584244219903), (𝒝 201835761914837038853868771528832712703), (𝒝 81894605956791956921743141747218710527), (𝒝 37449779902444371237396916572184903679), (𝒜 5002735248656128992344494623764250624), (𝒜 45321499617962463129627585724136030208), (𝒜 83394930918008865587811679362797797376), (𝒜 119139352710883703333964654796404162560), (𝒜 152496771635204942348414740049814355968), (𝒜 183432486031542478602114419106561130496), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 81), ([(𝒝 650506003109761307149989070840738611199), (𝒝 623258823571548437702775168857775538175), (𝒝 594557781267912670093327930737807065087), (𝒝 564537996962253871435465236557758201855), (𝒝 533349001102810700777462349776696639487), (𝒝 501151795945820609406966089976540823551), (𝒝 468115679800232694361984346043019427839), (𝒝 434414958734867009535542724743705657343), (𝒝 400225670465522770257303119361946419199), (𝒝 365722437075587653799585854929416224767), (𝒝 331075548816983236364593560894199300095), (𝒝 296448362154253866895180730937525665791), (𝒝 261995073233065626331444797657520799743), (𝒝 227858905004982547155872782587004977151), (𝒝 194170723958556289696412140749467942911), (𝒝 161048082236783963612523323835979661311), (𝒝 128594663843420158076512589293111214079), (𝒝 96900100254899192893010928417804124159), (𝒝 66040111268047946843615855781202624511), (𝒝 36076921205654746842718084109285982207), (𝒝 7059898295210359535542605148902653951), (𝒜 20973634399374807062108380241401479168), (𝒜 47997465301805000991427181513367617536), (𝒜 73995482269059500979228776765912514560), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 81), ([(𝒝 757181355655198434911721136017165516799), (𝒝 725465958346184699814403864124681355263), (𝒝 692058281835446551099731634109527621631), (𝒝 657115605106297250450192788271119990783), (𝒝 620811979846142937293054583944073183231), (𝒝 583334810792309070568157127213032931327), (𝒝 544881159190145264994495979448969461759), (𝒝 505653915258738134021395102837837398015), (𝒝 465857984833941745354884937698561228799), (𝒝 425696625972091832322767935842814001151), (𝒝 385368054528520152559385580114641158143), (𝒝 345062415511400996387774746659481714687), (𝒝 304959191425206423818688444292835311615), (𝒝 265225092105215072009648469908261961727), (𝒝 226012444608729534455972029566568890367), (𝒝 187458078251035479118887584941859667967), (𝒝 149682679996046153321687687948790661119), (𝒝 112790579830743189646641340463961866239), (𝒝 76869914710261863365358437035847712767), (𝒝 41993113016290209716887871298639757311), (𝒝 8217638786422122505659542949674876927), (𝒜 24413064370837958493292801487643082752), (𝒜 55868486488205183613809864996294754304), (𝒜 86129873220236745810608676535103651840), (𝒜 211932615223621076086662344783576432640), (𝒜 238001624495515273258879380850386927616), (𝒜 261659906504673770446943306387034210304), (𝒜 282941466210870932280379417069313064960), (𝒜 301891743902630917571183657619638190080), (𝒜 318565599859006858608477487286762602496), (𝒜 332797756231532214235279823777900265472), (𝒜 344257849409168552883122892436263665664), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 81), ([(𝒝 545399903423230822464181590908154675199), (𝒝 522555211725298456460411417732522704895), (𝒝 498491566461893019781658621118353768447), (𝒝 473322256136051318456808518303325618175), (𝒝 447172650677702248611643038828328910847), (𝒝 420177738256951923343130995546749140991), (𝒝 392479462654348319983482578963938672639), (𝒝 364223966276950055080083207156372865023), (𝒝 335558843386357721512373239208424243199), (𝒝 306630501343856089284758596569140297727), (𝒝 277581715598876751248671097720160649215), (𝒝 248549448146482211409730208605543596031), (𝒝 219662980749719205005162765273922535423), (𝒝 191042394981359679339245048755851886591), (𝒝 162797412457924012159947391412366999551), (𝒝 135026591727882661644736088115827965951), (𝒝 107816863957687515491416572790759751679), (𝒝 81243378336365675018818368105202319359), (𝒝 55369620165634852611315205516560433151), (𝒝 30247759816678545482254651266294611967), (𝒝 5919188800684847972486229024300859391), (𝒜 17584800326466842611786814243500720128), (𝒜 40242231147784319660006927172376723456), (𝒜 62039594854424261982391352956823797760), (𝒜 82970968611229759218218229588994031616), (𝒜 103037128411395785363368417828314021888), (𝒜 122244678907738674678339690668306202624), (𝒜 140605217800938973003426706026175397888), (𝒜 158134547841486413652392609630463721472), (𝒜 174851945475177990259951252275921420288), (𝒜 190779491709130972443923920595852460032), (𝒜 205941467897582669697212851418583531520), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 73), ([(𝒝 668974629250501869717374681975724441599), (𝒝 640953870421897762333048992298715578367), (𝒝 611437971963789291732063505732740317183), (𝒝 580565890876061697686817183552774340607), (𝒝 548491402951242508440804270112593936383), (𝒝 515380081487902451765763779345919246335), (𝒝 481406031371961925745951733558930309119), (𝒝 446748507425371178815000377094142164991), (𝒝 411588545280542375788775172279474585599), (𝒝 376105724746016515958072168883551207423), (𝒝 340475170813107459735496184655331196927), (𝒝 304864877827419715414760919106276294655), (𝒝 269433419743514341201882116586777608191), (𝒝 234328085780037555431145042545146331135), (𝒝 199683457878188431288509845816859426815), (𝒝 165620425623771182198216426836004438015), (𝒝 132245616730656775063760695671065149439), (𝒝 99651207417712027635834078920316026879), (𝒝 67915067255343713693266510933829615615), (𝒝 37101187187630270622311910730150969343), (𝒝 7260337063772947816657881611460673535), (𝒜 21569100406887223396496875628343066624), (𝒜 49360169470751204806524994812377038848), (𝒜 76096300542216110938411888329967534080), (𝒜 101770228811683816038017594020098736128), (𝒜 126382906094064169482227949131167432704), (𝒜 149942433500379383636663796676052385792), (𝒜 172463036496135098298381762564093640704), (𝒜 193964098361532967498123756623076786176), (𝒜 214469263129326521682306205245090299904), (𝒜 234005614840889875900114705875160006656), (𝒜 252602936431362274509782648549969756160), (𝒜 353650380400324895924687265914528202752), (𝒜 361052598912789702470662609055980191744), (𝒜 366543581882012552746766739065215647744), (𝒜 370203279921792147704595898684825141248), (𝒜 372111709519811528769044208727047012352), (𝒜 372348277647572689687496154777894518784), (𝒜 370991225296135912427288632772899373056), (𝒜 368117176671898366139307527625456484352), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 73), ([(𝒝 423873991894308088513058965749445427199), (𝒝 406119550423343756264194561968602873855), (𝒝 387417762408150346574365384984838012927), (𝒝 367856673427241058800244874720036519935), (𝒝 347533718504584412760437285340292579327), (𝒝 326553807769724353137084056124010790911), (𝒝 305027257114738975338472347723146199039), (𝒝 283067645520988876669091040782150795263), (𝒝 260789680322400349401239624965370675199), (𝒝 238307146417505600205496953907611435007), (𝒝 215731006054950482872809477334290661375), (𝒝 193167703381902184639304418017098596351), (𝒝 170717713621472781305256714385085169663), (𝒝 148474361791294874346481939541772992511), (𝒝 126522921356397845367508767230050435071), (𝒝 104939990066640596033192779939129065471), (𝒝 83793129101100556835608705265806868479), (𝒝 63140742919588969807933579807644712959), (𝒝 43032171039947332105450943773170204671), (𝒝 23507959240334677465743701426881691647), (𝒝 4600276182622257989071854625527693311), (𝒜 13666558179163673256926282312904081408), (𝒜 31275464209439110876542615306440278016), (𝒜 48215943129795375400682941331128975360), (𝒜 64483391830174078411994947689985867776), (𝒜 80078413397101586969549348866797600768), (𝒜 95006140835803542159313356613289508864), (𝒜 109275587649313961768064135201992736768), (𝒜 122899035422009649483566924567456776192), (𝒜 135891465425391061390947016368526983168), (𝒜 148270038580413808057128468644576100352), (𝒜 160053625874191323867809007138473246720), (𝒜 171262389525139868728322301388331679744), (𝒜 181917413797420790739703264409452281856), (𝒜 192040383321140200768942885213707436032), (𝒜 201653306046267456594318143508872953856), (𝒜 210778277483166872920782523957745025024), (𝒜 219437282625442394924947065716296646656), (𝒜 227652031847879472467167103768709824512), (𝒜 235443827111214457314935524563762544640), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 63), ([(𝒝 558655129831466198374493946505697689599), (𝒝 535255227986297252279693018929098129407), (𝒝 510606747514502752912691505288607432703), (𝒝 484825730246994662949832851128055758847), (𝒝 458040593064747453893455496610949627903), (𝒝 430389604847573931659615840626767036415), (𝒝 402018159132680618994023276487607582719), (𝒝 373075950125872791237217004674195914751), (𝒝 343714159172910376028619349723552153599), (𝒝 314082751873188347042574622466081030143), (𝒝 284327973645413822883779722314166304767), (𝒝 254590115165572208832912535273483534335), (𝒝 225001600219708198952083864646374653951), (𝒝 195685428805082924928101634841526665215), (𝒝 166753989177612420180763025990584631295), (𝒝 138308235221494639677426225879759978495), (𝒝 110437210850701262271974997748235632639), (𝒝 83217891656333715497201813639428833279), (𝒝 56715305866763313283413897600980484095), (𝒝 30982891785341304450894069425361649663), (𝒝 6063046889426172340793864536631279615), (𝒜 18012175740741624585527196637508665344), (𝒜 41220265580295923167140063409275404288), (𝒜 63547385506584397297563265128705556480), (𝒜 84987468737741509166161435656840019968), (𝒜 105541310126454920739342222489576013824), (𝒜 125215674842929911182005281542532759552), (𝒜 144022442454688899032538090801488461824), (𝒜 161977799777261415969643327270426771456), (𝒜 179101491745074140897738285715264897024), (𝒜 195416136015043553499396055105678606336), (𝒜 210946604067745259193250874611686440960), (𝒜 225719469193738294302726794299563835392), (𝒜 239762519916399190680050287299587473408), (𝒜 253104336026134851468556082305434648576), (𝒜 265773923440700479901042425405959569408), (𝒜 277800403480222616382199548394636050432), (𝒜 289212751806551300627814631851906039808), (𝒜 300039582140925366089930357147189641216), (𝒜 310308969925264822664062701267341803520), (𝒜 363800781347433346001861063618057994240), (𝒜 358114437422197227870374308986042187776), (𝒜 351128084631800402708210733401457557504), (𝒜 342909057313536020524558127241931784192), (𝒜 333521988120951159806657545280413499392), (𝒜 323028754341814963948573065959549435904), (𝒜 311488459624266751340050863468262195200), (𝒜 298957444784032558327889007611104722944), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 63), ([(𝒝 290458059390021522937010381245120511999), (𝒝 278291895119919562395376148809525493759), (𝒝 265476565191936821600430807277507706879), (𝒝 252072402507741851995976804061476290559), (𝒝 238146174051201814816571714914096250879), (𝒝 223769769094176749190619328912314859519), (𝒝 209018781186980240453095994245408358399), (𝒝 193971039899589114347647299069872701439), (𝒝 178705148001333794215008632246894591999), (𝒝 163299076166158804888175816115675463679), (𝒝 147828860857785808664643429225946152959), (𝒝 132367442527884027743924496575150161919), (𝒝 116983671445354107232055240978532925439), (𝒝 101741498227673101555845216349999595519), (𝒝 86699356196166545061699912591338373119), (𝒝 71909733670955778111034334697876357119), (𝒝 57418926696007153097490334210641100799), (𝒝 43266956707834580517900937269451161599), (𝒝 29487633425546879912924927424064389119), (𝒝 16108740691195553669278621008742318079), (𝒝 3152321959389695798770309822697963519), (𝒜 9364957612805144418847107791380807680), (𝒜 21431394269315968863614634814718607360), (𝒜 33039793761708419074683549616019865600), (𝒜 44187001826120390560055735002029096960), (𝒜 54873431725326770729094393403570913280), (𝒜 65102600831860881482810368363792957440), (𝒜 74880685614790491622458888654453473280), (𝒜 84216101983637152306525016261205688320), (𝒜 93119115798374415601373874373294817280), (𝒜 101601486515570579470418871622482001920), (𝒜 109676145408199591762259082059395891200), (𝒜 117356908560631273528905526363281162240), (𝒜 124658223885615833744216921663613173760), (𝒜 131594950694410052484318885619402014720), (𝒜 138182169851991477768635567887362293760), (𝒜 144435022223769118281226432988357591040), (𝒜 150368572943957427581346323512436981760), (𝒜 155997698965257915590571436258382315520), (𝒜 161336997376180381613790201752479334400), (𝒜 166400712055106182174121254397631528960), (𝒜 171202676361958202769334679158369812480), (𝒜 175756269727823524045449409861024481280), (𝒜 180074386179890014811923998760281047040), (𝒜 184169413024324582976612982959175106560), (𝒜 188053218088927797474986374766316748800), (𝒜 191737144110990056399597018420430766080), (𝒜 195232009021186388694978657641299968000), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 47), ([(𝒝 432677680616729468597560130143885721599), (𝒝 414554486688337190869979115738542112767), (𝒝 395464270217076754325275377183315984383), (𝒝 375496905451965891174402551262381867007), (𝒝 354751851102403423366816293590960963583), (𝒝 333336196238236299804380147014891995135), (𝒝 311362547967313254509093460431203205119), (𝒝 288946844259789738055565966722667118591), (𝒝 266206174873806259958310390774471065599), (𝒝 243256687973504962274008190278250266623), (𝒝 220211650447862784740287368859985379327), (𝒝 197179717245265917413739863279409299455), (𝒝 174263450417944310150667407673673121791), (𝒝 151558113305817289617242467670410919935), (𝒝 129150750468760245689173569020798959615), (𝒝 107119550560437199105733719525808930815), (𝒝 85533477977866976902406294526691901439), (𝒝 64452150217503813712806069020791930879), (𝒝 43925931558710548643255114920064188415), (𝒝 23996209898806028118322574891149164543), (𝒝 4695822029556583870071545529511182335), (𝒜 13950406979554850414526198652625485824), (𝒜 31925042755927964107151366690594357248), (𝒜 49217368465838481165829610837985198080), (𝒜 65822685394522643084886938433280278528), (𝒜 81741609154366275990758248561093115904), (𝒜 96979379361005381731290147867057979392), (𝒜 111545196724230060168525133798025723904), (𝒜 125451597911880453532354140845140606976), (𝒜 138713875350313126618189727296445743104), (𝒜 151349546385763778762238428421822611456), (𝒜 163377873947997690105958010519195484160), (𝒜 174819439016426804582489626083204268032), (𝒜 185695763766719586533344344487931936768), (𝒜 196028983209843359581846634654645354496), (𝒜 205841562391849463248594330102968352768), (𝒜 215156055737777635319597837328026959872), (𝒜 223994904860519521499435097417913991168), (𝒜 232380271050428200682311510670427815936), (𝒜 240333898701215593574801769127393361920), (𝒜 247877006050977674458977720555041456128), (𝒜 255030199813465613361473079828193214464), (𝒜 261813410512290587096442221029232738304), (𝒜 268245845594438822372200526924503580672), (𝒜 274345957675453653470539933949318135808), (𝒜 280131425535595103419471532434223267840), (𝒜 285619145759771027371761259906223570944), (𝒜 290825233160437907970895083798423142400), (𝒜 285489322188519215377195944200160411648), (𝒜 271135028959144445419535879257255313408), (𝒜 255942894907629309775670195065546866688), (𝒜 239958721725165611182405565054151819264), (𝒜 223225870483422205591306579424218972160), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 47), ([(𝒝 148405081947717441749679621848170495999), (𝒝 142188967272553772429528355083208622079), (𝒝 135641171380288537733390041688875991039), (𝒝 128792520439887640191193895288679956479), (𝒝 121677128015743186985138932757341143039), (𝒝 114331724826582542032071268497526620159), (𝒝 106794934235284896748547372857111347199), (𝒝 99106522064615240784256666955174379519), (𝒝 91306649191666453840168797272539135999), (𝒝 83435153534107462842734049867795005439), (𝒝 75530884754617022155551467560952135679), (𝒝 67631110656092414097577935170290319359), (𝒝 59771009225399558084079365849108971519), (𝒝 51983255047802916003990871459663708159), (𝒝 44297703730883164075731084710468648959), (𝒝 36741173375213114796831057996897320959), (𝒝 29337318233021507288368840113022566399), (𝒝 22106586642281766369035518269508812799), (𝒝 15066253159415258964795479078951976959), (𝒝 8230513511561162200237767427505520639), (𝒝 1610630463108054000993864494780252159), (𝒜 4784881180036533676234106218154557440), (𝒜 10950041563559875048947763542627450880), (𝒜 16881174896779159116861850868567244800), (𝒜 22576669557045927111188376329052487680), (𝒜 28036736694624357978136607472211722240), (𝒜 33263173456958542298214286642139627520), (𝒜 38259135616004247881324999731304202240), (𝒜 43028923151403400553854024085468610560), (𝒜 47577781246553005156357513565951754240), (𝒜 51911718215077905927560931864593039360), (𝒜 56037341092187995764145438273935769600), (𝒜 59961708993878905085654532160927825920), (𝒜 63692203859147854552275701440006062080), (𝒜 67236417824736995948175920159533301760), (𝒜 70602056226857469584032930658863022080), (𝒜 73796855058018838055728575070674616320), (𝒜 76828511617040574745756325369694126080), (𝒜 79704627054289918333648986173509468160), (𝒜 82432659527826053565079817305666355200), (𝒜 85019886728420852187787661974102343680), (𝒜 87473376598748307773978660650709155840), (𝒜 89799965153519328546927548414809866240), (𝒜 92006240397781769982331512076705464320), (𝒜 94098531435264659433568767069105684480), (𝒜 96082901950208618589688937757173350400), (𝒜 97965147339927214948327138699918704640), (𝒜 99750794859858648102325688251449344000), (𝒜 101445106223561234632086077607897989120), (𝒜 103053082175464524656298359895328030720), (𝒜 104579468619665347293923090887396556800), (𝒜 106028763949122075563551783326821908480), (𝒜 107405227274472360681674147192478105600), (𝒜 108712887297151748999204630935529062400), (𝒜 109955551615032449781768350320379822080), (𝒜 111136816284372780256674159691814666240), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 37), ([(𝒝 295645799245465606575703714288789094399), (𝒝 283262340625176109158985806478061862911), (𝒝 270218121893186074964763872590043283455), (𝒝 256574553529797052685920344000348291071), (𝒝 242399595013737468073778987140179296255), (𝒝 227766419598594671872872655179139252223), (𝒝 212751970976849417586663133051701166079), (𝒝 197435468797180250481624213610014179327), (𝒝 181896919717382799707483273702041190399), (𝒝 166215687010297373200619032602388463615), (𝒝 150469165192488595435860612489991421951), (𝒝 134731597471999511292289090788318511103), (𝒝 119073063821202530479686509144863408127), (𝒝 103558657050591360801180090907622375423), (𝒝 88247854132580313585097231090575212543), (𝒝 73194080857405384030201742757508153343), (𝒝 58444460141707547546077688570534952959), (𝒝 44039728226753288388832837127551057919), (𝒝 30014298691732604546055073449319071743), (𝒝 16396451613317069318250084205011664895), (𝒝 3208624154275458783172900742731137023), (𝒜 9532220879503685072850456117736636416), (𝒜 21814170696460568565535033606885343232), (𝒜 33629902554947695111160991673189662720), (𝒜 44976205854224629519186219936096714752), (𝒜 55853501238165522056894322149620187136), (𝒜 66265368901501556438934878734440726528), (𝒜 76218095628417307216839083995101659136), (𝒜 85720247641182873307881891772218998784), (𝒜 94782274153647567864620874759653031936), (𝒜 103416144652707805195515120218070319104), (𝒜 111635021370947775869193378929773117440), (𝒜 119452967155563169907322649989284364288), (𝒜 126884687966930623456528379473834278912), (𝒜 133945308511735754520230749449920446464), (𝒜 140650179007455617917332564478538022912), (𝒜 147014710743639262315435294572410830848), (𝒜 153054237926040612627674890112191168512), (𝒜 158783903217875871524195857626430439424), (𝒜 164218564419641948460801531787377377280), (𝒜 169372719813181168618987486796580913152), (𝒜 174260449829793115957617563035213234176), (𝒜 178895372864524209619639932947043188736), (𝒜 183290613238942443935000050276969218048), (𝒜 187458779503280181943194498501571510272), (𝒜 191411951451235609100996858450867650560), (𝒜 195161674407592942071629187298671722496), (𝒜 198718959517187746901794970624694681600), (𝒜 202094288924498723057778403927306272768), (𝒜 205297624883272797527748419075344171008), (𝒜 208338421966031574953977512581419499520), (𝒜 211225641664956077111142084060351823872), (𝒜 213967768784960106518927509615898787840), (𝒜 205785354971200659158690986649473515520), (𝒜 187675938809593390144426879037613277184), (𝒜 168934234645024166751240669709884981248), (𝒜 149594804026869446688840361599876202496), (𝒜 129690256842206667683694023107145629696), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 37), ([(𝒝 37599717748380196498869842932347699199), (𝒝 36024811052394824729394723721278652415), (𝒝 34365870036413244190911322158381662207), (𝒝 32630704778346332241489134455195959295), (𝒝 30827958246316880657165372179357892607), (𝒝 28966936487252113735209771551300780031), (𝒝 27057425065929809616082746832521789439), (𝒝 25109498999272383869422086527232507903), (𝒝 23133333394650833704108191579845427199), (𝒝 21139021534858281820797339356876505087), (𝒝 19136406319694180883485208004721115135), (𝒝 17134929871029625166449844197756239871), (𝒝 15143504837675258308987659453206626303), (𝒝 13170409609881368135759956544828997631), (𝒝 11223208365393803677142956165711265791), (𝒝 9308695703149821422724820242312200191), (𝒝 7432864633602142351888385182038753279), (𝒝 5600895920954617121853443188258242559), (𝒝 3817166224261958481813071719292731391), (𝒝 2085272154412829399397811911946928127), (𝒝 408067230683788255204294789202706431), (𝒜 1212291246820588808105023353271615488), (𝒜 2774288230021192652909214683864498176), (𝒜 4276992425391131055013616730201128960), (𝒜 5719995514320935542116069685944385536), (𝒜 7103350993565780719613458342842728448), (𝒜 8427514186055064882332247953982357504), (𝒜 9693284634050130034189123592229224448), (𝒜 10901751774777372172739561607881818112), (𝒜 12054244521052158031823199706281934848), (𝒜 13152285131367747822331546075368783872), (𝒜 14197547555536271975234190075410513920), (𝒜 15191820281967327450133902114825437184), (𝒜 16136973589084594107990671017342140416), (𝒜 17034931010737893756882544396024676352), (𝒜 17887644760846675029266184971449532416), (𝒜 18697074820370118351402404619447435264), (𝒜 19465171366884616286091387785462153216), (𝒜 20193860217920271053784963356014149632), (𝒜 20885030962662761255695408350405591040), (𝒜 21540527467341538326435550771843956736), (𝒜 22162140456681901858991948651107975168), (𝒜 22751601894443317149417355771272757248), (𝒜 23310580908980913816223209326970404864), (𝒜 23840681033749802823169795447005904896), (𝒜 24343438555870144904622534687803310080), (𝒜 24820321789636639388866138611203964928), (𝒜 25272731113268630001253294076120268800), (𝒜 25701999627641565377501016095744589824), (𝒜 26109394314833250036885637010129158144), (𝒜 26496117590907606382675861207106191360), (𝒜 26863309162829761884572392888987549696), (𝒜 27212048113308563578859453653576581120), (𝒜 27543355148878322750480587566853652480), (𝒜 27858194957563300170734021666632892416), (𝒜 28157478631480729790940565330353717248), (𝒜 28442066117398623190096090109956849664), (𝒜 28712768666008488578908001987079438336), (𝒜 28970351255296067875363612801435172864), (𝒜 29215534969451455315453781909455241216), (𝒜 29448999318598527972177559433208922112), (𝒜 29671384487777919190283762882475720704), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 30), ([(𝒝 150706417839140566318404391877895782399), (𝒝 144393909107793592728361745773234225151), (𝒝 137744575737843520215804030605460504575), (𝒝 130789721923456636952017184013535936511), (𝒝 123563990232271364741941879399174373375), (𝒝 116104680970796130347708187534063304703), (𝒝 108451016439157251647278076124651847679), (𝒝 100643379113633061463177276793592741887), (𝒝 92722552650985921686780028406621798399), (𝒝 84728992740382660911188122593380007935), (𝒝 76702151491008035203577250094610644991), (𝒝 68679874622170789217182373325972701183), (𝒝 60697885630113610692840314211756146687), (𝒝 52789365788920640634513633433463291903), (𝒝 44984633680757952949335613086759911423), (𝒝 37310923277788321934711836007385268223), (𝒝 29792255641644344933437512152682332159), (𝒝 22449396205195932663965749778652856319), (𝒝 15299887403539354242589313050947354623), (𝒝 8358145098703653616956236415752994815), (𝒝 1635606708152518417584007873774485503), (𝒜 4859080922062163639234050471269236736), (𝒜 11119845207290034496493887054908751872), (𝒜 17142953355909254045567523071585157120), (𝒜 22926768753640378568081572445439393792), (𝒜 28471505825080750410093946445922041856), (𝒜 33778989586261310311509422457212633088), (𝒜 38852424746082381077718167179656953856), (𝒜 43696177964500015775553054597357502464), (𝒜 48315575762616439316475535905213382656), (𝒜 52716719625716187834894942801896669184), (𝒜 56906319045118236661123738698503946240), (𝒜 60891542603399745993867590510258946048), (𝒜 64679886712195528411201499596326961152), (𝒜 68279061240447657674854220702882463744), (𝒜 71696891011965309495567257285953585152), (𝒜 74941231982247078804537425694774263808), (𝒜 78019900813073651481968129809424842752), (𝒜 80940616526787583016864095308720635904), (𝒜 83710952936024035244446197992002682880), (𝒜 86338300587602396450458142940900360192), (𝒜 88829837027654578938550793447927709696), (𝒜 91192504277813909207959958548912275456), (𝒜 93432992504134257661582860774442795008), (𝒜 95557728956536015112440578686909939712), (𝒜 97572871349558456469635596906408181760), (𝒜 99484304950455367778500285182473404416), (𝒜 101297642726496066878938112478255513600), (𝒜 103018227985279338639178288161387184128), (𝒜 104651139018394766500158322991765127168), (𝒜 106201195325258773371103755911477329920), (𝒜 107672965055963605057783604838307725312), (𝒜 109070773367700355076308942231059824640), (𝒜 110398711435474125279481613687256514560), (𝒜 111660645902046480598796186185107505152), (𝒜 112860228588163222306698782793013395456), (𝒜 114000906314829940389981945349546180608), (𝒜 115085930720436712793891452872548155392), (𝒜 109251349410492445462384116172551356416), (𝒜 88307080528521551688193434189354237952), (𝒜 66884784920973054565355328794481655808), (𝒜 45010223687404439127150044685791133696), (𝒜 22707671450135522828462621833167896576), (𝒜 0)], 30), ([(𝒝 1394482022549161064499971803574593126399), (𝒝 1336072566142044556633042431449625526271), (𝒝 1274546481325745244760267409047091675135), (𝒝 1210193424882112135496689726536896479231), (𝒝 1143333943463898169369329652697122471935), (𝒝 1074313175702937150511073044071599570943), (𝒝 1003494044381107933763575296580627988479), (𝒝 931250207355876545982756155752519303167), (𝒝 857959034595850645931892594990016102399), (𝒝 783994861395186018566266812594279940095), (𝒝 709722736952175669441301990223235776511), (𝒝 635492846587147606712156510869702836223), (𝒝 561635738753228772814389860547027795967), (𝒝 488458438797176456694658623241289990143), (𝒝 416241483662181071653645761843889700863), (𝒝 345236868486393461723306826239169265663), (𝒝 275666859441948087733608550267365621759), (𝒝 207723598464422303608463217258942955519), (𝒝 141569405186411938069977707930990936063), (𝒝 77337669152485078613794817195980619775), (𝒝 15134220447824467692852918348618399743), (𝒜 44960931917044690551650728189567696896), (𝒜 102891598496133633412433856041888776192), (𝒜 158623239879076080749707953501970104320), (𝒜 212140712522396880124379558893754253312), (𝒜 263446000490547124785053267029672329216), (𝒜 312555990602830869118323314456807866368), (𝒜 359500335935826268014511525078253961216), (𝒜 404319441064830179557701489354346594304), (𝒜 447062592131907963712411103952440918016), (𝒜 487786245999760819515556168270792884224), (𝒜 526552485392926379789700070399163760640), (𝒜 563427640993762704079114247349813116928), (𝒜 598481076877192815056053636578538422272), (𝒜 631784132232284344608078382832900112384), (𝒜 663409209922086939760756852160066486272), (𝒜 693429000870250778992292407846568460288), (𝒜 721915832416817532645058985168702799872), (𝒜 748941128446998500394478996647411974144), (𝒜 774574969224881452801713957953528135680), (𝒜 798885739261386456587245292851887603712), (𝒜 821939852178378323337252096046274707456), (𝒜 843801542296509235652700332812262178816), (𝒜 864532713524210941720471513023264063488), (𝒜 884192837014715827512404604690137874432), (𝒜 902838889918354503121464243189564047360), (𝒜 920525328438790847715439048084607205376), (𝒜 937304089195993992790145305788651929600), (𝒜 953224613656984997466406694699619319808), (𝒜 968333891103497672046318246673669685248), (𝒜 982676516220949205569136735332461445120), (𝒜 996294757966901461315913439113780396032), (𝒜 1009228636892795830574346111470838743040), (𝒜 1021516008519833848528783185465741148160), (𝒜 1033192650779014959124131420856775606272), (𝒜 1044292353859586626359470876001950498816), (𝒜 1054847011094269228483175859990548185088), (𝒜 1064886709796820260675548744191062310912), (𝒜 1074439821138957067245998680477414719488), (𝒜 1083533088378343441502093793289538895872), (𝒜 1092191712891708535965634144297816162304), (𝒜 1100439437584151859323361204418818080768), (𝒝 10217341693126539672914296516152131583), (𝒝 10217341693126539672914296516152131583)], 28), ([(𝒝 1394482022549161064499971803574593126399), (𝒝 1336072566142044556633042431449625526271), (𝒝 1274546481325745244760267409047091675135), (𝒝 1210193424882112135496689726536896479231), (𝒝 1143333943463898169369329652697122471935), (𝒝 1074313175702937150511073044071599570943), (𝒝 1003494044381107933763575296580627988479), (𝒝 931250207355876545982756155752519303167), (𝒝 857959034595850645931892594990016102399), (𝒝 783994861395186018566266812594279940095), (𝒝 709722736952175669441301990223235776511), (𝒝 635492846587147606712156510869702836223), (𝒝 561635738753228772814389860547027795967), (𝒝 488458438797176456694658623241289990143), (𝒝 416241483662181071653645761843889700863), (𝒝 345236868486393461723306826239169265663), (𝒝 275666859441948087733608550267365621759), (𝒝 207723598464422303608463217258942955519), (𝒝 141569405186411938069977707930990936063), (𝒝 77337669152485078613794817195980619775), (𝒝 15134220447824467692852918348618399743), (𝒜 44960931917044690551650728189567696896), (𝒜 102891598496133633412433856041888776192), (𝒜 158623239879076080749707953501970104320), (𝒜 212140712522396880124379558893754253312), (𝒜 263446000490547124785053267029672329216), (𝒜 312555990602830869118323314456807866368), (𝒜 359500335935826268014511525078253961216), (𝒜 404319441064830179557701489354346594304), (𝒜 447062592131907963712411103952440918016), (𝒜 487786245999760819515556168270792884224), (𝒜 526552485392926379789700070399163760640), (𝒜 563427640993762704079114247349813116928), (𝒜 598481076877192815056053636578538422272), (𝒜 631784132232284344608078382832900112384), (𝒜 663409209922086939760756852160066486272), (𝒜 693429000870250778992292407846568460288), (𝒜 721915832416817532645058985168702799872), (𝒜 748941128446998500394478996647411974144), (𝒜 774574969224881452801713957953528135680), (𝒜 798885739261386456587245292851887603712), (𝒜 821939852178378323337252096046274707456), (𝒜 843801542296509235652700332812262178816), (𝒜 864532713524210941720471513023264063488), (𝒜 884192837014715827512404604690137874432), (𝒜 902838889918354503121464243189564047360), (𝒜 920525328438790847715439048084607205376), (𝒜 937304089195993992790145305788651929600), (𝒜 953224613656984997466406694699619319808), (𝒜 968333891103497672046318246673669685248), (𝒜 982676516220949205569136735332461445120), (𝒜 996294757966901461315913439113780396032), (𝒜 1009228636892795830574346111470838743040), (𝒜 1021516008519833848528783185465741148160), (𝒜 1033192650779014959124131420856775606272), (𝒜 1044292353859586626359470876001950498816), (𝒜 1054847011094269228483175859990548185088), (𝒜 1064886709796820260675548744191062310912), (𝒜 1074439821138957067245998680477414719488), (𝒜 1083533088378343441502093793289538895872), (𝒜 1092191712891708535965634144297816162304), (𝒜 1100439437584151859323361204418818080768), (𝒜 1108298627385575360939167538993409556480), (𝒝 7465586325226060971806780163482451967)], 26)]⟩

set_option maxRecDepth 100000 in
def hd1_b : BCell2 := ⟨⟨(𝒜 10637622415839174765), (𝒜 11037301870769548384)⟩, [(𝒝 36205352990963400703), (𝒝 34686289570986721279), (𝒝 33092307255648321535), (𝒝 31430287610177650687), (𝒝 29707802514496159743), (𝒝 27932977309486678015), (𝒝 26114343154439159807), (𝒝 24260683989816180735), (𝒝 22380883500353978367), (𝒝 20483777173554987007), (𝒝 18578013986993733631), (𝒝 16671931496642117631), (𝒝 14773447205134008319), (𝒝 12889968137604169727), (𝒝 11028319609873760255), (𝒝 9194693299342934015), (𝒝 7394613963759026175), (𝒝 5632923531130961919), (𝒝 3913780814315257855), (𝒝 2240674790769688575), (𝒝 616449220282417151), (𝒜 956663667452018688), (𝒜 2477002618207993856), (𝒜 3943431988844691456), (𝒜 5355293428068384768), (𝒜 6712356219480178688), (𝒜 8014767651450519552), (𝒜 9263004524153405440), (𝒜 10457826662669090816), (𝒜 11600233081960660992), (𝒜 12691421251625811968), (𝒜 13732749738623631360), (𝒜 14725704362412212224), (𝒜 15671867882411655168), (𝒜 16572893146388627456), (𝒜 17430479560125710336), (𝒜 18246352690068062208), (𝒜 19022246778108903424), (𝒜 19759889928431861760), (𝒜 20460991718929465344), (𝒜 21127232988995649536), (𝒜 21760257563274772480), (𝒜 22361665681301176320), (𝒜 22933008917593063424), (𝒜 23475786393105465344), (𝒜 23991442095858515968), (𝒜 24481363145955213312), (𝒜 24946878857785376768), (𝒜 25389260467915980800), (𝒜 25809721413475500032), (𝒜 26209418059681103872), (𝒜 26589450788528979968), (𝒜 26950865373016096768), (𝒜 27294654571361599488), (𝒜 27621759886282457088), (𝒜 27933073441827061760), (𝒜 28229439938810085376), (𝒜 28511658655763922944), (𝒜 28780485468277964800), (𝒜 29036634864697212928), (𝒜 29280781939960184832), (𝒜 29513564353533575168), (𝒜 29735584240152608768), (𝒜 29947410064525492224)], [(𝒝 42581660506227998719), (𝒝 40795198040555126783), (𝒝 38846144322027388927), (𝒝 36749956729368739839), (𝒝 34523566356150878207), (𝒝 32185073297778540543), (𝒝 29753419654791954431), (𝒝 27248052170097950719), (𝒝 24688586347042045951), (𝒝 22094483162220462079), (𝒝 19484748190303911935), (𝒝 16877661232121774079), (𝒝 14290542538166108159), (𝒝 11739559609520619519), (𝒝 9239576483364601855), (𝒝 6804045500216508415), (𝒝 4444939895529537535), (𝒝 2172724223254986751), (𝒜 3641371470594048), (𝒜 2076667659818106880), (𝒜 4040278574589018112), (𝒜 5889734202089275392), (𝒜 7621539354405502976), (𝒜 9233342209602879488), (𝒜 10723827042568110080), (𝒜 12092604534145155072), (𝒜 13340102582715023360), (𝒜 14467459982045478912), (𝒜 15476424799227478016), (𝒜 16369258800814751744), (𝒜 17148648848151805952), (𝒜 17775635137640267776), (𝒜 18292929275826798592), (𝒜 18706836513542373376), (𝒜 19021075841946746880), (𝒜 19239453709662420992), (𝒜 19365820888250318848), (𝒜 19404035652059136000), (𝒜 19357932728145149952), (𝒜 19231297459829342208), (𝒜 19027844634370899968), (𝒜 18751201443657547776), (𝒜 18404894074780778496), (𝒜 17992337461388247040), (𝒜 17516827763934232576), (𝒜 16981537185888993280), (𝒜 16389510771907756032), (𝒜 15743664871977254912), (𝒜 15046786991712632832), (𝒜 14301536782699724800), (𝒜 13510447958486679552), (𝒜 12675930950232702976), (𝒜 11800276141690847232), (𝒜 10885657546941530112), (𝒜 9934136814308687872), (𝒜 8947667458597060608), (𝒜 7928099239425474560), (𝒜 6877182617523847168), (𝒜 5796573232890904576), (𝒜 4687836359195361280), (𝒜 3552451297712013312), (𝒜 2391815681550057472), (𝒜 1207249667759276032), (𝒜 0)], [((𝒜 10455548992254115840), (𝒜 10847746654870700032)), ((𝒜 10444268241659363328), (𝒜 10843632244359168000)), ((𝒜 10425492533655109632), (𝒜 10831299598073462784)), ((𝒜 10399259910494748672), (𝒜 10810780332140265472)), ((𝒜 10365623093640036352), (𝒜 10782126679233921024)), ((𝒜 10324648961066926080), (𝒜 10745410811984871424)), ((𝒜 10276417896141815808), (𝒜 10700723924427079680)), ((𝒜 10221023022546944000), (𝒜 10648175098428653568)), ((𝒜 10158569341545611264), (𝒜 10587889987234037760)), ((𝒜 10089172789673066496), (𝒜 10520009351467368448)), ((𝒜 10012959235022782464), (𝒜 10444687485832265728)), ((𝒜 9930063431270924288), (𝒜 10362090574089027584)), ((𝒜 9840627947323523072), (𝒜 10272395009370095616)), ((𝒜 9744802090118545408), (𝒜 10175785714411634688)), ((𝒜 9642740836605100032), (𝒜 10072454492722298880)), ((𝒜 9534603789076529152), (𝒜 9962598437398511616)), ((𝒜 9420554166540959744), (𝒜 9846418420352942080)), ((𝒜 9300757842279530496), (𝒜 9724117679018606592)), ((𝒜 9175382436484218880), (𝒜 9595900513799372800)), ((𝒜 9044596470048620544), (𝒜 9461971104638697472)), ((𝒜 8908568584058306560), (𝒜 9322532451035119616)), ((𝒜 8767466828084543488), (𝒜 9177785436863463424)), ((𝒜 8621458018153791488), (𝒜 9027928017535500288)), ((𝒜 8470707164292317184), (𝒜 8873154525708419072)), ((𝒜 8315376966605733888), (𝒜 8713655088863772672)), ((𝒜 8155627377158782976), (𝒜 8549615151593029632)), ((𝒜 7991615224971001856), (𝒜 8381215094201122816)), ((𝒜 7823493900403736576), (𝒜 8208629938501189632)), ((𝒜 7651413094828081152), (𝒜 8032029132109905920)), ((𝒜 7475518591530434560), (𝒜 7851576402250825728)), ((𝒜 7295952103309049856), (𝒜 7667429670240911360)), ((𝒜 7112851152399499264), (𝒜 7479741018842071040)), ((𝒜 6926348988333424640), (𝒜 7288656704609189888)), ((𝒜 6736574539838259200), (𝒜 7094317208423104512)), ((𝒜 6543652396264849408), (𝒜 6896857317648629760)), ((𝒜 6347702815321751552), (𝒜 6696406234414710784)), ((𝒜 6148841753140002816), (𝒜 6493087704849317888)), ((𝒜 5947180913799462912), (𝒜 6287020164789567488)), ((𝒜 5742827814927728640), (𝒜 6078316898024423424)), ((𝒜 5535885867224137728), (𝒜 5867086203899084800)), ((𝒜 5326454464821854208), (𝒜 5653431571059834880)), ((𝒜 5114629084894199808), (𝒜 5437451855292530688)), ((𝒜 4900501394173198336), (𝒜 5219241458871042048)), ((𝒜 4684159360870383616), (𝒜 4998890510308343808)), ((𝒜 4465687370439589888), (𝒜 4776485042446663680)), ((𝒜 4245166343923433472), (𝒜 4552107168265928704)), ((𝒜 4022673857591640064), (𝒜 4325835253152219136)), ((𝒜 3798284263233683456), (𝒜 4097744082955141120)), ((𝒜 3572068807931330560), (𝒜 3867905027481796608)), ((𝒜 3344095752807776256), (𝒜 3636386198588489728)), ((𝒜 3114430490233274368), (𝒜 3403252603121827840)), ((𝒜 2883135658749067264), (𝒜 3168566289937465344)), ((𝒜 2650271255759945728), (𝒜 2932386491315257344)), ((𝒜 2415894747106246656), (𝒜 2694769758569496576)), ((𝒜 2180061173934718976), (𝒜 2455770091854233600)), ((𝒜 1942823256079728640), (𝒜 2215439064180457472)), ((𝒜 1704231492273569792), (𝒜 1973825939930349568)), ((𝒜 1464334256867115008), (𝒜 1730977787801501696)), ((𝒜 1223177893044027392), (𝒜 1486939588399202304)), ((𝒜 980806802645975040), (𝒜 1241754336694894592)), ((𝒜 737263532424298496), (𝒜 995463139417915392)), ((𝒜 492588856902680576), (𝒜 748105307732836352)), ((𝒜 246821857750155264), (𝒜 499718445101744128)), ((𝒜 0), (𝒜 250338530985771008))], [(𝒜 289624639724847104), (𝒜 211769662793318400)], [(0, 8, 70), (8, 8, 76), (16, 8, 77), (24, 8, 70), (32, 8, 60), (40, 8, 46), (48, 8, 36), (56, 6, 29)], [27, 25], [([(𝒝 785492993591973400998969041116221931519), (𝒝 752538577690417797327231474978672082943), (𝒝 716584882558824684530313581954122907647), (𝒝 677917046506565257860252632333355581439), (𝒝 636847393083644671975258948356305584127), (𝒝 593709810117703827616139408365116719103), (𝒝 548853717689626778464165874947023962111), (𝒝 502637844888883059723751390371664363519), (𝒝 455424033885564408586148863021187858431), (𝒝 407571276334365782625999570857130721279), (𝒝 359430163207211598139905171573310488575), (𝒝 311337897311719785026037583747250913279), (𝒝 263613980876009909541429439401358786559), (𝒝 216556651654884505993911789525737144319), (𝒝 170440102738092108810099749852121399295), (𝒝 125512486008369018319618770264450400255), (𝒝 81994668675854650024534878662401458175), (𝒝 40079687689134115618882441525940191231), (𝒜 67171447595355789744493807238381568), (𝒜 38307756846813946240639398242764718080), (𝒜 74529984851935644460115464513222868992), (𝒜 108646419488114795475143667546662633472), (𝒜 140592585918423834026437882603913609216), (𝒜 170325100685524173764902008482963652608), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 70), ([(𝒝 785492993592272248462160746239603245055), (𝒝 752538577690417797327231474978672082943), (𝒝 717953930668824951058613932572282978303), (𝒝 681895594569857238048567363863452844031), (𝒝 644525430700370175917693966657955823615), (𝒝 606019722339126556285729365832209793023), (𝒝 566563557195425920948064879637757427711), (𝒝 526347507190807245960556187169905967103), (𝒝 455424033885564408586148863021187858431), (𝒝 407571276334365782625999570857130721279), (𝒝 359430163207211598139905171573310488575), (𝒝 311337897311719785026037583747250913279), (𝒝 263613980876009909541429439401358786559), (𝒝 216556651654884505993911789525737144319), (𝒝 170440102738092108810099749852121399295), (𝒝 125512486008369018319618770264450400255), (𝒝 81994668675854650024534878662401458175), (𝒝 40079687689134115618882441525940191231), (𝒜 67171447595355789744493807238381568), (𝒜 38307756846813946240639398242764718080), (𝒜 74529984851935644460115464513222868992), (𝒜 108646419488114795475143667546662633472), (𝒜 140592585918423834026437882603913609216), (𝒜 170325100685524173764902008482963652608), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 70), ([(𝒝 690407391624985776149885520349826646015), (𝒝 661440055945071379023737975005637509119), (𝒝 631044076297978408761268226322746834943), (𝒝 599350678679529832941692518017009713151), (𝒝 566504252839704650110619057656929714175), (𝒝 532659742590440785845413719295723044863), (𝒝 497979830379120667623959092895397445631), (𝒝 462632018989779287663310035303209631743), (𝒝 455424033885564408586148863021187858431), (𝒝 407571276334365782625999570857130721279), (𝒝 359430163207211598139905171573310488575), (𝒝 317920522438216528661382039515722416127), (𝒝 281717931399585550734710400366181089279), (𝒝 245801478091752896803331531625895821311), (𝒝 210301315878898688592527639366885965823), (𝒝 175335515142623423920858767042872868863), (𝒝 81994668675854650024534878662401458175), (𝒝 40079687689134115618882441525940191231), (𝒜 67171447595355789744493807238381568), (𝒜 38307756846813946240639398242764718080), (𝒜 74529984851935644460115464513222868992), (𝒜 108646419488114795475143667546662633472), (𝒜 140592585918423834026437882603913609216), (𝒜 170325100685524173764902008482963652608), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 76), ([(𝒝 766676588834590623022729450781493166079), (𝒝 734509236085901466928753833196231065599), (𝒝 700755417293102324495429081104090398719), (𝒝 665560854967371962238201183250163957759), (𝒝 629085889571920119316930264166175866879), (𝒝 591502581537499139430285029329411768319), (𝒝 552991584816160234215104635027492700159), (𝒝 513738906198447732244642264366417182719), (𝒝 473932664637698740718811211040670351359), (𝒝 433759958473231970923912458584362844159), (𝒝 393403936551169714665525250674539888639), (𝒝 353041153122297725801353039032499568639), (𝒝 312839267480338092351741031294068326399), (𝒝 272955129159809932203871930371601858559), (𝒝 233533269546798351533199770810182533119), (𝒝 194704802239601900341746655081864888319), (𝒝 81994668675854650024534878662401458175), (𝒝 40079687689134115618882441525940191231), (𝒜 67171447595355789744493807238381568), (𝒜 38307756846813946240639398242764718080), (𝒜 74529984851935644460115464513222868992), (𝒜 108646419488114795475143667546662633472), (𝒜 140592585918423834026437882603913609216), (𝒜 170325100685524173764902008482963652608), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 76), ([(𝒝 613369885932571904874439684393713795071), (𝒝 587634803143350209972333312771924951039), (𝒝 560630488306765733537209138699460149247), (𝒝 532473524870599756324096698841703645183), (𝒝 503292191189847870735709685222360481791), (𝒝 473224142030967075801075097654303653887), (𝒝 442413907298191641281363593612801081343), (𝒝 411010299366335680058741886668765134847), (𝒝 379163820419280315875948332623461351423), (𝒝 347024156111599319715299196766670290943), (𝒝 314737832355901390065361520977904664575), (𝒝 282446099142394239672904889859965976575), (𝒝 250283090163645908682474096269469941759), (𝒝 218374290901406674998151413587094011903), (𝒝 186835331858926226937455900355050078207), (𝒝 155771108808429509030236172291709861887), (𝒝 125275218959979184258719682900701216767), (𝒝 95429691422123633004525468007331266559), (𝒝 66304982366580147723520686897399595007), (𝒝 37960200006043979679739486042186579967), (𝒝 10443521653337367545669657589171879935), (𝒜 16207235563407955112016334779983069184), (𝒜 41963927648050561656404744548550443008), (𝒜 66807315199612457867966780807533559808), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 77), ([(𝒝 712986109211205029658942823056686448639), (𝒝 683071441130919602350928677321886924799), (𝒝 651681407467989899937921406942849269759), (𝒝 618951525763688140581566404326672302079), (𝒝 585030907813884875868559178504119255039), (𝒝 550079564630860780547108973182514626559), (𝒝 514265498942574996987152763312175841279), (𝒝 477761691455375501365175957533239541759), (𝒝 440743087123317289395618704842953850879), (𝒝 403383681760193895760645810937952993279), (𝒝 365853798270219404315073925470088069119), (𝒝 328317626782798682759147926905285509119), (𝒝 290931085385486378551662875950396211199), (𝒝 253840039415736407288410663280946708479), (𝒝 217178898704401129842711898004347944959), (𝒝 181069594944292067140038264969819586559), (𝒝 145620926288311916427589434474663772159), (𝒝 110928244034734885257929745704891187199), (𝒝 77073447006595385163273256806865960959), (𝒝 44125243067710271987295577213931356159), (𝒝 12139633915602001435195188674109112319), (𝒜 18839421514563916280716753471883182080), (𝒜 48779208414371313102402005488327720960), (𝒜 77657362748738815120112803438877736960), (𝒜 197819692944979512124810259137329889280), (𝒜 223069181025955392534933510215908196352), (𝒜 246081458260375840759307763772565749760), (𝒜 266877531685427534146058189123503521792), (𝒜 285489647447361017296580131745857273856), (𝒜 301959527774947443339438742528594018304), (𝒜 316336736511770454951724775022560018432), (𝒜 327902592131688879440399926075133526016), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 77), ([(𝒝 515046573489609364320068176480370163711), (𝒝 493436829494911266775301970930266275839), (𝒝 470761311597792949473794747536934699007), (𝒝 447117914896599612776737365870210187263), (𝒝 422614354700981503548569980473108856831), (𝒝 397366219691462764262454605034393960447), (𝒝 371494871600417105248573562984148762623), (𝒝 345125268149928205628731911142645956607), (𝒝 318383785994423467857346076066975842303), (𝒝 291396116148830294359946101578451124223), (𝒝 264285296393364788391076092445192093695), (𝒝 237169934317232789785715313058770845695), (𝒝 210162661955901185356966955970419752959), (𝒝 183368849443901291907529286371334160383), (𝒝 156885591692241143557525498534368903167), (𝒝 130800969660382684529117640509985128447), (𝒝 105193576907345636844891216765337468927), (𝒝 80132293259566238320790464429304053759), (𝒝 55676280750682664974005832578884435967), (𝒝 31875172535357372568517368263242416127), (𝒝 8769423093763127229487917256729952255), (𝒜 13609212538989644921417901594340491264), (𝒜 35237101854834611994317377312777043968), (𝒜 56098089532526025898143335517958176768), (𝒜 76182810062547351029730818784969621504), (𝒜 95487981342091070382989604848888971264), (𝒜 114015698651668112488654429994883219456), (𝒜 131772744808612650396910045152747192320), (𝒜 148769928858320104120308196177082318848), (𝒜 165021462490253365068200797054515019776), (𝒜 180544380550428303957325315641236783104), (𝒜 195358009607966037253351319642654638080), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 70), ([(𝒝 630961916667634898119800060864601522175), (𝒝 604488727268061700172813613113089720319), (𝒝 576709903040847088703365425906931728383), (𝒝 547745371157752940024299088546912796671), (𝒝 517727089118798888133922088215627431935), (𝒝 486796659759849770019733648452567957503), (𝒝 455102758240027221222918249665582333951), (𝒝 422798465014355238578810255982339293183), (𝒝 390038598812253377900373210449515118591), (𝒝 356977138414997997063774591141650890751), (𝒝 323764812237500587337184940325137809407), (𝒝 290546921453807604070853665181461905407), (𝒝 257461446838152462572863733289273262079), (𝒝 224637472915052919801231986856592146431), (𝒝 192193946580385254378954476014025048063), (𝒝 160238772116722377689521230734640021503), (𝒝 128868231190983903012624457384322924543), (𝒝 98166705584439596276397830239137300479), (𝒝 68206672218711093529139594913292222463), (𝒝 39048934586158131895088099051798790143), (𝒝 10743051770679978007237858868003340287), (𝒜 16672074468448725137605268315855388672), (𝒜 43167492938553948551375308065513406464), (𝒜 68723412434369467466438362919929380864), (𝒜 93328359663693598118663136187558920192), (𝒜 116978313860279707213913153880742428672), (𝒜 139675841864245135088561721050438565888), (𝒜 161429253020114940746717908549616271360), (𝒜 182251789035243535457797990067893960704), (𝒜 202160860053264797987623764879892021248), (𝒜 221177334748286175146177810263537876992), (𝒜 239324889288100898905477190684340387840), (𝒜 337444984709645956630577359893060124672), (𝒜 345080225594041226386512797361416175616), (𝒜 350876918063011072891983117074646958080), (𝒜 354905278700124512735654946045345923072), (𝒜 357236341702852214056128757055113658368), (𝒜 357941279670670722107341101676363776000), (𝒜 357090830832179717610426914327003922432), (𝒜 354754822446852472157311338031903408128), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 70), ([(𝒝 400857403881070908464727983065896321023), (𝒝 384038680444938779431622416371736903679), (𝒝 366390472100764667351946123336185020415), (𝒝 347988969967944750116587589595171913727), (𝒝 328918008172569985424111588715490443263), (𝒝 309267548634159639847955793457547575295), (𝒝 289132046401002305270619959859188072447), (𝒝 268608755256828602907086863999608815615), (𝒝 247796033331198957446073905926329335807), (𝒝 226791705124902892002989384814085275647), (𝒝 205691530143381931353496751901027336191), (𝒝 184587819903180131605938621638290440191), (𝒝 163568235186166586782070200000755793919), (𝒝 142714784883864725219718848284320595967), (𝒝 122103037335061931112703305885193076735), (𝒝 101801545378586052942519001990400311295), (𝒝 81871477871103710349350954117162336255), (𝒝 62366443534284354602617231430406635519), (𝒝 43332487794761626374203465847155982335), (𝒝 24808239814534641593319497521384390655), (𝒝 6825185052845544776033326565595021311), (𝒜 10591961752668885152803851027483721728), (𝒜 27424807574429639585896848652643598336), (𝒜 43660778830809801951496445679617703936), (𝒜 59292586406564151296859706093058654208), (𝒜 74317675862388727116189518176324681728), (𝒜 88737677941500250099135973881609715712), (𝒜 102557871666588172207428763797568880640), (𝒜 115786669647499179708044739806647812096), (𝒜 128435132749863851445704200808250212352), (𝒜 140516519083726819140961964113325457408), (𝒜 152045870392345064407299367400279900160), (𝒜 163039637329597195196074000110682374144), (𝒜 173515343846493113162577260412149956608), (𝒜 183491289896217150878833765430052519936), (𝒜 192986290911678249357910474842194313216), (𝒜 202019451970669825763165115929327566848), (𝒜 210609974203565933252180316716053561344), (𝒜 218776990785421043647541092035392962560), (𝒜 226539429772423487528447116404917796864), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 60), ([(𝒝 527776777640655553786826757405937762303), (𝒝 505632914079176373622672859812100833279), (𝒝 482396934299736959160887931415807655935), (𝒝 458169153035432971414226646069451685887), (𝒝 433059947952976369573785115413754937343), (𝒝 407187764692972891677361099964118204415), (𝒝 380676964638136166552305822596499243007), (𝒝 353655594041557073623363132854303195135), (𝒝 326253153159864437435831734228712685567), (𝒝 298598439663504474981334041458489950207), (𝒝 270817532409250367405732429951959826431), (𝒝 243031970563571392496832977888641810431), (𝒝 215357170043779775216458553666903736319), (𝒝 187901105376694928864823418513866620927), (𝒝 160763271330158776143100711856982982655), (𝒝 134033925926162137983938231421596860415), (𝒝 107793605289897926461198962238293016575), (𝒝 82112891723457116710437893770754129919), (𝒝 57052409545259438075104654707975520255), (𝒝 32663018673184568768576047042816638975), (𝒝 8986173484925094359421840082392317951), (𝒜 13945586107660344882106497723833253888), (𝒜 36108043481072423664974090323682656256), (𝒜 57484644009326424974411671722950393856), (𝒜 78065790699280330026773600090317651968), (𝒜 97848120325678798645940715650325413888), (𝒜 116833779957259360129802083302849380352), (𝒜 135029720059591954346597152229624381440), (𝒜 152447016841007635125956055358521737216), (𝒜 169100233255723795791171200516244897792), (𝒜 185006825193364061581690763365389959168), (𝒜 200186596910278461440185593404703375360), (𝒜 214661207662377132858374713341141581824), (𝒜 228453729829778275136033199307377082368), (𝒜 241588257492394323632434641176788729856), (𝒜 254089563420927403228535526579016564736), (𝒜 265982801738257018760598607921737105408), (𝒜 277293253031988039535381356449338753024), (𝒜 288046108418408989113237945842411765760), (𝒜 298266288950256721072609669297622482944), (𝒜 351001780244547488977694690879668748288), (𝒜 345898614105723858164931077623058006016), (𝒜 339510370701214366828483380435574849536), (𝒜 331900044438046004558325162210639216640), (𝒜 323128438744544741380224723290020642816), (𝒜 313254070446276163176188457018437140480), (𝒜 302333110702688257339682554031439347712), (𝒜 290419356675615673690420030914053537792), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 60), ([(𝒝 275036445020793716231189170796047106047), (𝒝 263496775654890993685112301997638287359), (𝒝 251387979766445724558133126530263416831), (𝒝 238762333637292774948723634261465235455), (𝒝 225677357572129629782644522759411990527), (𝒝 212194776279773608780742581425476206591), (𝒝 198379397296381058498335572219339472895), (𝒝 184297948427608344063953342974218207231), (𝒝 170017915193321826338625835344766959615), (𝒝 155606416979798493519012192548129079295), (𝒝 141129156337867119296272935882938384383), (𝒝 126649470082811494629902015318808592383), (𝒝 112227504065948293615792648334700707839), (𝒝 97919526261291017406337232812099239935), (𝒝 83777385648189877674615046696675049471), (𝒝 69848117728308924440541379116077678591), (𝒝 56173691702467920790685872552004288511), (𝒝 42790889608586888581853343460139991039), (𝒝 29731304153519109723895207714642460671), (𝒝 17021439593609868809021634428966797311), (𝒝 4682898744962758936573959024226074623), (𝒜 7267361106580848724504258770376851456), (𝒜 18816720129456109712778761318193692672), (𝒜 29956551332722195848139075749383503872), (𝒜 40681853505661823656576827081847996416), (𝒜 50990873995340606700659219246618771456), (𝒜 60884731687957792282726741995813863424), (𝒜 70367048628708588381516787954776801280), (𝒜 79443596880883276599424175868521480192), (𝒜 88121965530107900775979334825309896704), (𝒜 96411251236239719884566449886976802816), (𝒜 104321774446281237387811909078949560320), (𝒜 111864822289563815793756386322219532288), (𝒜 119052418306483161122268756756677001216), (𝒜 125897118468362579789322666622029135872), (𝒜 132411832427683725148545556307542802432), (𝒜 138609668568194215679122868711976861696), (𝒜 144503801177277370287118740416981106688), (𝒜 150107357916784992318910065993182085120), (𝒜 155433325712329005362371799107636297728), (𝒜 160494473175547425257275530641074552832), (𝒜 165303287732996614493051339501480181760), (𝒜 169871925713957965395934611238645923840), (𝒜 174212173760582922843364125549095026688), (𝒜 178335420047935847224131482372148297728), (𝒜 182252633929963083558345425764866850816), (𝒜 185974352759581496746631111447930732544), (𝒜 189510674764646568954641642666816700416), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 46), ([(𝒝 409368971280956220394178324299031511039), (𝒝 392193129087079651360509545658764492799), (𝒝 374170189196589326556692919394615951359), (𝒝 355377960525738197611339074711196794879), (𝒝 335902057284526674907014907605486141439), (𝒝 315834351590299979289843802753371996159), (𝒝 295271304093593246892372373924825006079), (𝒝 274312233607065347549585977304793743359), (𝒝 253057586738226656919279832762343751679), (𝒝 231607265135061108409296862778050478079), (𝒝 210059061603323140663726774969245368319), (𝒝 188507247747326782659028722766913208319), (𝒝 167041345685780566725540398983492403199), (𝒝 145745105638173510276470103342349025279), (𝒝 124695700516397195472427770872133058559), (𝒝 103963138769435320184054415343390556159), (𝒝 83609888077030368517563296352315637759), (𝒝 63690695456523253515322347381535539199), (𝒝 44252584035716296230974055023965634559), (𝒝 25335003205230494585242324639164661759), (𝒝 6970106967799671656860795576799723519), (𝒜 10816865160918258868327100583908474880), (𝒜 28007129606749886129009177806828994560), (𝒜 44587845808123706545890081655813570560), (𝒜 60551569877062114668039941924774215680), (𝒜 75895693134818160864740818004350074880), (𝒜 90621880950838907680563999710663147520), (𝒜 104735524439437890251602644712187494400), (𝒜 118245214838809495896924314929368924160), (𝒜 131162247874418259973264249494354001920), (𝒜 143500163171122180252042643984015687680), (𝒜 155274321859597066099940485815179673600), (𝒜 166501523897109474113108270265915146240), (𝒜 177199665327809382558512928851157319680), (𝒜 187387434675189256335549598666388930560), (𝒜 197084046887855668390331985037738639360), (𝒜 206309012709446658698294136924096430080), (𝒜 215081940975704200293460263934613258240), (𝒜 223422371124127896877945107993172377600), (𝒜 231349633117979357364206227422644797440), (𝒜 238882731978249692238204994133017231360), (𝒜 246040254205222302572683208996736204800), (𝒜 252840293488306604299132745697932083200), (𝒜 259300393268234711856940139885614858240), (𝒜 265437503900478650740306147540404797440), (𝒜 271267952359960935163062937055846727680), (𝒜 276807422623847846632349851651795845120), (𝒜 282070945068017923330342535225336135680), (𝒜 277564228767744981838498681969560256512), (𝒜 263816788891205315928579140974595276800), (𝒜 249223775811375466257134419686595756032), (𝒜 233829654134956598883339491220668809216), (𝒜 217676673984871849380827441561874726912), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 46), ([(𝒝 140681203570838912574534832903809925119), (𝒝 134778660091257511328230084851426918399), (𝒝 128585008267219002178922828420695982079), (𝒝 122126987428655392268118228751498608639), (𝒝 115434019224373957930407131131223736319), (𝒝 108537675856836171527409944064667156479), (𝒝 101471106395381720752559278044469002239), (𝒝 94268442127632028877955628712150958079), (𝒝 86964201912197581617905976843740119039), (𝒝 79592717330275441300061682254731018239), (𝒝 72187595251411814031205867726003240959), (𝒝 64781232470888844937875380795038760959), (𝒝 57404393605200841628741250842204569599), (𝒝 50085859735728177398768215357485219839), (𝒝 42852151627085723147011758025793863679), (𝒝 35727327948967804235064002237410836479), (𝒝 28732855957045879498602131001473761279), (𝒝 21887549671999956264374961551546777599), (𝒝 15207568770500682199713894352216391679), (𝒝 8706470185637862118161350558776033279), (𝒝 2395303762713791177522128894883266559), (𝒜 3717256842744611328672739686497648640), (𝒜 9624756584049735117136155446534471680), (𝒜 15322782753392407204528766314012999680), (𝒜 20808777230364382694894789505098711040), (𝒜 26081843532594996837313328563502448640), (𝒜 31142553970627156087348890526348738560), (𝒜 35992761221393953106907021614199603200), (𝒜 40635417696568329933742324553592340480), (𝒜 45074405215157194119394723972786421760), (𝒜 49314376720726250114745503170208727040), (𝒜 53360611124241611794999451520388300800), (𝒜 57218881794898317098103748288021790720), (𝒜 60895338776316667476734696389387223040), (𝒜 64396404450656344133727605829067079680), (𝒜 67728682108069177508353990260246446080), (𝒜 70898876689794296730993154710558474240), (𝒜 73913726846795334276336466371773726720), (𝒜 76779947381066051578497320461585612800), (𝒜 79504181107981815473541497183608504320), (𝒜 82092959175271171109084334638843822080), (𝒜 84552668904430070467644812872279654400), (𝒜 86889528260623749775114628276787609600), (𝒜 89109566113967217553075511128458526720), (𝒜 91218607518570697306156088384888504320), (𝒜 93222263301448222316438601837093847040), (𝒜 95125923320989953091935029060551311360), (𝒜 96934752823018254730336996219200471040), (𝒜 98653691383465721120004379166900224000), (𝒜 100287453990078334470947246965742632960), (𝒜 101840533869328971606726120954826588160), (𝒜 103317206716683162123009757962871767040), (𝒜 104721536036339087012461005402842071040), (𝒜 106057379335808385517777072406805872640), (𝒜 107328394961839436731056586974969200640), (𝒜 108538049393129289348026562618641612800), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 36), ([(𝒝 280077733711000878837011520238664024063), (𝒝 268326547632617898497134104171490836479), (𝒝 255995803210188956799743823257876299775), (𝒝 243138734925209914836426453909774532607), (𝒝 229813917402512110257261507363370696703), (𝒝 216084206735796940813336868242593939455), (𝒝 202015598352880131077952724307728662527), (𝒝 187676043148714275057536604588239486975), (𝒝 173134263621007085927100339026015551487), (𝒝 158458609422820400140819018515876937727), (𝒝 143715987401840398110043810090306240511), (𝒝 128970895307388320905257343458069184511), (𝒝 114284581435949455482976940068039557119), (𝒝 99714345127038677506036377755213365247), (𝒝 85312985727413606219104535823092023295), (𝒝 71128400877363444641278905339353235455), (𝒝 57203329053421266175967040985960022015), (𝒝 43575226490963924112271703393666334719), (𝒝 30276264976303571489632422379332304895), (𝒝 17333434576339602312317634434266300415), (𝒝 4768734076635189610536272979749240831), (𝒜 7400568417893673349176734365262020608), (𝒜 19161621760104545253334489180611280896), (𝒜 30505640830369844322060830988614762496), (𝒜 41427532748131861104810937018522533888), (𝒜 51925512735152177864813436382224580608), (𝒜 62000720186287872570639149007982559232), (𝒜 71656843537119167960341823385281495040), (𝒜 80899760650141910035703720427185504256), (𝒜 89737199715352593236195278478767030272), (𝒜 98178424130105587487432787654856409088), (𝒜 106233943510343344081841197795780853760), (𝒜 113915251873169639839242913190598672384), (𝒜 121234593144821077388935615711216140288), (𝒜 128204753441670365470738218940152938496), (𝒜 134838879044057859376884316730950680576), (𝒜 141150318606240523241836774553894780928), (𝒜 147152487894093670162757821544565571584), (𝒜 152858755193337032540889802550185820160), (𝒜 158282345473821372937952380163985506304), (𝒜 163436261389831075423896845490403147776), (𝒜 168333219256578562681730775425671495680), (𝒜 172985598223143948927244552834771845120), (𝒜 177405400975286169331499043860024131584), (𝒜 181604224427962763599125304154001506304), (𝒜 185593238998219130432400029954592473088), (𝒜 189383175183695484018559100235276091392), (𝒜 192984316308014797003808243309648805888), (𝒜 196406496415794107846051787956866252800), (𝒜 199659102426172936691097844541042982912), (𝒜 202751079760825472804452523902450532352), (𝒜 205690940765862125503811373988564697088), (𝒜 208486775342548052720498925776444325888), (𝒜 200804938842475325774741984724482260992), (𝒜 183252479406768672425380804058417201152), (𝒜 165055331665399132570523933831256342528), (𝒜 146247617660653076392034999265614888960), (𝒜 126861627693626369722252990940591423488), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 36), ([(𝒝 35668706887153417565638239932811051007), (𝒝 34172159459935439351494284266763714559), (𝒝 32601803606664178436872017907099369471), (𝒝 30964418892039786065940716226741272575), (𝒝 29267464963412486060339709383003865087), (𝒝 27518946725537113436528308943618834431), (𝒝 25727268886419054743869394760882978815), (𝒝 23901085188441432634233452353785167871), (𝒝 22049147639822861217660584810235559935), (𝒝 20180160765941344562091700976107913215), (𝒝 18302645346750508991342329950648664063), (𝒝 16424815356581474584371515603827032063), (𝒝 14554470942578124635358477414972784639), (𝒝 12698909340828824820439060716145606655), (𝒝 10864854700370263533348496662343974911), (𝒝 9058406923788144924438291590185746431), (𝒝 7285008879289317111627071059501514751), (𝒝 5549430726440023151995228314759331839), (𝒝 3855769634982390420871797486085210111), (𝒝 2207462867751787731777542046248599551), (𝒝 607312033514929198115482618879279103), (𝒜 942483724781032061572803219293208576), (𝒜 2440287776496045227479137435477082112), (𝒜 3884981311316941570182331988088717312), (𝒜 5275915736221286597869459075535732736), (𝒜 6612863754554679426230102093333528576), (𝒜 7895970471537186493685669473397243904), (𝒜 9125705620074169227094357149881466880), (𝒜 10302817762901084694359678182366380032), (𝒜 11428291107295322630423219651198582784), (𝒜 12503305373617492606128914983483867136), (𝒜 13529198991758400060625506326512926720), (𝒜 14507435757934896631434688447589122048), (𝒜 15439574971453980934725721928327233536), (𝒜 16327244981099686522659537775662989312), (𝒜 17172120003575724399776236909019267072), (𝒜 17975900028487554962690683842242543616), (𝒜 18740293592298726519040264155009384448), (𝒜 19467003184738082961204036620538347520), (𝒜 20157713043845357337734172688187916288), (𝒜 20814079095131940875415930801301225472), (𝒜 21437720798002859241417421897030696960), (𝒜 22030214672784096584878936380030320640), (𝒜 22593089296112294169419291938361704448), (𝒜 23127821568542647689060020698939916288), (𝒜 23635834074891594977390130032998875136), (𝒜 24118493374970981076900150189358055424), (𝒜 24577109079692296824852046786630516736), (𝒜 25012933582990299899564783736297881600), (𝒜 25427162336081067473412883845547556864), (𝒜 25820934564205574543726783302985580544), (𝒜 26195334339183137837194060876413403136), (𝒜 26551391933264070110294084991619956736), (𝒜 26890085389721070328643654916218290176), (𝒜 27212342256048383508260308381782245376), (𝒜 27519041432976435452237002323808747520), (𝒜 27811015100922674121497324955633713152), (𝒜 28089050691284338134314951494219071488), (𝒜 28353892875846504341810103587543449600), (𝒜 28606245552603442374716985198883373056), (𝒜 28846773810043282478474178506432446464), (𝒜 29076105856061609240111766151979073536), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 29), ([(𝒝 142926129795796854847272737609554591743), (𝒝 136929396230298293609835366793168814079), (𝒝 130636908946687950137969607609885392895), (𝒝 124075833968880243652600251505671405567), (𝒝 117276062442881169708371231142978781183), (𝒝 110269670385901338431513180435881394175), (𝒝 103090335844949128997465778643311525887), (𝒝 95772734759104212495877822502295044095), (𝒝 88351936823115686961231878347500290047), (𝒝 80862821465832022887247087398276825087), (𝒝 73339531839834174720791716302476541951), (𝒝 65814981713628054895114888075072765951), (𝒝 58320426631370059636450089005240811519), (𝒝 50885106949757615624077556906886955007), (𝒝 43535966639622761787144123545410338815), (𝒝 36297448287893707512164868739276210175), (𝒝 29191361714877495436557513845884583935), (𝒝 22236821166780709234963935707392901119), (𝒝 15450244188994365538982430292276412415), (𝒝 8845404049938439819763686036352270335), (𝒝 2433526923286546292039578726717980671), (𝒜 3776575125211392308044858558217453568), (𝒜 9778344042188660571820213604152508416), (𝒜 15567296703865561771127033398365782016), (𝒜 21140834168519806896455115990733160448), (𝒜 26498045648125582999569770917887213568), (𝒜 31639512585895364177823249533157507072), (𝒜 36567117222932351860167748953665699840), (𝒜 41283859084142977888001093183236734976), (𝒜 45793681932824274960192962069803302912), (𝒜 50101312962084663726262262828156059648), (𝒜 54212115321334103047044910780734504960), (𝒜 58131954508549467580339990833045438464), (𝒜 61867078706930884721353121871427534848), (𝒜 65424012784071562053026402995605078016), (𝒜 68809465402403752581585980281581469696), (𝒜 72030248497548510408792945755619852288), (𝒜 75093208252775740035080250586944241664), (𝒜 78005166621814534789188652291703439360), (𝒜 80772872423046101627892727042522742784), (𝒜 83402961025263653393315131207394000896), (𝒜 85901921675914651857817551924132577280), (𝒜 88276071563605070195975079094407659520), (𝒜 90531535764398433944372418584630001664), (𝒜 92674232285951011975877411754458742784), (𝒜 94709861490284982162526157743899803648), (𝒜 96643899244682537188788507240334098432), (𝒜 98481593219593573455710687729652072448), (𝒜 100227961814441455367662163595152588800), (𝒜 101887795256587498542768421762710372352), (𝒜 103465658473355067320125298026156654592), (𝒜 104965895389799976737029971641418907648), (𝒜 106392634353659616844448299274309992448), (𝒜 107749794428784043414238016974899642368), (𝒜 109041092340143792917102837419598675968), (𝒜 110270049882915569727118145358250639360), (𝒜 111440001641858333123814554855209435136), (𝒜 112554102890373024561235741673871376384), (𝒜 106927902931653710547596663741602594816), (𝒜 86475317577507191605144318495927828480), (𝒜 65531159923210887583085955924143112192), (𝒜 44121211749039094806443348120150474752), (𝒜 22269825654226250286741015743495667712), (𝒜 0)], 29), ([(𝒝 1335741761445233002438049083516757475327), (𝒝 1279698213165145452703361096477531176959), (𝒝 1220890645507012542314040095603112804351), (𝒝 1159572943416062647342149404633507823615), (𝒝 1096024459954431501241725621768298692607), (𝒝 1030544967289673507107490007369448947711), (𝒝 963449209645936338426669322798897299455), (𝒝 895061257226563663763088352624353738751), (𝒝 825708860149077271834116229574086885375), (𝒝 755717990366924892249391714160770809855), (𝒝 685407738831739629621557539632918298623), (𝒝 615085707065949197531097016550895386623), (𝒝 545043999359133412971972412920026890239), (𝒝 475555886705309328144591142285681360895), (𝒝 406873178812827242563082757667282747391), (𝒝 339224308258462384686502475474468339711), (𝒝 272813102626683426400122474611534200831), (𝒝 207818197531098305557734200995940925439), (𝒝 144393026084536251820203749266362990591), (𝒝 82666308835482284532209808921835077631), (𝒝 22742962001975105050405738325175435263), (𝒜 35294659676207541991916605373065199616), (𝒜 91385266735982707509948257105285742592), (𝒜 145486961340594965547505170167252385792), (𝒜 197575454614392371327655164469288370176), (𝒜 247642234624646873113089455384078319616), (𝒜 295692735353107785475155712376322392064), (𝒜 341744547621343193944428633963710382080), (𝒜 385825704026945578357382947659487117312), (𝒜 427973061716614621005240295742603526144), (𝒜 468230799520759813985888606346413080576), (𝒜 506649039713383731473961809054552555520), (𝒜 543282599357052734305955966387348307968), (𝒜 578189871967672520196255014331378302976), (𝒜 611431836864732115984776886926853537792), (𝒜 643071191055328838430130010920113405952), (𝒜 673171596704654723078726067747349856256), (𝒜 701797036045442052653118743600974266368), (𝒜 729011264868907003872672600675393208320), (𝒜 754877355466764652957239852073702391808), (𝒜 779457319867272869219887146946476900352), (𝒜 802811804495464715268922696210432655360), (𝒜 824999847769633474459013884001113866240), (𝒜 846078692685876283359611309869779386368), (𝒜 866103647045379146140875400610534391808), (𝒜 885127984603047887577133389152912408576), (𝒜 903202881057961511737364130490308624384), (𝒜 920377379454805014017747488661806514176), (𝒜 936698380144794632556872997457729945600), (𝒜 952210651056247384166897311120227303424), (𝒜 966956854535596996119159324706082914304), (𝒜 980977587512977450777985883326252056576), (𝒜 994311432202057294533440940639493554176), (𝒜 1006995014916427814308670489722110345216), (𝒜 1019063070975418267312033066166482108416), (𝒜 1030548513947034038425560044288679608320), (𝒜 1041482507790769339619419227287277535232), (𝒜 1051894540679685572656996780302829355008), (𝒜 1061812499500880833328367554122062233600), (𝒜 1071262744221642921421301649055516983296), (𝒜 1080270181449084415097845729718408577024), (𝒜 1088858336665181903235547445669423742976), (𝒝 10685263212889174595386795299992240127), (𝒝 10685263212889174595386795299992240127)], 27), ([(𝒝 1335741761445233002438049083516757475327), (𝒝 1279698213165145452703361096477531176959), (𝒝 1220890645507012542314040095603112804351), (𝒝 1159572943416062647342149404633507823615), (𝒝 1096024459954431501241725621768298692607), (𝒝 1030544967289673507107490007369448947711), (𝒝 963449209645936338426669322798897299455), (𝒝 895061257226563663763088352624353738751), (𝒝 825708860149077271834116229574086885375), (𝒝 755717990366924892249391714160770809855), (𝒝 685407738831739629621557539632918298623), (𝒝 615085707065949197531097016550895386623), (𝒝 545043999359133412971972412920026890239), (𝒝 475555886705309328144591142285681360895), (𝒝 406873178812827242563082757667282747391), (𝒝 339224308258462384686502475474468339711), (𝒝 272813102626683426400122474611534200831), (𝒝 207818197531098305557734200995940925439), (𝒝 144393026084536251820203749266362990591), (𝒝 82666308835482284532209808921835077631), (𝒝 22742962001975105050405738325175435263), (𝒜 35294659676207541991916605373065199616), (𝒜 91385266735982707509948257105285742592), (𝒜 145486961340594965547505170167252385792), (𝒜 197575454614392371327655164469288370176), (𝒜 247642234624646873113089455384078319616), (𝒜 295692735353107785475155712376322392064), (𝒜 341744547621343193944428633963710382080), (𝒜 385825704026945578357382947659487117312), (𝒜 427973061716614621005240295742603526144), (𝒜 468230799520759813985888606346413080576), (𝒜 506649039713383731473961809054552555520), (𝒜 543282599357052734305955966387348307968), (𝒜 578189871967672520196255014331378302976), (𝒜 611431836864732115984776886926853537792), (𝒜 643071191055328838430130010920113405952), (𝒜 673171596704654723078726067747349856256), (𝒜 701797036045442052653118743600974266368), (𝒜 729011264868907003872672600675393208320), (𝒜 754877355466764652957239852073702391808), (𝒜 779457319867272869219887146946476900352), (𝒜 802811804495464715268922696210432655360), (𝒜 824999847769633474459013884001113866240), (𝒜 846078692685876283359611309869779386368), (𝒜 866103647045379146140875400610534391808), (𝒜 885127984603047887577133389152912408576), (𝒜 903202881057961511737364130490308624384), (𝒜 920377379454805014017747488661806514176), (𝒜 936698380144794632556872997457729945600), (𝒜 952210651056247384166897311120227303424), (𝒜 966956854535596996119159324706082914304), (𝒜 980977587512977450777985883326252056576), (𝒜 994311432202057294533440940639493554176), (𝒜 1006995014916427814308670489722110345216), (𝒜 1019063070975418267312033066166482108416), (𝒜 1030548513947034038425560044288679608320), (𝒜 1041482507790769339619419227287277535232), (𝒜 1051894540679685572656996780302829355008), (𝒜 1061812499500880833328367554122062233600), (𝒜 1071262744221642921421301649055516983296), (𝒜 1080270181449084415097845729718408577024), (𝒜 1088858336665181903235547445669423742976), (𝒜 1097049424720652552513792495403900338176), (𝒝 7812921544248232651313234689445068799)], 25)]⟩

set_option maxRecDepth 100000 in
def hd2_b : BCell2 := ⟨⟨(𝒜 11037301870769548383), (𝒜 11436981325699922002)⟩, [(𝒝 34741539391724847103), (𝒝 33281483098998964223), (𝒝 31754677551563276287), (𝒝 30167189918886920191), (𝒝 28525660514648326143), (𝒝 26837192041255927807), (𝒝 25109230353368743935), (𝒝 23349440782853472255), (𝒝 21565584085683798015), (𝒝 19765395877124898815), (𝒝 17956473040065789951), (𝒝 16146170062393311231), (𝒝 14341507628662783999), (𝒝 12549095106356969471), (𝒝 10775067877280055295), (𝒝 9025039808912687103), (𝒝 7304070573888372735), (𝒝 5616647030806937599), (𝒝 3966677489614323711), (𝒝 2357497405336715263), (𝒝 791884869692030975), (𝒜 727915806888820736), (𝒜 2200164124594274304), (𝒜 3623588664187027456), (𝒜 4997349103823224832), (𝒜 6320996331187863552), (𝒜 7594431821845102592), (𝒜 8817867268928045056), (𝒜 9991785265397497856), (𝒜 11116901665565835264), (𝒜 12194130092745555968), (𝒜 13224548917292564480), (𝒜 14209370907008303104), (𝒜 15149915647762235392), (𝒜 16047584748796641280), (𝒜 16903839779915825152), (𝒜 17720182837044314112), (𝒜 18498139596081070080), (𝒜 19239244689190158336), (𝒜 19945029223038582784), (𝒜 20617010250942251008), (𝒜 21256682009589186560), (𝒜 21865508735505399808), (𝒜 22444918883089383424), (𝒜 22996300576459849728), (𝒜 23520998138602061824), (𝒜 24020309553579032576), (𝒜 24495484730760757248), (𝒜 24947724452423008256), (𝒜 25378179898348142592), (𝒜 25787952653425180672), (𝒜 26178095114547625984), (𝒜 26549611223995908096), (𝒜 26903457465534251008), (𝒜 27240544068159143936), (𝒜 27561736370103779328), (𝒜 27867856302531149824), (𝒜 28159683958270853120), (𝒜 28437959217061560320), (𝒜 28703383402351427584), (𝒜 28956620949909667840), (𝒜 29198301071539175424), (𝒜 29429019400199995392), (𝒜 29649339605957214208)], [(𝒝 40101966418242699263), (𝒝 38417280367425748991), (𝒝 36586397019723005951), (𝒝 34623073050207191039), (𝒝 32542299461062230015), (𝒝 30360052673615495167), (𝒝 28093027938962767871), (𝒝 25758364081919623167), (𝒝 23373368579510501375), (𝒝 20955251489892204543), (𝒝 18520875855228436479), (𝒝 16086530989039288319), (𝒝 13667733630070292479), (𝒝 11279060410315046911), (𝒝 8934013548384747519), (𝒝 6644920232685076479), (𝒝 4422864872568520703), (𝒝 2277652321351499775), (𝒝 217799338137485311), (𝒜 1749449034046636032), (𝒜 3618081851987460096), (𝒜 5383267238050529280), (𝒜 7041283709441409024), (𝒜 8589441470044307456), (𝒜 10025996973439451136), (𝒜 11350063703580999680), (𝒜 12561521716896989184), (𝒜 13660928074051485696), (𝒜 14649429879557193728), (𝒜 15528681263396290560), (𝒜 16300765286368280576), (𝒜 16940960770944925696), (𝒜 17463209576726790144), (𝒜 17886512613613895680), (𝒜 18214073401008455680), (𝒜 18449214396744859648), (𝒜 18595335295440257024), (𝒜 18655876804237066240), (𝒜 18634289508601823232), (𝒜 18534007412457734144), (𝒜 18358425726207655936), (𝒜 18110882477965836288), (𝒜 17794643534725251072), (𝒜 17412890640051601408), (𝒜 16968712097745600512), (𝒜 16465095758933131264), (𝒜 15904923997540712448), (𝒜 15290970388977156096), (𝒜 14625897835028021248), (𝒜 13912257905450549248), (𝒜 13152491193197658112), (𝒜 12348928504224546816), (𝒜 11503792725698805760), (𝒜 10619201236399816704), (𝒜 9697168742437355520), (𝒜 8739610437055676416), (𝒜 7748345399278043136), (𝒜 6725100158293377024), (𝒜 5671512362583064576), (𝒜 4589134502952960000), (𝒜 3479437647108112384), (𝒜 2343815151309815808), (𝒜 1183586321315135488), (𝒜 0)], [((𝒜 10263923909728403456), (𝒜 10646487235773333504)), ((𝒜 10253036742856671232), (𝒜 10642529574019137536)), ((𝒜 10234914429804216320), (𝒜 10630666002486001664)), ((𝒜 10209591190135767040), (𝒜 10610924647639678976)), ((𝒜 10177114480387817472), (𝒜 10583352007450427392)), ((𝒜 10137544554908221440), (𝒜 10548012393584132096)), ((𝒜 10090953917710991360), (𝒜 10504987172250058752)), ((𝒜 10037426676587036672), (𝒜 10454373824542539776)), ((𝒜 9977057812506738688), (𝒜 10396284851022987264)), ((𝒜 9909952378541441024), (𝒜 10330846548207861760)), ((𝒜 9836224643269132288), (𝒜 10258197686607937536)), ((𝒜 9755997193562488832), (𝒜 10178488120450744320)), ((𝒜 9669400012009766912), (𝒜 10091877358714748928)), ((𝒜 9576569542994296832), (𝒜 9998533125493227520)), ((𝒜 9477647761089232896), (𝒜 9898629935558295552)), ((𝒜 9372781253645828096), (𝒜 9792347707673673728)), ((𝒜 9262120328832745472), (𝒜 9679870435369418752)), ((𝒜 9145818157934444544), (𝒜 9561384930663989248)), ((𝒜 9024029959928152064), (𝒜 9437079653249449984)), ((𝒜 8896912234412769280), (𝒜 9307143633645862912)), ((𝒜 8764622047318900736), (𝒜 9171765495995564032)), ((𝒜 8627316372789002240), (𝒜 9031132582779027456)), ((𝒜 8485151492855037952), (𝒜 8885430181972410368)), ((𝒜 8338282455702175744), (𝒜 8734840853962424320)), ((𝒜 8186862591914541056), (𝒜 8579543855030861824)), ((𝒜 8031043087830614016), (𝒜 8419714651838742528)), ((𝒜 7870972613609127936), (𝒜 8255524521222602752)), ((𝒜 7706797003807653888), (𝒜 8087140228390715392)), ((𝒜 7538658987235868672), (𝒜 7914723776623804416)), ((𝒜 7366697963147493376), (𝒜 7738432221366714368)), ((𝒜 7191049820029583360), (𝒜 7558417541698158592)), ((𝒜 7011846793583394816), (𝒜 7374826562232778752)), ((𝒜 6829217360306503680), (𝒜 7187800919164059648)), ((𝒜 6643286163287179264), (𝒜 6997477064290861056)), ((𝒜 6454173966553579520), (𝒜 6803986301289758720)), ((𝒜 6261997635024977920), (𝒜 6607454849451687936)), ((𝒜 6066870136676024320), (𝒜 6408003929883279360)), ((𝒜 5868900564447789056), (𝒜 6205749870247018496)), ((𝒜 5668194174667587584), (𝒜 6000804224298909696)), ((𝒜 5464852440064983040), (𝒜 5793273902935310336)), ((𝒜 5258973114817052672), (𝒜 5583261314031026176)), ((𝒜 5050650309525766144), (𝒜 5370864508518531072)), ((𝒜 4839974574667857920), (𝒜 5156177330627936256)), ((𝒜 4627032990403264512), (𝒜 4939289570576433152)), ((𝒜 4411909261601275904), (𝒜 4720287118046265344)), ((𝒜 4194683816691892224), (𝒜 4499252115327156224)), ((𝒜 3975433909184757760), (𝒜 4276263109015896064)), ((𝒜 3754233720966479872), (𝒜 4051395199417450496)), ((𝒜 3531154466336145408), (𝒜 3824720186926170112)), ((𝒜 3306264496275718144), (𝒜 3596306714984448000)), ((𝒜 3079629402150010880), (𝒜 3366220408964513792)), ((𝒜 2851312118383247360), (𝒜 3134524010855923712)), ((𝒜 2621373023709560832), (𝒜 2901277509523865600)), ((𝒜 2389870040527667200), (𝒜 2666538266185957376)), ((𝒜 2156858732091277312), (𝒜 2430361135325642752)), ((𝒜 1922392397434585088), (𝒜 2192798580673085440)), ((𝒜 1686522163646955520), (𝒜 1953900786622660608)), ((𝒜 1449297075446480896), (𝒜 1713715764785053696)), ((𝒜 1210764182052405248), (𝒜 1472289456043065344)), ((𝒜 970968620987318272), (𝒜 1229665827976904704)), ((𝒜 729953699228549120), (𝒜 985886967893852160)), ((𝒜 487760971222220800), (𝒜 740993171630063616)), ((𝒜 244430314112286720), (𝒜 495023028074184704)), ((𝒜 0), (𝒜 248013499848982528))], [(𝒜 301934848212205568), (𝒜 220924269620625408)], [(0, 8, 67), (8, 8, 72), (16, 8, 73), (24, 8, 67), (32, 8, 59), (40, 8, 45), (48, 8, 36), (56, 6, 29)], [27, 25], [([(𝒝 739750711369817966800555301414973210623), (𝒝 708673738945849240852793738373283971071), (𝒝 674899902401960161275761765241619218431), (𝒝 638682967602522390172759267457252720639), (𝒝 600299469728231227002763329552416505855), (𝒝 560044121734526463407673134423094591487), (𝒝 518224896645618297382915003963410481151), (𝒝 475157949976603783996539908264965439487), (𝒝 431162548326714381945941645188311023615), (𝒝 386556161234262276139275089111997743103), (𝒝 341649856922345484091309702193537351679), (𝒝 296744120188605543840205032674945925119), (𝒝 252125184341539904863090393262776647679), (𝒝 208061940780991115227753617181525409791), (𝒝 164803461478107183788783740752567992319), (𝒝 122577142922556129322284495075467591679), (𝒝 81587456376871510500570415328252657663), (𝒝 42015269460861581727889935618084438015), (𝒝 4017688650045519910599738909305864191), (𝒜 32271638601056682818101667951869427712), (𝒜 66741829961345758621109986130852315136), (𝒜 99303753020703387038471567180279316480), (𝒜 129888758538445920288989340982296182784), (𝒜 158447228534014887686965062235005648896), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 67), ([(𝒝 739750711370230091434438644109601144831), (𝒝 708673738945849240852793738373283971071), (𝒝 676151538457632862708621505619038306303), (𝒝 642349204821159159836796093783695425535), (𝒝 607396161122413567611840410449348657151), (𝒝 571443645022457857069477780185063358463), (𝒝 534650200914465361309042931824211263487), (𝒝 497179046514189608211950461956598530047), (𝒝 431162548326714381945941645188311023615), (𝒝 386556161234262276139275089111997743103), (𝒝 341649856922345484091309702193537351679), (𝒝 296744120188605543840205032674945925119), (𝒝 252125184341539904863090393262776647679), (𝒝 208061940780991115227753617181525409791), (𝒝 164803461478107183788783740752567992319), (𝒝 122577142922556129322284495075467591679), (𝒝 81587456376871510500570415328252657663), (𝒝 42015269460861581727889935618084438015), (𝒝 4017688650045519910599738909305864191), (𝒜 32271638601056682818101667951869427712), (𝒜 66741829961345758621109986130852315136), (𝒜 99303753020703387038471567180279316480), (𝒜 129888758538445920288989340982296182784), (𝒜 158447228534014887686965062235005648896), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 67), ([(𝒝 651249698267113465016258394946134867967), (𝒝 623880121767655903614015146485516075007), (𝒝 595259292941720559555291762825201975295), (𝒝 565500944293833470058939789365806628863), (𝒝 534729552239121672375261374030333083647), (𝒝 503078260929553150743868905457908187135), (𝒝 470686647099058749981279549780196851711), (𝒝 437698401705284786980894848404162609151), (𝒝 431162548326714381945941645188311023615), (𝒝 386556161234262276139275089111997743103), (𝒝 341649856922345484091309702193537351679), (𝒝 302669040157955036193943214184195948543), (𝒝 268839627701898351799154225633558527999), (𝒝 235239846726162405584232695012863770623), (𝒝 201984708413863696961213411317180792831), (𝒝 169179447868768320556680691709240147967), (𝒝 81587456376871510500570415328252657663), (𝒝 42015269460861581727889935618084438015), (𝒝 4017688650045519910599738909305864191), (𝒜 32271638601056682818101667951869427712), (𝒜 66741829961345758621109986130852315136), (𝒜 99303753020703387038471567180279316480), (𝒜 129888758538445920288989340982296182784), (𝒜 158447228534014887686965062235005648896), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 72), ([(𝒝 722365879358814791290740799959478566911), (𝒝 692007557123401030529940795900687286271), (𝒝 660261346356874027593949143465474392063), (𝒝 627253399103314936665878407225200869375), (𝒝 593121784547725967144798082968460460031), (𝒝 558014186125007365805462171024174874623), (𝒝 522085422287148083811409228284410462207), (𝒝 485494874981275747854658826592130695167), (𝒝 448403910266913778129152935403032936447), (𝒝 410973371463651590737561236052113358847), (𝒝 373361217288477316615212984085990342655), (𝒝 335720366443400925277565755898248298495), (𝒝 298196797001395013417406538765565951999), (𝒝 260927934696531329764388008814985609215), (𝒝 224041349882622110576320154258047500287), (𝒝 187653769290556729387432493990818086911), (𝒝 81587456376871510500570415328252657663), (𝒝 42015269460861581727889935618084438015), (𝒝 4017688650045519910599738909305864191), (𝒜 32271638601056682818101667951869427712), (𝒜 66741829961345758621109986130852315136), (𝒜 99303753020703387038471567180279316480), (𝒜 129888758538445920288989340982296182784), (𝒜 158447228534014887686965062235005648896), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 72), ([(𝒝 579369536788210662129860924557074890751), (𝒝 555020813248263083217229826558433165311), (𝒝 529558941429359577659593937861207916543), (𝒝 503085100876980697583245108395372445695), (𝒝 475710029213216870553195229657035702271), (𝒝 447552175115828728589265536885985378303), (𝒝 418735709863358280423161047119212576767), (𝒝 389388464860247967003436295608680316927), (𝒝 359639862857254519449472379801261047807), (𝒝 329618907344477322393155563374099038207), (𝒝 299452288232539376438002060056986648575), (𝒝 269262653116075702662903168589906313215), (𝒝 239167082896795611455785372160622591999), (𝒝 209275799120548695416362355857173774335), (𝒝 179691118880248738998892510407659880447), (𝒝 150506662201340751097281688436580810751), (𝒝 121806807042927881405075443957700231167), (𝒝 93666378793698411180004120659283148799), (𝒝 66150554638159729683876125971060883455), (𝒝 39314958508565067495424541462030712831), (𝒝 13205919431778130976071341962887692287), (𝒜 12139135203618693803801009811166855168), (𝒜 36691179839539546607219259155102564352), (𝒜 60429011570543947882387153278130454528), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 73), ([(𝒝 672587200074358814523109604769100988415), (𝒝 644320888590494111677323214505845456895), (𝒝 614762328832132639046417332910688305151), (𝒝 584028979628015745051855021612904480767), (𝒝 552249395730258261141680430006010904575), (𝒝 519561083616969435696437307686866911231), (𝒝 486108193104909055239987865081289375743), (𝒝 452039123032704604603693568159356289023), (𝒝 417504119624967668665348853379381592063), (𝒝 382652942388707817458156660857465995263), (𝒝 347632665008081736944135238483923959807), (𝒝 312585668462815633460838650176946044927), (𝒝 277647871386635726552740250188251135999), (𝒝 242947229421327760802260118497696677887), (𝒝 208602521968763855205711321883878621183), (𝒝 174722432048651976674748427173852348415), (𝒝 141404913612067605746784453206887890943), (𝒝 108736831078827008407350120882267750399), (𝒝 76793848316726153400216142294022094847), (𝒝 45640538870757970106659094665212461055), (𝒝 15330685876696510639951814534998523903), (𝒜 14092261397082341846726562638089682944), (𝒜 42594607325241108181345183119458697216), (𝒜 70151737560807543967905964274770509824), (𝒜 184947000252824096021896188559701835776), (𝒜 209371720360258690765033739949839482880), (𝒜 231719176287943367215140459613041721344), (𝒜 251999643991381682450535279150797684736), (𝒜 270234283813945293911015266318127464448), (𝒜 286453609068080075622657610495253544960), (𝒜 300696045443244461761508342301842210816), (𝒜 312505567704374304783729977682596724736), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 73), ([(𝒝 487204703176034147771179613141732425727), (𝒝 466729321106831667026247488299302125567), (𝒝 445317867942407130487838664932789846015), (𝒝 423055427808337127379776467972437049343), (𝒝 400035122428970635325692363454973739007), (𝒝 376356557926524359611258972312914886655), (𝒝 352124152685230957471969941193387671551), (𝒝 327445402970432943072727544819500449791), (𝒝 302429143245910052580298780531450970111), (𝒝 277183855409849346628643072083557875711), (𝒝 251816075820103966138321932185883377663), (𝒝 226428941561289482358809466603646746623), (𝒝 201120908562381876146076066395455487999), (𝒝 175984664567764374671963455862870114303), (𝒝 151106250291899184063547148335759491071), (𝒝 126564392892173838651816299450207305727), (𝒝 102430047667252025634829714529716273151), (𝒝 78766136947306640747571352985350963199), (𝒝 55627469673463251222071891817853353983), (𝒝 33060821244982839548078877542971342847), (𝒝 11105150768874543649138852711819640831), (𝒜 10208068233064094586993789507471409152), (𝒜 30854427524787158098604369608471216128), (𝒜 50816097112489890523119250560560136192), (𝒜 70081292580119461276179757846782541824), (𝒜 88643715714184046838365614908704292864), (𝒜 106501984838184564215602111726321926144), (𝒜 123659068671754158653083609541369659392), (𝒜 140121734950702509876472120473123028992), (𝒜 155900022596559406655835164703455182848), (𝒜 171006743982713422921920334365538123776), (𝒜 185457021844609247548241215025955471360), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 67), ([(𝒝 596133121605171074192268450415501115391), (𝒝 571079887616660094866488648260126769151), (𝒝 544881297312002319980301413995327258623), (𝒝 517641457784270478158000565133735100415), (𝒝 489474310758295075938155742366701453311), (𝒝 460501732127680893209762922045934403583), (𝒝 430851485965598404466236874524907798527), (𝒝 400655102373875007182633265917107109887), (𝒝 370045748844959552003487131948042682367), (𝒝 339156161479678513746319459866554400767), (𝒝 308116695857847572978051200635839184895), (𝒝 277053548282179600464695461500038414335), (𝒝 246087187294744030837445536390316031999), (𝒝 215331023611885593668903689266036473855), (𝒝 184890334788117061554547353490510839807), (𝒝 154861449667931496129673205801541435391), (𝒝 125331187617831457407266518470049660927), (𝒝 96376539038073994299166668572380364799), (𝒝 68064566961819632451639257692557541375), (𝒝 40452504754415632638279722174431363071), (𝒝 13588021935316358228174301748367720447), (𝒜 12490371175945626846528796106243964928), (𝒜 37752809190444323102103888969955540992), (𝒜 62177475713970601072887236048860479488), (𝒜 85749951590301065844355514903755227136), (𝒜 108462530461830914128835677031755677696), (𝒜 130313521739123965446607910142912495616), (𝒜 151306557883218753730153897750364684288), (𝒜 171449919749058023162253931497744498688), (𝒜 190755890743575429799643004776661123072), (𝒜 209240147809324095761136787330133131264), (𝒜 226921194797824917045480288162980823040), (𝒜 322139357767432803404859986449168072704), (𝒜 329947920554513273175074427919799418880), (𝒜 335990350568163507253551350397408378880), (𝒜 340327936337750180094101646606931591168), (𝒜 343023391159804615392010090554834550784), (𝒜 344140184878415590483971721517691043840), (𝒜 343741969560588755455729973510811942912), (𝒜 341892091397843608594307092305573576704), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 67), ([(𝒝 379714772632962514697750730336706232319), (𝒝 363756788245091966288961360424253521919), (𝒝 347069254202274623436782562331108311039), (𝒝 329718482876265887209046187940627087359), (𝒝 311777050935882490016408008247497195519), (𝒝 293322588822300000139834534253968752639), (𝒝 274436477529521833277613958123885690879), (𝒝 255202496872659251330087406283501076479), (𝒝 235705469624151339738936225427651297279), (𝒝 216029943775912717980539506849512161279), (𝒝 196258951015929232371072399422164828159), (𝒝 176472873726348532681771826239043010559), (𝒝 156748445917416767686973317678366719999), (𝒝 137157906025164844958649821762955509759), (𝒝 117768311962039454829105054329004359679), (𝒝 98641021642840212780310198525173432319), (𝒝 79831335796241429488449773842076794879), (𝒝 61388294462578069821913104916676607999), (𝒝 43354614316139356716895528924699688959), (𝒝 25766750896002429560493072282938245119), (𝒝 8655067924774073227823546953189294079), (𝒜 7955904946876485979695768706880634880), (𝒜 24047144569664914587117552941735608320), (𝒜 39604754706548578832754009625308692480), (𝒜 54619550887769812977062997704373698560), (𝒜 69086624448267603575927402129428316160), (𝒜 83004898545034726937595515311080079360), (𝒜 96376686921541150060325957097991700480), (𝒜 109207264176425720619658209718152724480), (𝒜 121504454386059857777435950911187845120), (𝒜 133278243183620778948926900186581565440), (𝒜 144540416838850001167319421218612838400), (𝒜 155304230545905412872357861201878712320), (𝒜 165584106988904240392721431465935503360), (𝒜 175395365343221866008894330584327782400), (𝒜 184753980135481045946184864284970844160), (𝒜 193676368830838507426393194851425320960), (𝒜 202179206616612631219593430440502886400), (𝒜 210279266569456206027366742933509242880), (𝒜 217993283233379583946172556213191966720), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 59), ([(𝒝 499430537546028483465700402209472118783), (𝒝 478441349620255742862910082157908066303), (𝒝 456492600985769696822000563259072053247), (𝒝 433671510855144317944757986253007224831), (𝒝 410073537733902322885311259133947674623), (𝒝 385800787243843488184273809092187783167), (𝒝 360960298026891927804762137856684589055), (𝒝 335662263841921936719699176715794251775), (𝒝 310018250226775640513653724891616116735), (𝒝 284139461306479725355217148111577153535), (𝒝 258135106844659082967442498568734113791), (𝒝 232110912030899729579614013772552732671), (𝒝 206167803431001464539292454107480063999), (𝒝 180400794680299656077527983483846131711), (𝒝 154898085584737429040164580186564591615), (𝒝 129740378867989683222253702570032758783), (𝒝 105000410369268012405109257612721913855), (𝒝 80742681381308385055340171477227929599), (𝒝 57023376211754441290705481863897546751), (𝒝 33890444034012255347001964887376134143), (𝒝 11383821588488983698494934828655312895), (𝒜 10464227811659027656197744578166521856), (𝒜 31628683434141026992504900322259369984), (𝒜 52091267862231966033716691989195390976), (𝒜 71839900963688530391799148656325558272), (𝒜 90868126478689548867632353208426299392), (𝒜 109174528059174024995757576579534815232), (𝒜 126762148921335357197282525746431000576), (𝒜 143637926629428085526380059484672229376), (𝒜 159812152020021152679370304540475654144), (𝒜 175297958978085254221276755715348758528), (𝒜 190110849726491129603081112723212206080), (𝒜 204268258532274657961733951032639094784), (𝒜 217789155236486731345026979148209324032), (𝒜 230693688815527286883270163423958138880), (𝒜 243002870214961927548660604864133332992), (𝒜 254738292967724630353398800923232305152), (𝒜 265921889583073205180630652113576263680), (𝒜 276575721321966546329501435131336851456), (𝒜 286721798764221511561948403755923800064), (𝒜 338653180967558048545877883148960792576), (𝒜 334086814020066449571579064554941841408), (𝒜 328253235167967012972061150270143332352), (𝒜 321211137220524399380062342886434275328), (𝒜 313017489327572229996955906176180027392), (𝒜 303727407614160011250868747996311322624), (𝒜 293394062494434968451153513247269715968), (𝒜 282068617404132591495990708703001051136), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 59), ([(𝒝 260855717405397417008156669936586981375), (𝒝 249892932268075786520610231102688198655), (𝒝 238428962524992294499044360053453750271), (𝒝 226509363320570645006321590499276750847), (𝒝 214183993233869553348550288113334747135), (𝒝 201506182674672482511103467174234161151), (𝒝 188531838600264039633038120656132112383), (𝒝 175318515905396935803286951961468862463), (𝒝 161924485973624373432146427317955067903), (𝒝 148407831420308258127936550911401263103), (𝒝 134825593193280938843139633968775692287), (𝒝 121232992225392842609642524986319044607), (𝒝 107682743098047681318227022022967295999), (𝒝 94224472031801537961801412163212935167), (𝒝 80904246341174983397065441341262004223), (𝒝 67764217567369771561917570342899941375), (𝒝 54842376097621435269500917888355139583), (𝒝 42172411363643320502518682216719974399), (𝒝 29783668783417515654027403101080649727), (𝒝 17701192512412156377395325530502332415), (𝒝 5945841761841938985764802994209030143), (𝒜 5465532136493070147990204206320451584), (𝒜 16519860696425040505046394322525618176), (𝒜 27207597508005640740450291199470731264), (𝒜 37522433042029537811276240172517163008), (𝒜 47460995153301761453512578827380850688), (𝒜 57022544074303564525670767593886056448), (𝒜 66208669296032532464602109765866225664), (𝒜 75022994352022589997951528153974308864), (𝒜 83470894211071366653693114707047612416), (𝒜 91559228784074949772801828041042952192), (𝒜 99296094979740994041865843810364293120), (𝒜 106690598825621253616846751133782245376), (𝒜 113752648389253430374567721176188059648), (𝒜 120492767607999495540092183236648632320), (𝒜 126921930631149180908128160607358681088), (𝒜 133051415897046458427410884402587107328), (𝒜 138892678893505625474155323825082859520), (𝒜 144457242356165909323470947864474025984), (𝒜 149756602549586635278445730840283447296), (𝒜 154802150219197971870581888787207421952), (𝒜 159605104792522485677390525998185840640), (𝒜 164176460441843014570362532843489329152), (𝒜 168526942670502926707136935072372883456), (𝒜 172666974163252935425201739876513349632), (𝒜 176606648725459330862987728501191213056), (𝒜 180355712228199392969082206531872620544), (𝒜 183923549575283098120679227375340224512), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 45), ([(𝒝 387942185751404655368013445411643588607), (𝒝 371638434120436692460199595247663054847), (𝒝 354589325426345413872843947434496229375), (𝒝 336862608854296223984895727195949891583), (𝒝 318532433617236743676587445522098290687), (𝒝 299678112202331138294402050778428604415), (𝒝 280382788914114601989618105492514537471), (𝒝 260732058854328220073454987992851546111), (𝒝 240812582680163016613415955243185733631), (𝒝 220710740314519579513461111417294815231), (𝒝 200511362522080835493463706357259567103), (𝒝 180296573358252989536138049407013617663), (𝒝 160144769455987523197060820362067967999), (𝒝 140129754466837867121414352523329798143), (𝒝 120320039270552282860620112681806856191), (𝒝 100778311245384341570136452109443268607), (𝒝 81561069340286694860926033521721475071), (𝒝 62718416163343207968399399735997235199), (𝒝 44293993946002722390820979495218970623), (𝒝 26325048122290007213484034326085500927), (𝒝 8842600316236033603458528965717655551), (𝒜 8128288328948063916655043337175171072), (𝒜 24568182482732300693572046678296363008), (𝒜 40462884813433587510774617589533376512), (𝒜 55803011848167658664116821789050404864), (𝒜 70583548564106493161718032543256674304), (𝒜 84803394785907855161198585371514896384), (𝒜 98464914389732745825288328882486771712), (𝒜 111573496260798159000002344524879757312), (𝒜 124137134002481617794477431280975740928), (𝒜 136166029610175663815961283789362036736), (𝒜 147672224730860936126526110538095656960), (𝒜 158669261763634825279918875803132100608), (𝒜 169171875893968366967175700418851241984), (𝒜 179195718223181181001101044601124290560), (𝒜 188757109403565524511274478768702357504), (𝒜 197872822623252149193296358754876391424), (𝒜 206559894376689902240334930621140828160), (𝒜 214835461168664570437514585308001206272), (𝒜 222716620136419229548585513000493907968), (𝒜 230220311490133938179366885915220770816), (𝒜 237363220657597191820764575259814789120), (𝒜 244161698069109520216933511390786748416), (𝒜 250631694593034846557809027539689013248), (𝒜 256788710748755330659259934693188960256), (𝒜 262647757949305336901038833400228610048), (𝒜 268223330163095362349820778717225418752), (𝒜 273529384531388485905130799480539447296), (𝒜 269800194210984512189757096985800736768), (𝒜 256635861069288778814159819531005984768), (𝒜 242620638972635969075575536696785108992), (𝒜 227797523701967116615200011588160454656), (𝒜 212207520287967494655106892836278108160), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 45), ([(𝒝 133573742403652011485050554876956770303), (𝒝 127960140169726486792883165014391783423), (𝒝 122089901416223854277238666598377586687), (𝒝 115986353104066945930917530595378593791), (𝒝 109675025810319751986036990548685881343), (𝒝 103183227897204698828404365585922654207), (𝒝 96539587073499587525474562543752052735), (𝒝 89773574890613123614704005526958637055), (𝒝 82915029785109622219380754505915170815), (𝒝 75993693532939596019775726581884911615), (𝒝 69038774513923132799620827592158871551), (𝒝 62078549151261603746959331512740216831), (𝒝 55140010466182881186616670613929983999), (𝒝 48248570054288388164100834642804867071), (𝒝 41427817138249582324847421086914052095), (𝒝 34699335830396460490258743194816610303), (𝒝 28082579483137349254999954319302721535), (𝒝 21594799102193585322483197775813017599), (𝒝 15251021298218962504274555240880013311), (𝒝 9064070177982123731650951761272766463), (𝒝 3044626906278874871063738573207371775), (𝒜 2798679626271061124351426715541569536), (𝒜 8459157572456704302886624701399957504), (𝒜 13931918598926570731892347614848352256), (𝒜 19213731849032608898220279208117010432), (𝒜 24302870582574907235750337940555825152), (𝒜 29198955994300621112304694512626696192), (𝒜 33902801998749083557534506716659449856), (𝒜 38416264061998115880076151585459142656), (𝒜 42742094489823276206170725791997886464), (𝒜 46883805967244697495720901795924410368), (𝒜 50845544596209999071932304832572948480), (𝒜 54631973207921873218095887018365026304), (𝒜 58248165326066757612560885389818068992), (𝒜 61699509836547718252103188809546465280), (𝒜 64991626160724984540957577700549066752), (𝒜 68130289534169613237203198744526323712), (𝒜 71121365852379831483230716111701934080), (𝒜 73970755445765754637315618002368987136), (𝒜 76684345089960002123346974749159849984), (𝒜 79267967528484581276094852826459537408), (𝒜 81727367779837540716167835610052034560), (𝒜 84068175518350177162657685352069726208), (𝒜 86295882843773979227351377470369562624), (𝒜 88415826794613963205129945077019312128), (𝒜 90433176003443261809787530725528961024), (𝒜 92352920939651329407694218517991653376), (𝒜 94179867235778888293676326903137435648), (𝒜 95918631641261776651517268976316973056), (𝒜 97573640194623361444672263253961736192), (𝒜 99149128252695206010865532855514038272), (𝒜 100649142055051620110138587532895453184), (𝒜 102077541543707325626014391087080144896), (𝒜 103438004192895550222064491234651537408), (𝒜 104734029637221844659247748314862452736), (𝒜 105968944915967606213894641448782921728), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 36), ([(𝒝 265753334072841519011837309718989111295), (𝒝 254584720519166979579901206894452146175), (𝒝 242905512521590703878927989885487808511), (𝒝 230762120531204911951228331003119403007), (𝒝 218205339231556431775588321298802016255), (𝒝 205289500321211794076063687133198548991), (𝒝 192071560421417533444195242489008881663), (𝒝 178610155031233744405413855389856825343), (𝒝 164964649590737150625850263562128195583), (𝒝 151194217227653790116007611100806774783), (𝒝 137356969844670324488186168478424629247), (𝒝 123509165158357354150937578407584595967), (𝒝 109704507476604435756890578135023615999), (𝒝 95993554761879829762994896239725641727), (𝒝 82423239251465488177030952249725026303), (𝒝 69036503889921318417591606714665271295), (𝒝 55872052341368551151090694696797732863), (𝒝 42964206563132457434298644894738022399), (𝒝 30342862939107054781697654922294591487), (𝒝 18033535833634805266191068155541979135), (𝒝 6057476093665021151396510541098778623), (𝒜 5568148561980648782214732737218084864), (𝒜 16830024283772932488447523061388804096), (𝒜 27718425426065917418502912847741190144), (𝒜 38226923997020186339515829045709242368), (𝒜 48352084538760961931111826701993115648), (𝒜 58093153394490910839755929652568260608), (𝒜 67451749898209259246529844050913132544), (𝒜 76431565615994540484136143059622559744), (𝒜 85038076432725626613723070587664859136), (𝒜 93278271055455637812686184012769656832), (𝒜 101160398413922995572481852922417643520), (𝒜 108693735503112160791737358029523255296), (𝒜 115888376416449773009089050028758007808), (𝒜 122755042680262092953478710399042846720), (𝒜 129304914485619370043791226807200514048), (𝒜 135549482025732080967073749964148441088), (𝒜 141500415867419158497901348634146897920), (𝒜 147169455087915415977636049262701707264), (𝒜 152568311796376107560283590042757103616), (𝒜 157708590601685223287593560419222945792), (𝒜 162601721578292221921843004300528189440), (𝒜 167258905316196036464316277609560276992), (𝒜 171691068692144703719696812031634046976), (𝒜 175908830078815819907387385988169859072), (𝒜 179922472794728354319707284773930008576), (𝒜 183741925691578534458583483475531137024), (𝒜 187376749876564858439308777027169943552), (𝒜 190836130662107826075627223687672889344), (𝒜 194128873929312161492076019902849220608), (𝒜 197263406186103163108337883517212950528), (𝒜 200247777679767313287140281221870780416), (𝒜 203089668006917547354113546289628053504), (𝒜 195889687475087462040715083356426993664), (𝒜 178881190031317793264174946347982520320), (𝒜 161217357036286943206677203850945888256), (𝒜 142931744575186911697430233668466507776), (𝒜 124056201490101520097705300221476470784), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 36), ([(𝒝 33891133990925506930268373774657126399), (𝒝 32466817040167323434677061066057318399), (𝒝 30977384726797912118853176310680780799), (𝒝 29428755707762945019152825893204787199), (𝒝 27827407754760444767231377156761190399), (𝒝 26180269709840491384595013700472012799), (𝒝 24494605167603209839567213656906137599), (𝒝 22777891827480682377252890927012249599), (𝒝 21037700477215195734479911356307865599), (𝒝 19281577379236238837800614101621145599), (𝒝 17516933459496226830022830575530803199), (𝒝 15750943182304213797253235617248051199), (𝒝 13990455379494896507701621581414399999), (𝒝 12241917634073387312181616307286835199), (𝒝 10511315145614945627708256255842713599), (𝒝 8804124365028916564869284884801126399), (𝒝 7125281113990872675014439912184217599), (𝒝 5479162421517589187631903838044159999), (𝒝 3869580929719206388715062117479219199), (𝒝 2299790448161803557062020958676582399), (𝒝 772501066274333578133393146223001599), (𝒜 710097841872195448351547822021017600), (𝒜 2146308380520780894916056990508646400), (𝒜 3534890252307388418737584733788569600), (𝒜 4875023704834621744277023905493811200), (𝒜 6166270619184573542105321961632563200), (𝒜 7408534882608213933728826012152627200), (𝒜 8602023006401949808882629381560729600), (𝒜 9747205770588317540635644935117209600), (𝒜 10844781506756631708876107418068582400), (𝒜 11895641474495363558801033143307468800), (𝒜 12900837647748779563769595185594368000), (𝒜 13861553108118276795042929412826726400), (𝒜 14779075140574456574221455581197107200), (𝒜 15654771045687895906433743085109248000), (𝒜 16490066616873107946740922379875123200), (𝒜 17286427181664125254984759738839859200), (𝒜 18045341070377443832985319876067328000), (𝒜 18768305350362690359677385187105177600), (𝒜 19456813649769750118309471122253414400), (𝒜 20112345887396149056320793081597132800), (𝒜 20736359723918259658244532937424896000), (𝒜 21330283554196133659408583835307212800), (𝒜 21895510866839281937633547919976038400), (𝒜 22433395807384344713969469724871884800), (𝒜 22945249792401178562069864328357478400), (𝒜 23432339033824195719508733556529561600), (𝒜 23895882845669893474474415784512716800), (𝒜 24337052617396386191369158818109849600), (𝒜 24756971350141061532550439514616627200), (𝒜 25156713664134624138862837802152755200), (𝒜 25537306195638847029063071096530534400), (𝒜 25899728312377236957634142219639193600), (𝒜 26244913085249386292353604908797132800), (𝒜 26573748462614019448027402697546137600), (𝒜 26887078600905251762697130826583244800), (𝒜 27185705312007761435468466485618278400), (𝒜 27470389593593964591527390234017792000), (𝒜 27741853214583704952082128607117312000), (𝒜 28000780331389409647970560365717094400), (𝒜 28247819115683290841423117910278144000), (𝒜 28483583377385516984215738996123238400), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 29), ([(𝒝 135763042291946657385485534420967358463), (𝒝 130057432014205721024047798638172176383), (𝒝 124090978893896855797917406663916126207), (𝒝 117887392225416700849627342643996393471), (𝒝 111472621037004668171996937694010671103), (𝒝 104874421280306728169263268361066774527), (𝒝 98121889877873550325247541286772146175), (𝒝 91244981425633263516278264451664183295), (𝒝 84274023417989407979189276688783507455), (𝒝 77239245104445265261928304329418080255), (𝒝 70170333595906289799173350807025221631), (𝒝 63096028771707087850537290917700698111), (𝒝 56043766073998203292496062624825343999), (𝒝 49039373599426926873385720536945917951), (𝒝 42106827202660123801372662545761959935), (𝒝 35268064763870651825038882630180798463), (𝒝 28542858479735839179087227175856766975), (𝒝 21948742103351012892033192193268121599), (𝒝 15500988534471655510316812240045473791), (𝒝 9212632069496578633506358150010241023), (𝒝 3094528939611684832742375832541986815), (𝒜 2844550535350271099147404407761534976), (𝒜 8597804827487420050409723070894833664), (𝒜 14160265482703977836133165514931306496), (𝒜 19528648689976494071348684500827635712), (𝒜 24701199407493836653313512707018719232), (𝒜 29677532621310622920728113147514191872), (𝒜 34458475586185438414591700117640708096), (𝒜 39045914179649761503259124385391312896), (𝒜 43442645818311702814467106307020161024), (𝒜 47652240760789198322924470232665817088), (𝒜 51678913064455592797589622385992007680), (𝒜 55527401985233343743374282431569854464), (𝒜 59202864202859173123860330881243676672), (𝒜 62710776928135137655538580015525396480), (𝒜 66056851685841905866456686699932024832), (𝒜 69246958368796510158905739159841800192), (𝒜 72287059015677176393595592786606817280), (𝒜 75183150664468991743613534226220056576), (𝒜 77941216576214080465157279575487545344), (𝒜 80567185094247043246268853747059785728), (𝒜 83066895399048139401676201787350056960), (𝒜 85446069436417315511149105039464726528), (𝒜 87710289322700310437328175330265923584), (𝒜 89864979571512087959340653454450229248), (𝒜 91915393530329409081766043498770857984), (𝒜 93866603463315762828691467471647932416), (𝒜 95723493768273630761065212677160173568), (𝒜 97490756864069401423290133219739959296), (𝒜 99172891332867657675175419948010831872), (𝒜 100774201949830776770939488943474737152), (𝒜 102298801273194870129755355728308076544), (𝒜 103750612510182847912910159561134964736), (𝒜 105133373409553328274488376130931785728), (𝒜 106450640965610805282736599399898546176), (𝒜 107705796748464337712588568134940622848), (𝒜 108902052702005767559176078704701865984), (𝒜 110042457274221874093206656704755793920), (𝒜 104620937063449604199539049452133154816), (𝒜 84654589695803543680417709539983360000), (𝒜 64184295796633478315046698900776812544), (𝒜 43235758252295000771162870307228745728), (𝒜 21833313958443664715420612254769348608), (𝒜 0)], 29), ([(𝒝 1281736571771694527960538473763992240127), (𝒝 1227870002241447491295964894798930771967), (𝒝 1171540819873715203044792174080809762815), (𝒝 1112972863713395648332250290318993260543), (𝒝 1052411118094479136983678111998340497407), (𝒝 990117626484085861500230728459491475455), (𝒝 926367092432825735517223469263358001151), (𝒝 861442316771068805612015850036911931391), (𝒝 795629620857345240483515961030540787711), (𝒝 729214398521753864200532853913458573311), (𝒝 662476925273117893580716137005516324863), (𝒝 595688533823120790447444645496513101823), (𝒝 529108241714191071162946476612517887999), (𝒝 462979891567215923883822438035440533503), (𝒝 397529839018068036434868027055692316671), (𝒝 332965199220105789982187725859091120127), (𝒝 269472641145663326821006672012878282751), (𝒝 207217700659312451114583018316182323199), (𝒝 146344568947720214826292051165193437183), (𝒝 86976302581361393918306207223406133247), (𝒝 29215395054103465861672670498685714431), (𝒜 26855353193771720637714808827126218752), (𝒜 81171729053095586114238585737500950528), (𝒜 133686825433306318559698909891282337792), (𝒜 184369639930417622883552683387753857024), (𝒜 233203603224559080377826294157818200064), (𝒜 280185080405624759069689907723678777344), (𝒜 325321881571711688341172708090411220992), (𝒜 368631811260499425891971981948162670592), (𝒜 410141279834576830778403440475921973248), (𝒜 449883994044794779125631233555825688576), (𝒜 487899738735097362167092633023136399360), (𝒜 524233257139992663069821259569722032128), (𝒜 558933233385115237121480425044331986944), (𝒜 592051377724432452211105488631192616960), (𝒜 623641612566196037788009364353150091264), (𝒜 653759355468593821103453031835562409984), (𝒜 682460893937320956738261092764546498560), (𝒜 709802845905933035228747674213209341952), (𝒜 735841699240101599474892180153473957888), (𝒜 760633423328356088775493830618808057856), (𝒜 784233145774235538822546787399546961920), (𝒜 806694887370657331251318621988984979456), (𝒜 828071348783041384140762866065885626368), (𝒜 848413742752108557057006960155239120896), (𝒜 867771666041981957393259308200302215168), (𝒜 886193005812305889137928326392034885632), (𝒜 903723875579607620641900822637404225536), (𝒜 920408576390545992471875054623252283392), (𝒜 936289579282776940815092995045504057344), (𝒜 951407525565346916377478963873819131904), (𝒜 965801241830572770777803531915821580288), (𝒜 979507767011078225188597499149808566272), (𝒜 992562389129281876561950735380152057856), (𝒜 1004998689707877136972886852105930801152), (𝒜 1016848594092713800589714067307779588096), (𝒜 1028142426191411730775327510799914631168), (𝒜 1038908966349533576757307836313989283840), (𝒜 1049175511311448516454600216513074954240), (𝒜 1058967935345478606252093486548268351488), (𝒜 1068310751804800024603653144379790458880), (𝒜 1077227174507605069899488830962813370368), (𝒝 11139429743809792134474567271397195775), (𝒝 11139429743809792134474567271397195775)], 27), ([(𝒝 1281736571771694527960538473763992240127), (𝒝 1227870002241447491295964894798930771967), (𝒝 1171540819873715203044792174080809762815), (𝒝 1112972863713395648332250290318993260543), (𝒝 1052411118094479136983678111998340497407), (𝒝 990117626484085861500230728459491475455), (𝒝 926367092432825735517223469263358001151), (𝒝 861442316771068805612015850036911931391), (𝒝 795629620857345240483515961030540787711), (𝒝 729214398521753864200532853913458573311), (𝒝 662476925273117893580716137005516324863), (𝒝 595688533823120790447444645496513101823), (𝒝 529108241714191071162946476612517887999), (𝒝 462979891567215923883822438035440533503), (𝒝 397529839018068036434868027055692316671), (𝒝 332965199220105789982187725859091120127), (𝒝 269472641145663326821006672012878282751), (𝒝 207217700659312451114583018316182323199), (𝒝 146344568947720214826292051165193437183), (𝒝 86976302581361393918306207223406133247), (𝒝 29215395054103465861672670498685714431), (𝒜 26855353193771720637714808827126218752), (𝒜 81171729053095586114238585737500950528), (𝒜 133686825433306318559698909891282337792), (𝒜 184369639930417622883552683387753857024), (𝒜 233203603224559080377826294157818200064), (𝒜 280185080405624759069689907723678777344), (𝒜 325321881571711688341172708090411220992), (𝒜 368631811260499425891971981948162670592), (𝒜 410141279834576830778403440475921973248), (𝒜 449883994044794779125631233555825688576), (𝒜 487899738735097362167092633023136399360), (𝒜 524233257139992663069821259569722032128), (𝒜 558933233385115237121480425044331986944), (𝒜 592051377724432452211105488631192616960), (𝒜 623641612566196037788009364353150091264), (𝒜 653759355468593821103453031835562409984), (𝒜 682460893937320956738261092764546498560), (𝒜 709802845905933035228747674213209341952), (𝒜 735841699240101599474892180153473957888), (𝒜 760633423328356088775493830618808057856), (𝒜 784233145774235538822546787399546961920), (𝒜 806694887370657331251318621988984979456), (𝒜 828071348783041384140762866065885626368), (𝒜 848413742752108557057006960155239120896), (𝒜 867771666041981957393259308200302215168), (𝒜 886193005812305889137928326392034885632), (𝒜 903723875579607620641900822637404225536), (𝒜 920408576390545992471875054623252283392), (𝒜 936289579282776940815092995045504057344), (𝒜 951407525565346916377478963873819131904), (𝒜 965801241830572770777803531915821580288), (𝒜 979507767011078225188597499149808566272), (𝒜 992562389129281876561950735380152057856), (𝒜 1004998689707877136972886852105930801152), (𝒜 1016848594092713800589714067307779588096), (𝒜 1028142426191411730775327510799914631168), (𝒜 1038908966349533576757307836313989283840), (𝒜 1049175511311448516454600216513074954240), (𝒜 1058967935345478606252093486548268351488), (𝒜 1068310751804800024603653144379790458880), (𝒜 1077227174507605069899488830962813370368), (𝒜 1085739178431445376569421138139172306944), (𝒝 8150666922725765752200282498354118655)], 25)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0_b : bcell2Pre 64 2 hd0_b = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1_b : bcell2Pre 64 2 hd1_b = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre2_b : bcell2Pre 64 2 hd2_b = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c60_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 60) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c70_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 70) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 10 70 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c80_b : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 80) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0_b, hd1_b, hd2_b] zc zs 1 80 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm_b : ([hd0_b, hd1_b, hd2_b].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 81)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos_b : ([hd0_b, hd1_b, hd2_b].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover_b : coverOK2 10237942960908801146 11436981325699922002 [hd0_b, hd1_b, hd2_b] = true := by decide +kernel

theorem lf_prec_b : ∀ cl ∈ [hd0_b, hd1_b, hd2_b], bcell2Pre 64 2 cl = true := by
  intro cl hcl
  simp only [𝓦, 𝓣, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact lf_pre0_b
  · exact lf_pre1_b
  · exact lf_pre2_b

set_option maxRecDepth 100000 in
theorem lf_cen_b : ∀ cl ∈ [hd0_b, hd1_b, hd2_b], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 81 := by
    have h1 := 𝒦.1 lf_gm_b cl hcl
    have h2 := 𝒦.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0_b, hd1_b, hd2_b] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 70) ∨ (70 ≤ g ∧ g < 80) ∨ (80 ≤ g ∧ g < 81) by omega) with h | h | h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 0 lf_c0_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 10 lf_c10_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 20 lf_c20_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 30 lf_c30_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 40 lf_c40_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 50 lf_c50_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 60 lf_c60_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 10 70 lf_c70_b g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0_b, hd1_b, hd2_b] 1 80 lf_c80_b g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

theorem lf_main_b : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (111 / 200 : ℝ) ≤ a → a ≤ 31 / 50 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 10237942960908801146 ≤ (111 / 200 : ℝ) := by norm_num [vz, D]
  have hq : (31 / 50 : ℝ) ≤ vz 11436981325699922002 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0_b, hd1_b, hd2_b], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := 𝒦.1 lf_apos_b cl hcl
    simpa using h)
  exact leaf_sound [hd0_b, hd1_b, hd2_b] lf_prec_b lf_cen_b hA 10237942960908801146 11436981325699922002 lf_cover_b m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem resultH2 : OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main_b m hm a h1 h2 z hz hzg ξ hξ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1.H2 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1.main resultH1 resultH2

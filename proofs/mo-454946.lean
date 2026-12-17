import OMAStatements.S_mo_454946

-- Problem: Can the optimal packing density in the integer lattice be irrational?
-- Credit: @bdilouya

/-!
Sagdeev's question has an affirmative answer in dimension four.

The first two coordinates are registers. In the last two coordinates
a finite state records two integer fields x,y, a pair of bounded
second-difference potentials for x-y, and a bounded flux for 2xy-1.
Perfect matching of the local data admits a pattern with mean x equal
to sqrt(2)/2. See realize and Spin.attained for the rounded potentials.

The main stability issue is that exceptional sites can let high-reward
patterns evade the constraints. Energy.correlation averages twice along
each axis at doubling scales. Mixed terms are controlled by the transverse
variation and second differences. The errors are summable, with total
cost linear in the frequency of exceptions. This gives a finite penalty.

In encode, cliques of register labels implement rewards and constraints.
In exists_simulates, a second register with special heights of distinct
differences implements a whole forbidden list by one shape. Both steps
use sliding windows. A translation invariant mean realizing the specified
centered lower density connects the local inequalities to the supremum.

Background on packing and missing differences:
  https://mathoverflow.net/questions/454946
  https://arxiv.org/abs/2408.09301 (Section 3.1)
Related precedents identified during the priority review:
  I. Bogdanov, https://mathoverflow.net/a/217952 (pattern encoding)
  Godsil and Rooney, https://arxiv.org/abs/1502.00965 (clique rigidity)
  Watson and Cubitt, https://arxiv.org/abs/2107.05060 (lattice energies)
The conditional computability approach in PR 150336 is separate.
-/

noncomputable section
namespace Pk

abbrev Grid := ℤ × ℤ × ℤ × ℤ

def fields : Subalgebra ℝ (Grid → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ u, |f u| ≤ C}
  add_mem' := by
    rintro f g ⟨C,h⟩ ⟨D,k⟩
    exact ⟨C+D, fun u => (abs_add_le _ _).trans (add_le_add (h u) (k u))⟩
  mul_mem' := by
    rintro f g ⟨C,h⟩ ⟨D,k⟩
    refine ⟨C*D, fun u => ?_⟩
    change |f u * g u| ≤ C*D
    rw [abs_mul]
    exact mul_le_mul (h u) (k u) (abs_nonneg _) ((abs_nonneg _).trans (h u))
  algebraMap_mem' := fun r => ⟨|r|, fun _ => le_rfl⟩

abbrev E := ↥fields

def ev (f : E) (u : Grid) : ℝ := f.val u

@[simp] theorem ev_add (f g : E) (u : Grid) : ev (f+g) u = ev f u + ev g u := rfl
@[simp] theorem ev_sub (f g : E) (u : Grid) : ev (f-g) u = ev f u - ev g u := rfl
@[simp] theorem ev_mul (f g : E) (u : Grid) : ev (f*g) u = ev f u * ev g u := rfl
@[simp] theorem ev_pow (f : E) (n : ℕ) (u : Grid) : ev (f^n) u = ev f u ^ n := rfl
@[simp] theorem ev_smul (a : ℝ) (f : E) (u : Grid) : ev (a • f) u = a * ev f u := rfl
@[simp] theorem ev_zero (u : Grid) : ev 0 u = 0 := rfl
@[simp] theorem ev_one (u : Grid) : ev 1 u = 1 := rfl

theorem ev_ext {f g : E} (h : ∀ u, ev f u = ev g u) : f = g :=
  Subtype.ext (funext h)

def tr (h : Grid) (f : E) : E := ⟨fun u => ev f (u+h), by
  obtain ⟨C,hC⟩ := f.property
  exact ⟨C, fun u => hC (u+h)⟩⟩

@[simp] theorem ev_tr (h : Grid) (f : E) (u : Grid) :
    ev (tr h f) u = ev f (u+h) := rfl

structure Mean where
  m : E →ₗ[ℝ] ℝ
  mono : ∀ {f g : E}, (∀ u, ev f u ≤ ev g u) → m f ≤ m g
  one : m 1 = 1
  inv : ∀ h f, m (tr h f) = m f

def bd (f : E) (C : ℝ) : Prop := ∀ u, |ev f u| ≤ C

def mark (U : Set Grid) : E := by
  classical
  exact ⟨fun u => if u ∈ U then 1 else 0, 1, fun u => by dsimp only; split <;> norm_num⟩

theorem ev_mark (U : Set Grid) (u : Grid) [Decidable (u ∈ U)] :
    ev (mark U) u = if u ∈ U then 1 else 0 := by
  simp only [ev, mark]
  split <;> simp_all

end Pk
end

namespace Pk

def Separated (S : Finset Grid) (A : Set Grid) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ S, ∀ q ∈ S, a+p = b+q → a=b

def FreeD {G : Type} [AddCommGroup G] (F : Finset G) (A : Set G) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u - v ∉ F

noncomputable def window (N : ℕ) (A : Set (ℤ × ℤ × ℤ)) (z i j : ℤ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun k : ℕ => (z + (k : ℤ),i,j) ∈ A)).card

end Pk

namespace Pk
namespace Construction

private noncomputable def p : ℝ := Real.sqrt 2 / 2
private noncomputable def t (i : ℤ) : ℝ := (i : ℝ) * (i - 1 : ℝ) / 2
private noncomputable def a (i : ℤ) : ℤ := ⌊p * t i⌋
private noncomputable def d (i : ℤ) : ℤ := a (i+1) - a i
private noncomputable def x (i : ℤ) : ℤ := d (i+1) - d i
private noncomputable def U (i : ℤ) : ℝ := d i - p * i
private noncomputable def V (i : ℤ) : ℝ := 2 * p * U i

private theorem p_sq : 2 * p * p = 1 := by
  unfold p
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem p_bd : |p| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [p_sq, sq_nonneg (p - 1), sq_nonneg (p + 1)]

private theorem t_step (i : ℤ) : t (i+1) - t i = i := by
  unfold t
  push_cast
  ring

private theorem U_bd (i : ℤ) : |U i| ≤ 1 := by
  unfold U d a
  push_cast
  have h : p * t (i+1) - p * t i = p * i := by rw [← mul_sub, t_step]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (p * t (i+1)), Int.floor_le (p * t i),
    Int.lt_floor_add_one (p * t (i+1)), Int.lt_floor_add_one (p * t i)]

private theorem U_step (i : ℤ) : (x i : ℝ) - p = U (i+1) - U i := by
  unfold U x
  push_cast
  ring

private theorem x_bd (i : ℤ) : |(x i : ℝ)| ≤ 3 := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (U_bd i), abs_le.mp (U_bd (i+1)),
    abs_le.mp p_bd, U_step i]

private theorem V_step (j : ℤ) : V (j+1) - V j = 2 * p * x j - 1 := by
  unfold V
  rw [← mul_sub, ← U_step, mul_sub, p_sq]

private theorem V_bd (j : ℤ) : |V j| ≤ 2 := by
  unfold V
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |(2 : ℝ)| * 1 * 1 := by gcongr <;> first | apply p_bd | apply U_bd
    _ = 2 := by norm_num

-- The same rounded mixed primitive occurs with opposite signs in A and B.
private noncomputable def D (i j : ℤ) : ℤ := ⌊p * t i * t j⌋
private noncomputable def A (i j : ℤ) : ℤ :=
  a i - (D i (j+2) - 2 * D i (j+1) + D i j)
private noncomputable def B (i j : ℤ) : ℤ :=
  -a j + (D (i+2) j - 2 * D (i+1) j + D i j)

private theorem floor_d2 (z r s q : ℝ) (h : z = r - 2 * s + q) :
    |⌊z⌋ - (⌊r⌋ - 2 * ⌊s⌋ + ⌊q⌋)| ≤ 20 := by
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le z, Int.floor_le r, Int.floor_le s, Int.floor_le q,
    Int.lt_floor_add_one z, Int.lt_floor_add_one r, Int.lt_floor_add_one s,
    Int.lt_floor_add_one q]

private theorem A_bd (i j : ℤ) : |A i j| ≤ 20 := by
  unfold A a D
  apply floor_d2
  unfold t
  push_cast
  ring

private theorem B_bd (i j : ℤ) : |B i j| ≤ 20 := by
  have h (m n : ℤ) : D m n = D n m := by
    unfold D
    rw [mul_right_comm p (t m) (t n)]
  have he : B i j = -A j i := by
    unfold A B
    rw [h (i+2) j, h (i+1) j, h i j]
    ring
  rw [he, abs_neg]
  exact A_bd j i

private theorem AB_eq (i j : ℤ) :
    x i - x j = (A (i+2) j - 2 * A (i+1) j + A i j) +
      (B i (j+2) - 2 * B i (j+1) + B i j) := by
  unfold A B x d
  rw [show i + 1 + 1 = i + 2 by omega, show j + 1 + 1 = j + 2 by omega]
  ring

-- Taking two first differences of E in the two orders cancels it from the identity.
private noncomputable def E (i j : ℤ) : ℤ := ⌊-(i : ℝ) * V j⌋
private noncomputable def F (i j : ℤ) : ℤ :=
  2 * x j * d i - i + (E i (j+1) - E i j)
private noncomputable def G (i j : ℤ) : ℤ := -(E (i+1) j - E i j)

private theorem E_err (i j : ℤ) :
    -1 ≤ (E i j : ℝ) + i * V j ∧ (E i j : ℝ) + i * V j ≤ 0 := by
  unfold E
  constructor <;> linarith [Int.floor_le (-(i : ℝ) * V j),
    Int.lt_floor_add_one (-(i : ℝ) * V j)]

private theorem F_bd (i j : ℤ) : |F i j| ≤ 20 := by
  apply (Int.cast_le (R := ℝ)).mp
  have h : |2 * (x j : ℝ) * U i| ≤ 6 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |(2 : ℝ)| * 3 * 1 := by gcongr <;> first | apply x_bd | apply U_bd
      _ = 6 := by norm_num
  have hv := congrArg (fun z : ℝ => (i : ℝ) * z) (V_step j)
  unfold U at h
  unfold F
  push_cast
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h, E_err i (j+1), E_err i j]

private theorem G_bd (i j : ℤ) : |G i j| ≤ 20 := by
  apply (Int.cast_le (R := ℝ)).mp
  have he := E_err (i+1) j
  push_cast at he
  unfold G
  push_cast
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (V_bd j), E_err i j]

private theorem FG_eq (i j : ℤ) :
    2 * x i * x j - 1 = F (i+1) j - F i j + (G i (j+1) - G i j) := by
  unfold F G x
  ring

end Construction
open Construction

theorem realize :
    ∃ (x : ℤ → ℤ) (A B F G : ℤ → ℤ → ℤ) (U : ℤ → ℝ),
      (∀ i, |x i| ≤ 20) ∧ (∀ i j, |A i j| ≤ 20) ∧
      (∀ i j, |B i j| ≤ 20) ∧ (∀ i j, |F i j| ≤ 20) ∧ (∀ i j, |G i j| ≤ 20) ∧
      (∀ i j, x i - x j = (A (i+2) j - 2 * A (i+1) j + A i j) +
          (B i (j+2) - 2 * B i (j+1) + B i j)) ∧
      (∀ i j, 2 * x i * x j - 1 = F (i+1) j - F i j + (G i (j+1) - G i j)) ∧
      (∀ i, |U i| ≤ 2) ∧ (∀ i, (x i : ℝ) - Real.sqrt 2 / 2 = U (i+1) - U i) := by
  refine ⟨x, A, B, F, G, U, ?_, A_bd, B_bd, F_bd, G_bd, AB_eq, FG_eq, ?_, U_step⟩
  · intro i
    have h : |(x i : ℝ)| ≤ 20 := by linarith [x_bd i]
    exact_mod_cast h
  · intro i
    linarith [U_bd i]

end Pk

namespace Pk

/-- A local state records the central fields, neighboring values of the
second-difference potentials, and incoming and outgoing fluxes. -/
structure Spin where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  al : ℤ
  ar : ℤ
  bd0 : ℤ
  bu : ℤ
  fl : ℤ
  fr : ℤ
  gd : ℤ
  gu : ℤ
  bx : |x| ≤ 20
  by' : |y| ≤ 20
  ba : |a| ≤ 20
  bb : |b| ≤ 20
  bal : |al| ≤ 20
  bar : |ar| ≤ 20
  bbd : |bd0| ≤ 20
  bbu : |bu| ≤ 20
  bfl : |fl| ≤ 20
  bfr : |fr| ≤ 20
  bgd : |gd| ≤ 20
  bgu : |gu| ≤ 20
  second : x - y = ar - 2*a + al + (bu - 2*b + bd0)
  first : 2*x*y - 1 = fr - fl + (gu - gd)

namespace Spin

theorem bounds (s : Spin) :
    |s.x| ≤ 20 ∧ |s.y| ≤ 20 ∧ |s.a| ≤ 20 ∧ |s.b| ≤ 20 ∧ |s.fl| ≤ 20 ∧ |s.gd| ≤ 20 :=
  ⟨s.bx,s.by',s.ba,s.bb,s.bfl,s.bgd⟩

private def entry (i : ℤ) (h : |i| ≤ 20) : ↥(Finset.Icc (-20 : ℤ) 20) :=
  ⟨i, Finset.mem_Icc.mpr (abs_le.mp h)⟩

private def data (s : Spin) : Fin 12 → ↥(Finset.Icc (-20 : ℤ) 20) :=
  ![entry s.x s.bx,entry s.y s.by',entry s.a s.ba,entry s.b s.bb,
    entry s.al s.bal,entry s.ar s.bar,entry s.bd0 s.bbd,entry s.bu s.bbu,
    entry s.fl s.bfl,entry s.fr s.bfr,entry s.gd s.bgd,entry s.gu s.bgu]

private theorem data_injective : Function.Injective data := by
  intro s t he
  simp only [data, Matrix.vecCons_inj, entry, Subtype.mk.injEq] at he
  obtain ⟨hx,hy,ha,hb,hal,har,hbd,hbu,hfl,hfr,hgd,hgu,_⟩ := he
  cases s; cases t
  rw [Spin.mk.injEq]
  exact ⟨hx,hy,ha,hb,hal,har,hbd,hbu,hfl,hfr,hgd,hgu⟩

noncomputable instance : Fintype Spin := Fintype.ofInjective data data_injective

def R (s t : Spin) : Prop := s.y = t.y ∧ s.ar = t.a ∧ s.a = t.al ∧ s.fr = t.fl
def T (s t : Spin) : Prop := s.x = t.x ∧ s.bu = t.b ∧ s.b = t.bd0 ∧ s.gu = t.gd
def w (s : Spin) : ℕ := (20 + s.x).toNat

def refl (s : Spin) : Spin where
  x := s.x
  y := s.y
  a := s.a
  b := s.b
  al := s.ar
  ar := s.al
  bd0 := s.bu
  bu := s.bd0
  fl := -s.fr
  fr := -s.fl
  gd := -s.gu
  gu := -s.gd
  bx := s.bx
  by' := s.by'
  ba := s.ba
  bb := s.bb
  bal := s.bar
  bar := s.bal
  bbd := s.bbu
  bbu := s.bbd
  bfl := by rw [abs_neg]; exact s.bfr
  bfr := by rw [abs_neg]; exact s.bfl
  bgd := by rw [abs_neg]; exact s.bgu
  bgu := by rw [abs_neg]; exact s.bgd
  second := by rw [s.second]; ring
  first := by rw [s.first]; ring

theorem rwgt (s : Spin) : w (refl s) = w s := rfl

theorem rr (s t : Spin) : R s t → R (refl t) (refl s) := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁.symm,h₃.symm,h₂.symm,congrArg Neg.neg h₄.symm⟩

theorem rt (s t : Spin) : T s t → T (refl t) (refl s) := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁.symm,h₃.symm,h₂.symm,congrArg Neg.neg h₄.symm⟩

theorem attained :
    ∃ (s : ℤ → ℤ → Spin) (U : ℤ → ℝ),
      (∀ i j, R (s i j) (s (i+1) j)) ∧ (∀ i j, T (s i j) (s i (j+1))) ∧
      (∀ i, |U i| ≤ 2) ∧ (∀ i j, ((s i j).x : ℝ) - Real.sqrt 2 / 2 = U (i+1) - U i) := by
  obtain ⟨x,A,B,F,G,U,hx,ha,hb,hf,hg,h₂,h₁,hu,he⟩ := Pk.realize
  let s : ℤ → ℤ → Spin := fun i j =>
    ⟨x i,x j,A (i+1) j,B i (j+1),A i j,A (i+2) j,B i j,B i (j+2),
     F i j,F (i+1) j,G i j,G i (j+1),
     hx i,hx j,ha _ _,hb _ _,ha _ _,ha _ _,hb _ _,hb _ _,
     hf _ _,hf _ _,hg _ _,hg _ _,h₂ i j,h₁ i j⟩
  refine ⟨s,U,?_,?_,hu,fun i _ => he i⟩
  · intro i j
    refine ⟨rfl,?_,rfl,rfl⟩
    change A (i+2) j = A (i+1+1) j
    rw [show i+1+1 = i+2 by omega]
  · intro i j
    refine ⟨rfl,?_,rfl,rfl⟩
    change B i (j+2) = B i (j+1+1)
    rw [show j+1+1 = j+2 by omega]

instance : Nonempty Spin := by
  obtain ⟨s,_⟩ := attained
  exact ⟨s 0 0⟩

end Spin
end Pk

namespace Pk

structure Simulates {G : Type*} [AddCommGroup G] (F : Finset G)
    (S : Finset (ℤ × G)) (L : ℕ) : Prop where
  pos : 0 < L
  nonempty : S.Nonempty
  full : ∀ t : ℤ, |t| < (L : ℤ) → ∀ g : G, g = 0 ∨ g ∈ F →
    ∃ p ∈ S, ∃ q ∈ S, p - q = (t,g)
  safe : ∀ p ∈ S, ∀ q ∈ S, (L : ℤ) ∣ p.1 - q.1 →
    p.1 = q.1 ∧ (p.2 = q.2 ∨ p.2 - q.2 ∈ F)

namespace Slab


private theorem powSep {a b : ℕ} (h : a < b) : 2 * (2 : ℤ)^a ≤ 2^b := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem powDiffPos {a b c d : ℕ} (hab : b < a)
    (heq : (2 : ℤ)^a - 2^b = 2^c - 2^d) : a = c ∧ b = d := by
  have hdc : d < c := by
    by_contra! h
    have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) h
    have := powSep hab
    have : 0 < (2 : ℤ)^b := by positivity
    omega
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · have := powSep h
      have := powSep hdc
      have : 0 < (2 : ℤ)^b := by positivity
      omega
    · exact h
    · have := powSep h
      have := powSep hab
      have : 0 < (2 : ℤ)^d := by positivity
      omega
  subst c
  refine ⟨rfl, ?_⟩
  exact (pow_right_strictMono₀ (show (1 : ℤ) < 2 by norm_num)).injective (by omega)

private theorem powDiff {a b c d : ℕ} (hab : a ≠ b)
    (heq : (2 : ℤ)^a - 2^b = 2^c - 2^d) : a = c ∧ b = d := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact (powDiffPos (c := d) (d := c) h (by omega)).symm
  · exact powDiffPos h heq

/-- Two marks of each sign per label, with distinct ordered differences modulo L. -/
private structure Schedule (I : Type*) where
  L : ℕ
  pos : 0 < L
  y : (I × Bool) × Bool → ℤ
  lo : ∀ i, (L : ℤ) ≤ 2 * y (i,false) ∧ y (i,false) ≤ L
  hi : ∀ i, (L : ℤ) ≤ y (i,true) ∧ 2 * y (i,true) ≤ 3 * L
  inj : ∀ i j, (L : ℤ) ∣ y i - y j → i = j
  sidon : ∀ i j k l, i ≠ j → (L : ℤ) ∣ (y i - y j) - (y k - y l) → i = k

private theorem existsSchedule (I : Type*) [Fintype I] : Nonempty (Schedule I) := by
  classical
  let m := Fintype.card (I × Bool)
  let e : I × Bool ≃ Fin m := Fintype.equivFin _
  let idx : (I × Bool) × Bool → ℕ := fun i =>
    (e i.1).val + if i.2 then m else 0
  have hx : Function.Injective idx := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hi : (e i).val < m := (e i).isLt
    have hj : (e j).val < m := (e j).isLt
    cases b <;> cases c <;> simp [idx] at h ⊢
    · exact e.injective (Fin.ext h)
    · omega
    · omega
    · exact e.injective (Fin.ext h)
  have hxlt (i) : idx i < 2*m := by
    have h : (e i.1).val < m := (e i.1).isLt
    simp only [idx]
    split <;> omega
  let L : ℕ := 4 * 2^(2*m)
  let y := fun i => (L : ℤ) + 2^(idx i) - 2^m
  have hL : (L : ℤ) = 4 * (2 : ℤ)^(2*m) := by simp [L]
  have hp : 0 < (2 : ℤ)^(2*m) := by positivity
  have hm := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show m ≤ 2*m by omega)
  have hb (i) : 0 < (2 : ℤ)^(idx i) ∧ (2 : ℤ)^(idx i) < 2^(2*m) :=
    ⟨by positivity, pow_lt_pow_right₀ (by norm_num) (hxlt i)⟩
  refine ⟨⟨L, by omega, y, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have h : idx (i,false) < m := by simp [idx]
    have h' := pow_lt_pow_right₀ (show (1 : ℤ) < 2 by norm_num) h
    have := hb (i,false)
    dsimp [y]
    omega
  · intro i
    have h : m ≤ idx (i,true) := by simp [idx]
    have h' := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) h
    have := hb (i,true)
    have : 0 < (2 : ℤ)^m := by positivity
    dsimp [y]
    omega
  · intro i j hd
    have := hb i
    have := hb j
    dsimp [y] at hd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hx ((pow_right_strictMono₀ (show (1 : ℤ) < 2 by norm_num)).injective (by omega))
  · intro i j k l hij hd
    have := hb i
    have := hb j
    have := hb k
    have := hb l
    dsimp [y] at hd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hx (powDiff (c := idx k) (d := idx l) (hx.ne hij) (by omega)).1

private def Ordinary {I : Type*} (D : Schedule I) (h : ℤ) : Prop :=
  0 ≤ h ∧ h < (D.L : ℤ) ∧ ∀ j, ¬(D.L : ℤ) ∣ D.y j - h

/-- For each requested positive difference, one of the two predecessor
heights has to be ordinary by the uniqueness of nonzero differences. -/
private theorem predecessor {I : Type*} (D : Schedule I) (i : I)
    (t : ℤ) (ht : 0 < t) (hL : t < D.L) :
    ∃ j : (I × Bool) × Bool, j.1.1 = i ∧ Ordinary D (D.y j - t) := by
  let s := decide ((D.L : ℤ) < 2*t)
  have hbound (b : Bool) : 0 ≤ D.y ((i,b),s) - t ∧ D.y ((i,b),s) - t < D.L := by
    by_cases h : (D.L : ℤ) < 2*t
    · simp only [s, decide_eq_true h]
      have := D.hi (i,b)
      omega
    · simp only [s, decide_eq_false h]
      have := D.lo (i,b)
      omega
  let a := ((i,false),s)
  let b := ((i,true),s)
  by_cases h : ∀ j, ¬(D.L : ℤ) ∣ D.y j - (D.y a - t)
  · exact ⟨a, rfl, (hbound false).1, (hbound false).2, h⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine ⟨b, rfl, (hbound true).1, (hbound true).2, ?_⟩
  intro k hk
  have haj : a ≠ j := by
    rintro rfl
    rw [sub_sub_cancel] at hj
    exact (not_le.mpr hL) (Int.le_of_dvd ht hj)
  have hEq := D.sidon a j b k haj (by
    rw [show (D.y a - D.y j) - (D.y b - D.y k) =
      (D.y k - (D.y b - t)) - (D.y j - (D.y a - t)) by ring]
    exact dvd_sub hk hj)
  simp [a,b] at hEq

variable {G : Type*} [AddCommGroup G] {F : Finset G}

private noncomputable def shape (D : Schedule ↥F) : Finset (ℤ × G) := by
  classical
  exact
    (((Finset.Ico 0 (D.L : ℤ)).filter (Ordinary D)).image (fun h => (h, (0 : G)))) ∪
    (Finset.univ.image (fun i => (D.y i, (0 : G))) ∪
     Finset.univ.image (fun i => (D.y i, (i.1.1 : G))))

private theorem memShape (D : Schedule ↥F) (p : ℤ × G) :
    p ∈ shape D ↔ (Ordinary D p.1 ∧ p.2 = 0) ∨
      ∃ i, p.1 = D.y i ∧ (p.2 = 0 ∨ p.2 = (i.1.1 : G)) := by
  classical
  rcases p with ⟨h, g⟩
  simp only [shape, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ico, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨a,⟨_,ha⟩,rfl,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact .inl ⟨ha,rfl⟩
    · exact .inr ⟨i,hi.symm,.inl rfl⟩
    · exact .inr ⟨i,hi.symm,.inr rfl⟩
  · rintro (⟨ho,rfl⟩ | ⟨i,hi,hg | hg⟩)
    · exact .inl ⟨h,⟨⟨ho.1,ho.2.1⟩,ho⟩,rfl,rfl⟩
    · exact .inr (.inl ⟨i,hi.symm,hg.symm⟩)
    · exact .inr (.inr ⟨i,hi.symm,hg.symm⟩)

private theorem safeShape (D : Schedule ↥F) (hsym : ∀ g ∈ F, -g ∈ F)
    (p : ℤ × G) (hp : p ∈ shape D) (q : ℤ × G) (hq : q ∈ shape D)
    (hd : (D.L : ℤ) ∣ p.1 - q.1) :
    p.1 = q.1 ∧ (p.2 = q.2 ∨ p.2 - q.2 ∈ F) := by
  rcases (memShape D p).mp hp with ⟨⟨ha,hb,hord⟩,hp0⟩ | ⟨i,hi,hpi⟩ <;>
    rcases (memShape D q).mp hq with ⟨⟨hc,he,hord'⟩,hq0⟩ | ⟨j,hj,hqj⟩
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact ⟨by omega, .inl (hp0.trans hq0.symm)⟩
  · apply False.elim
    apply hord j
    rw [← hj, ← neg_sub]
    exact dvd_neg.mpr hd
  · apply False.elim
    apply hord' i
    rwa [← hi]
  · rw [hi,hj] at hd
    obtain rfl := D.inj i j hd
    refine ⟨hi.trans hj.symm, ?_⟩
    rcases hpi with hp | hp <;> rcases hqj with hq | hq
    · exact .inl (hp.trans hq.symm)
    · right
      rw [hp,hq,zero_sub]
      exact hsym _ i.1.1.property
    · right
      rw [hp,hq,sub_zero]
      exact i.1.1.property
    · exact .inl (hp.trans hq.symm)

private theorem fullNonneg (D : Schedule ↥F) (hne : F.Nonempty)
    (t : ℤ) (ht : 0 ≤ t) (hL : t < D.L)
    (g : G) (hg : g = 0 ∨ g ∈ F) :
    ∃ p ∈ shape D, ∃ q ∈ shape D, p - q = (t,g) := by
  obtain ⟨i,hi⟩ : ∃ i : ↥F, g = 0 ∨ g = (i : G) := by
    rcases hg with h | h
    · obtain ⟨f,hf⟩ := hne
      exact ⟨⟨f,hf⟩,.inl h⟩
    · exact ⟨⟨g,h⟩,.inr rfl⟩
  rcases ht.eq_or_lt with h | h
  · subst t
    let j := ((i,false),false)
    refine ⟨(D.y j,g), (memShape D _).mpr (.inr ⟨j,rfl,hi⟩),
      (D.y j,0), (memShape D _).mpr (.inr ⟨j,rfl,.inl rfl⟩), ?_⟩
    simp
  · obtain ⟨j,hj,ho⟩ := predecessor D i t h hL
    subst i
    refine ⟨(D.y j,g), (memShape D _).mpr (.inr ⟨j,rfl,hi⟩),
      (D.y j - t,0), (memShape D _).mpr (.inl ⟨ho,rfl⟩), ?_⟩
    simp [Prod.mk_sub_mk]

private theorem cert (D : Schedule ↥F) (hne : F.Nonempty)
    (hsym : ∀ g ∈ F, -g ∈ F) : Simulates F (shape D) D.L := by
  refine ⟨D.pos, ?_, ?_, safeShape D hsym⟩
  · have hL : (0 : ℤ) < D.L := by exact_mod_cast D.pos
    obtain ⟨p,hp,_⟩ := fullNonneg D hne 0 le_rfl hL 0 (.inl rfl)
    exact ⟨p,hp⟩
  intro t ht g hg
  rw [abs_lt] at ht
  by_cases h : 0 ≤ t
  · exact fullNonneg D hne t h ht.2 g hg
  · have hng : -g = 0 ∨ -g ∈ F := hg.imp (by simp) (hsym g)
    obtain ⟨p,hp,q,hq,he⟩ := fullNonneg D hne (-t) (by omega) (by omega) (-g) hng
    refine ⟨q,hq,p,hp,?_⟩
    rw [← neg_sub,he]
    ext <;> simp

end Slab

theorem exists_simulates {G : Type*} [AddCommGroup G] (F : Finset G)
    (hsym : ∀ g ∈ F, -g ∈ F) :
    ∃ (S : Finset (ℤ × G)) (L : ℕ), Simulates F S L := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨D⟩ := Slab.existsSchedule ↥F
    exact ⟨_,_,Slab.cert D hne hsym⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨{(0,0)}, 1, by decide, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro t ht g hg
      have hz : t = 0 := by
        rw [abs_lt] at ht
        omega
      simp only [Finset.notMem_empty, or_false] at hg
      subst t g
      simp; rfl
    · simp

end Pk

namespace Pk

noncomputable def counts (L N : ℕ) (A : Set Grid) : E :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range L, tr (l,k,0,0) (mark A)

theorem mcounts (L N : ℕ) (A : Set Grid) (M : Mean) :
    M.m (counts L N A) = (L:ℝ) * N * M.m (mark A) := by
  simp [counts, map_sum, M.inv, nsmul_eq_mul]
  ring

namespace Layer

private theorem evFinSum {ι : Type*} (s : Finset ι) (f : ι → E) (x : Grid) :
    ev (∑ a ∈ s, f a) x = ∑ a ∈ s, ev (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private def proj (L : ℕ) (A : Set Grid) (p : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {u | ∃ l : ℕ, l < L ∧ (p+l,u) ∈ A}

private theorem nearby {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) {A : Set Grid} (hs : Separated S A) {p : ℤ}
    {l k : ℕ} (hl : l < L) (hk : k < L)
    {u v : ℤ × ℤ × ℤ} (ha : (p+l,u) ∈ A) (hb : (p+k,v) ∈ A)
    (huv : u = v ∨ u - v ∈ F) : l = k ∧ u = v := by
  have hd : |(p+l) - (p+k)| < (L : ℤ) := by
    rw [abs_lt]
    omega
  obtain ⟨q,hq,r,hr,hqr⟩ :=
    h.full _ hd (u-v) (huv.imp_left sub_eq_zero.mpr)
  have he : (p+l,u) - (p+k,v) = q - r := hqr.symm
  have := hs _ ha _ hb _ hr _ hq (by
    rw [add_comm (p+k,v)]
    exact sub_eq_sub_iff_add_eq_add.mp he)
  simp only [Prod.mk.injEq] at this
  exact ⟨by omega,this.2⟩

private theorem projFree {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) (h0 : 0 ∉ F)
    {A : Set Grid} (hs : Separated S A) (p : ℤ) : FreeD F (proj L A p) := by
  rintro u ⟨l,hl,ha⟩ v ⟨k,hk,hb⟩ hF
  have huv := (nearby h hs hl hk ha hb (.inr hF)).2
  rw [huv,sub_self] at hF
  exact h0 hF

private theorem evRow {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) {A : Set Grid} (hs : Separated S A) (p : ℤ)
    (u : ℤ × ℤ × ℤ) [Decidable (u ∈ proj L A p)] :
    (∑ l ∈ Finset.range L, ev (mark A) (p+l,u)) =
      if u ∈ proj L A p then (1 : ℝ) else 0 := by
  classical
  split
  · rename_i hu
    obtain ⟨k,hk,hb⟩ := hu
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · exact (ev_mark A _).trans (if_pos hb)
    intro l hl hne
    apply (ev_mark A _).trans
    apply if_neg
    intro ha
    exact hne (nearby h hs (Finset.mem_range.mp hl) hk ha hb (.inl rfl)).1
  · rename_i hu
    refine Finset.sum_eq_zero fun l hl => ?_
    apply (ev_mark A _).trans
    exact if_neg (fun ha => hu ⟨l,Finset.mem_range.mp hl,ha⟩)

private theorem evCounts {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) {A : Set Grid} (hs : Separated S A)
    (N : ℕ) (p z i j : ℤ) :
    ev (counts L N A) (p,z,i,j) = (window N (proj L A p) z i j : ℝ) := by
  classical
  simp only [counts, evFinSum, ev_tr, Prod.mk_add_mk, add_zero]
  unfold window
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl (fun (k : ℕ) _ => evRow h hs p (z+k,i,j))

private def repeatAt (L : ℕ) (B : Set (ℤ × ℤ × ℤ)) : Set Grid :=
  {a | (L : ℤ) ∣ a.1 ∧ a.2 ∈ B}

private theorem repeatSep {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) {B : Set (ℤ × ℤ × ℤ)} (hb : FreeD F B) :
    Separated S (repeatAt L B) := by
  rintro ⟨a,u⟩ ⟨ha,hu⟩ ⟨b,v⟩ ⟨hb',hv⟩ p hp q hq he
  rw [add_comm (b,v)] at he
  have he' := sub_eq_sub_iff_add_eq_add.mpr he
  rw [Prod.mk_sub_mk] at he'
  have ha' : a - b = q.1 - p.1 := congrArg Prod.fst he'
  have hu' : u - v = q.2 - p.2 := congrArg Prod.snd he'
  have hd : (L : ℤ) ∣ q.1 - p.1 := ha' ▸ dvd_sub ha hb'
  obtain ⟨hqp,heq | hF⟩ := h.safe q hq p hp hd
  · rw [hqp,sub_self] at ha'
    rw [heq,sub_self] at hu'
    exact Prod.ext (sub_eq_zero.mp ha') (sub_eq_zero.mp hu')
  · exact (hb _ hu _ hv (hu'.symm ▸ hF)).elim

private theorem repeatProj {L : ℕ} (hL : 0 < L) (B : Set (ℤ × ℤ × ℤ)) (p : ℤ) :
    proj L (repeatAt L B) p = B := by
  ext u
  constructor
  · rintro ⟨k,_,_,hu⟩
    exact hu
  · intro hu
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    have ha := Int.emod_nonneg (-p) hL'.ne'
    have hb := Int.emod_lt_of_pos (-p) hL'
    refine ⟨((-p) % (L : ℤ)).toNat, by omega, ?_, hu⟩
    change (L : ℤ) ∣ p + (((-p) % (L : ℤ)).toNat : ℤ)
    rw [Int.toNat_of_nonneg ha]
    refine ⟨-((-p) / (L : ℤ)), ?_⟩
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (-p) (L : ℤ)
    omega

end Layer

theorem layers {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) (h0 : 0 ∉ F) (N : ℕ)
    {A : Set Grid} (hs : Separated S A) (p z : ℤ) :
    ∃ B, FreeD F B ∧ ∀ i j : ℤ, ev (counts L N A) (p,z,i,j) = (window N B z i j : ℝ) := by
  exact ⟨_, Layer.projFree h h0 hs p, Layer.evCounts h hs N p z⟩

theorem lift_layers {F : Finset (ℤ × ℤ × ℤ)} {S : Finset Grid} {L : ℕ}
    (h : Simulates F S L) (N : ℕ) {B : Set (ℤ × ℤ × ℤ)} (hb : FreeD F B) :
    ∃ A, Separated S A ∧ ∀ p z i j : ℤ, ev (counts L N A) (p,z,i,j) = (window N B z i j : ℝ) := by
  have hs := Layer.repeatSep h hb
  refine ⟨_, hs, fun p z i j => ?_⟩
  rw [Layer.evCounts h hs, Layer.repeatProj h.pos]

end Pk

namespace Pk
namespace Register

/- With base four, a digit that occurs on the left of a three-term
   equality must occur on the right. Reduce modulo the next power. -/
private lemma digit_bound (i j : ℕ) :
    ∃ r : ℕ, 4^j ≡ r [MOD 4^i * 4] ∧ r ≤ 4^i ∧ (i ≠ j → 4*r ≤ 4^i) := by
  by_cases h : j ≤ i
  · refine ⟨4^j, Nat.ModEq.refl _, Nat.pow_le_pow_right (by decide) h, ?_⟩
    intro hn
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨0, Nat.modEq_zero_iff_dvd.mpr ?_, Nat.zero_le _, by simp⟩
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 4 (by omega)

private lemma digit_three {i j k a b c : ℕ}
    (h : 4^i + 4^j + 4^k = 4^a + 4^b + 4^c) :
    i = a ∨ i = b ∨ i = c := by
  by_contra! hn
  obtain ⟨u,hu,bu,_⟩ := digit_bound i j
  obtain ⟨v,hv,bv,_⟩ := digit_bound i k
  obtain ⟨x,hx,_,bx⟩ := digit_bound i a
  obtain ⟨y,hy,_,by'⟩ := digit_bound i b
  obtain ⟨z,hz,_,bz⟩ := digit_bound i c
  have ax := bx hn.1
  have ay := by' hn.2.1
  have az := bz hn.2.2
  have hp : 0 < (4:ℕ)^i := by positivity
  have he := ((Nat.ModEq.refl (n := 4^i * 4) (4^i)).add hu).add hv
  rw [h] at he
  have eq := (he.symm.trans ((hx.add hy).add hz)).eq_of_lt_of_lt (by omega) (by omega)
  omega

variable {β : Type} {N : ℕ}

def Incidence (b : β → ZMod N) : Prop :=
  ∀ i j k r s t, b i + b j + b k = b r + b s + b t → i = r ∨ i = s ∨ i = t

lemma exists_code (β : Type) [Fintype β] :
    ∃ N : ℕ, 0 < N ∧ ∃ b : β → ZMod N, Incidence b := by
  let m := Fintype.card β
  let idx := fun a : β => (Fintype.equivFin β a).val
  have hi : Function.Injective idx := by
    intro i j h
    exact (Fintype.equivFin β).injective (Fin.ext h)
  let N := 4^m * 4
  let d := fun i : β => (4:ℕ)^idx i
  have bd (i : β) : d i ≤ 4^m := Nat.pow_le_pow_right (by decide)
    (Fin.isLt (Fintype.equivFin β i)).le
  have lt (i j k : β) : d i + d j + d k < N := by
    have := bd i
    have := bd j
    have := bd k
    have hp : 0 < (4:ℕ)^m := by positivity
    unfold N
    omega
  refine ⟨N, by unfold N; positivity, fun i => (d i : ZMod N), ?_⟩
  intro i j k r s t h
  simp only [← Nat.cast_add] at h
  have hm := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (lt i j k), ZMod.val_natCast_of_lt (lt r s t)] at hm
  exact (digit_three hm).imp (@hi _ _) (fun e => e.imp (@hi _ _) (@hi _ _))

variable {b : β → ZMod N}

lemma Incidence.two (hb : Incidence b) {i j r s}
    (h : b i + b j = b r + b s) : i = r ∨ i = s := by
  exact (hb i j r r s r (congrArg (· + b r) h)).elim Or.inl (fun e => e.symm)

lemma Incidence.inj (hb : Incidence b) : Function.Injective b := by
  intro i j h
  exact or_self_iff.mp (hb.two (j:=j) (r:=j) (s:=j) (congrArg (· + b j) h))

lemma Incidence.diff (hb : Incidence b) {i j r s}
    (hn : i ≠ j) (h : b i - b j = b r - b s) : i = r ∧ j = s := by
  have eq : b i + b s = b r + b j := by
    exact sub_eq_sub_iff_add_eq_add.mp h
  have hir := (hb.two eq).resolve_right hn
  subst r
  exact ⟨rfl, (hb.inj (add_left_cancel eq)).symm⟩

lemma Incidence.triangle (hb : Incidence b) {i j k l r s}
    (hij : i ≠ j) (hkl : k ≠ l)
    (h : b i - b j - (b k - b l) = b r - b s) : i = k ∨ j = l := by
  by_cases hl : j = l
  · exact .inr hl
  have he : b l + b i + b s = b j + b k + b r := by
    rw [← sub_eq_zero] at h
    rw [← sub_eq_zero]
    convert h using 1
    abel
  have hlr := ((hb _ _ _ _ _ _ he).resolve_left (Ne.symm hl)).resolve_left (Ne.symm hkl)
  subst r
  rw [add_assoc, add_comm (b l)] at he
  exact .inl ((hb.two (add_right_cancel he)).resolve_left hij)

def Clique (b : β → ZMod N) (S : Finset (ZMod N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i j, x - y = b i - b j

def place (b : β → ZMod N) (o : Bool) (t : ZMod N) (i : β) : ZMod N :=
  if o then t + b i else t - b i

def Aligned (b : β → ZMod N) (S : Finset (ZMod N)) (o : Bool) (t : ZMod N) : Prop :=
  ∀ x ∈ S, ∃ i, x = place b o t i

variable {S T : Finset (ZMod N)} {o o' : Bool} {t t' : ZMod N}

lemma Clique.compare (h : Clique b S) (hb : Incidence b) {x y z : ZMod N}
    {i j k l : β} (hy : y ∈ S) (hz : z ∈ S)
    (hxy : y ≠ x) (hxz : z ≠ x)
    (he : y-x = b i-b j) (hf : z-x = b k-b l) : i=k ∨ j=l := by
  have hij : i ≠ j := fun hij => hxy (sub_eq_zero.mp (he.trans (sub_eq_zero.mpr (congrArg b hij))))
  have hkl : k ≠ l := fun hkl => hxz (sub_eq_zero.mp (hf.trans (sub_eq_zero.mpr (congrArg b hkl))))
  by_cases eyz : y=z
  · subst z
    exact .inl (hb.diff hij (he.symm.trans hf)).1
  obtain ⟨p,q,hpq⟩ := h _ hy _ hz eyz
  apply hb.triangle (r:=p) (s:=q) hij hkl
  rw [← he, ← hf, ← hpq]
  abel

/- Pick an origin x in a clique and represent every difference from x
   as an ordered pair of labels. The triangle identity says any two
   such pairs agree in their first or their second entry. Consequently
   one of these entries is common to all pairs. -/
lemma Clique.align (h : Clique b S) (hb : Incidence b) (big : 2 < S.card) :
    ∃ o t, Aligned b S o t := by
  obtain ⟨y,hy,x,hx,hyx⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨i,j,hij⟩ := h y hy x hx hyx
  by_cases p : ∀ z ∈ S, z ≠ x → ∀ k l, z-x = b k - b l → j=l
  · refine ⟨true, x - b j, ?_⟩
    intro z hz
    by_cases e : z=x
    · exact ⟨j, by simp [place,e]⟩
    obtain ⟨k,l,hkl⟩ := h z hz x hx e
    have := p z hz e k l hkl
    subst l
    exact ⟨k, by simp only [place, ↓reduceIte]; rw [← sub_add_cancel z x, hkl]; abel⟩
  push Not at p
  obtain ⟨z,hz,hzx,k,l,hkl,hjl⟩ := p
  have eik := (h.compare hb hy hz hyx hzx hij hkl).resolve_right hjl
  subst k
  refine ⟨false, x + b i, ?_⟩
  intro v hv
  by_cases e : v=x
  · exact ⟨i, by simp [place,e]⟩
  obtain ⟨m,n,hmn⟩ := h v hv x hx e
  have eim : i=m := by
    by_contra ene
    exact hjl (((h.compare hb hy hv hyx e hij hmn).resolve_left ene).trans
      ((h.compare hb hz hv hzx e hkl hmn).resolve_left ene).symm)
  subst m
  exact ⟨n, by simp only [place, Bool.false_eq_true, ↓reduceIte]; rw [← sub_add_cancel v x, hmn]; abel⟩

/- The first two points allow two orientations. A third distinct point
   determines the orientation as well as the translation. -/
lemma Aligned.unique (h : Aligned b S o t) (h' : Aligned b S o' t')
    (hb : Incidence b) (big : 2 < S.card) : o = o' ∧ t=t' := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp big
  obtain ⟨i,ei⟩ := h x hx
  obtain ⟨j,ej⟩ := h y hy
  obtain ⟨k,ek⟩ := h z hz
  obtain ⟨u,eu⟩ := h' x hx
  obtain ⟨v,ev⟩ := h' y hy
  obtain ⟨w,ew⟩ := h' z hz
  have hij : i ≠ j := fun e => hxy (by rw [ei,ej,e])
  have hik : i ≠ k := fun e => hxz (by rw [ei,ek,e])
  cases o <;> cases o' <;> simp only [place, Bool.false_eq_true, ↓reduceIte] at *
  · have e : b i - b j = b u - b v := by
      rw [show b i - b j = y-x by rw [ei,ej]; abel,eu,ev]; abel
    have hi := (hb.diff hij e).1
    rw [hi] at ei
    exact ⟨trivial, by simpa only [sub_eq_add_neg, add_right_cancel_iff] using ei.symm.trans eu⟩
  · have e : b i - b j = b v - b u := by
      rw [show b i - b j = y-x by rw [ei,ej]; abel,eu,ev]; abel
    have f : b i - b k = b w - b u := by
      rw [show b i - b k = z-x by rw [ei,ek]; abel,eu,ew]; abel
    have evw := (hb.diff hij e).1.symm.trans (hb.diff hik f).1
    exact (hyz (by rw [ev,ew,evw])).elim
  · have e : b i - b j = b v - b u := by
      rw [show b i - b j = x-y by rw [ei,ej]; abel,eu,ev]; abel
    have f : b i - b k = b w - b u := by
      rw [show b i - b k = x-z by rw [ei,ek]; abel,eu,ew]; abel
    have evw := (hb.diff hij e).1.symm.trans (hb.diff hik f).1
    exact (hyz (by rw [ev,ew,evw])).elim
  · have e : b i - b j = b u - b v := by
      rw [show b i - b j = x-y by rw [ei,ej]; abel,eu,ev]; abel
    have hi := (hb.diff hij e).1
    rw [hi] at ei
    exact ⟨trivial, add_right_cancel (ei.symm.trans eu)⟩

lemma Aligned.subset (h : Aligned b S o t) (ht : T ⊆ S) :
    Aligned b T o t := fun x hx => h x (ht hx)

variable {α : Type} {w : α → ℕ} {L : ℕ}
abbrev Label (w : α → ℕ) (L : ℕ) := (a : α) × Fin (L+w a)

section Frames
variable {B : Label w L → ZMod N} {R : α → α → Prop}

def Allow (B : Label w L → ZMod N) (R : α → α → Prop) (d : ZMod N) : Prop :=
  d = 0 ∨ ∃ i j, d = B j - B i ∧ R i.1 j.1

def Match (B : Label w L → ZMod N) (R : α → α → Prop)
    (S T : Finset (ZMod N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, Allow B R (y-x)

def Frame (B : Label w L → ZMod N) (S : Finset (ZMod N)) (o : Bool) (t : ZMod N)
    (a : α) : Prop :=
  ∀ x ∈ S, ∃ i : Fin (L+w a), x = place B o t ⟨a,i⟩

lemma Match.diff (h : Match B R S T) {x y} (hx : x ∈ S) (hy : y ∈ T)
    (hne : y ≠ x) : ∃ i j, y-x = B i - B j := by
  obtain ⟨i,j,e,_⟩ := (h x hx y hy).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨j,i,e⟩

lemma Match.clique (h : Match B R S S) : Clique B S :=
  fun _ hx _ hy hne => h.diff hy hx hne

lemma Match.union (h : Match B R S T) (hS : Clique B S) (hT : Clique B T) :
    Clique B (S∪T) := by
  intro x hx y hy hne
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact hS x hx y hy hne
  · obtain ⟨i,j,e⟩ := h.diff hx hy (Ne.symm hne)
    exact ⟨j,i,by rw [← neg_sub y x, e, neg_sub]⟩
  · exact h.diff hy hx hne
  · exact hT x hx y hy hne

lemma Allow.identify {i j : Label w L} (h : Allow B R (B i - B j)) (hb : Incidence B)
    (hne : i ≠ j) : R j.1 i.1 := by
  obtain ⟨u,v,e,huv⟩ := h.resolve_left (sub_ne_zero.mpr (hb.inj.ne hne))
  obtain ⟨rfl,rfl⟩ := hb.diff hne e
  exact huv

lemma Match.read (h : Match B R S T) (hb : Incidence B)
    {i j : Label w L} {x y} (hx : x ∈ S) (hy : y ∈ T)
    (ex : x = place B o t i) (ey : y = place B o t j) (hne : x ≠ y) :
    if o then R i.1 j.1 else R j.1 i.1 := by
  have hij : i ≠ j := fun e => hne (by rw [ex,ey,e])
  have ha := h x hx y hy
  cases o <;> simp only [place, Bool.false_eq_true, ↓reduceIte] at ex ey ⊢
  · rw [ex,ey,show t - B j - (t - B i) = B i - B j by abel] at ha
    exact ha.identify hb hij
  · rw [ex,ey,show t + B j - (t + B i) = B j - B i by abel] at ha
    exact ha.identify hb (Ne.symm hij)

lemma Match.frame (h : Match B Eq S S) (hb : Incidence B) (big : 2 < S.card) :
    ∃ o t a, Frame B S o t a := by
  obtain ⟨o,t,hal⟩ := h.clique.align hb big
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨⟨a,i⟩,ex⟩ := hal x hx
  refine ⟨o,t,a,?_⟩
  intro y hy
  by_cases hne : x=y
  · exact ⟨i,hne ▸ ex⟩
  obtain ⟨⟨a',j⟩,ey⟩ := hal y hy
  have htag : a = a' := by
    have he := h.read hb hx hy ex ey hne
    cases o <;> simp_all only [Bool.false_eq_true, ↓reduceIte, eq_comm]
  subst a'
  exact ⟨j,ey⟩

lemma Frame.aligned {a : α} (h : Frame B S o t a) : Aligned B S o t := by
  intro x hx
  obtain ⟨i,e⟩ := h x hx
  exact ⟨⟨a,i⟩,e⟩

lemma Frame.card {a : α} (h : Frame B S o t a) : S.card ≤ L+w a := by
  let f := fun i : Fin (L+w a) => place B o t ⟨a,i⟩
  have sub : S ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨i,e⟩ := h x hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

def readSpin (r : α → α) (o : Bool) (a : α) : α := if o then a else r a

/- The union of adjacent columns is itself a clique. Its common
   orientation decodes the edge in the specified direction, after
   reversing both spins when necessary. -/
lemma Match.step (h : Match B R S T) (hb : Incidence B)
    (hS : Match B Eq S S) (hT : Match B Eq T T)
    (bigS : 2 < S.card) (bigT : 2 < T.card)
    {a a' : α} (hs : Frame B S o t a) (ht : Frame B T o' t' a')
    {r : α → α} (hr : ∀ a b, R a b → R (r b) (r a)) :
    R (readSpin r o a) (readSpin r o' a') := by
  have ss := Finset.subset_union_left (s₁:=S) (s₂:=T)
  have st := Finset.subset_union_right (s₁:=S) (s₂:=T)
  obtain ⟨d,u,ha⟩ := (h.union hS.clique hT.clique).align hb
    (bigS.trans_le (Finset.card_le_card ss))
  obtain ⟨rfl,rfl⟩ := (ha.subset ss).unique hs.aligned hb bigS
  obtain ⟨rfl,rfl⟩ := (ha.subset st).unique ht.aligned hb bigT
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) x
  obtain ⟨i,ei⟩ := hs x hx
  obtain ⟨j,ej⟩ := ht y hy
  have he := h.read hb hx hy ei ej (Ne.symm hne)
  cases d <;> simp only [readSpin, Bool.false_eq_true, ↓reduceIte] at he ⊢
  · exact hr a' a he
  · exact he
end Frames

abbrev Point := ℤ × ℤ × ℤ

noncomputable section
open scoped Classical

def offsets (A : Set Point) (z i j : ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun k : ℕ => (z + (k : ℤ),i,j) ∈ A)

def column (A : Set Point) (z i j : ℤ) (N : ℕ) : Finset (ZMod N) :=
  (offsets A z i j N).image (fun k : ℕ => ((z + (k : ℤ) : ℤ) : ZMod N))

lemma column_card (A : Set Point) (z i j : ℤ) (N : ℕ) :
    (column A z i j N).card = window N A z i j := by
  unfold column
  change _ = (offsets A z i j N).card
  apply Finset.card_image_of_injOn
  intro k hk l hl he
  have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hl' := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  simp only [Int.cast_add, Int.cast_natCast, add_right_inj] at he
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hk', ZMod.val_natCast_of_lt hl'] at hv

lemma column_mem {A : Set Point} {z i j : ℤ} {x : ZMod N}
    (h : x ∈ column A z i j N) :
    ∃ k : ℕ, k < N ∧ (z + (k : ℤ),i,j) ∈ A ∧ ((z+(k:ℤ):ℤ) : ZMod N) = x := by
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
  obtain ⟨hk',ha⟩ := Finset.mem_filter.mp hk
  exact ⟨k, Finset.mem_range.mp hk', ha, he⟩

def boxes (N : ℕ) : Finset Point :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Finset.Icc (-1:ℤ) 1) ×ˢ (Finset.Icc (-1:ℤ) 1)

def Legal (B : Label w L → ZMod N) (R T : α → α → Prop) (g : Point) : Prop :=
  (g.2.1 = 0 → g.2.2 = 0 → Allow B Eq (g.1 : ZMod N)) ∧
  (g.2.1 = 1 → g.2.2 = 0 → Allow B R (g.1 : ZMod N)) ∧
  (g.2.1 = 0 → g.2.2 = 1 → Allow B T (g.1 : ZMod N))

/- Forbid both signs of any violation within the finite box. Every pair
   in two neighboring windows lies within this box of differences. -/
def forbidden (B : Label w L → ZMod N) (R T : α → α → Prop) : Finset Point :=
  (boxes N).filter fun g => ¬ Legal B R T g ∨ ¬ Legal B R T (-g)

variable {B : Label w L → ZMod N} {R Q : α → α → Prop} {A : Set Point}

lemma symmetric (g : Point) (h : g ∈ forbidden B R Q) : -g ∈ forbidden B R Q := by
  obtain ⟨hbox,hbad⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_, by simpa using hbad.symm⟩
  simp only [boxes, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hbox ⊢
  omega

lemma read_legal (h : FreeD (forbidden B R Q) A) {z i j i' j' : ℤ}
    {x y : ZMod N} (hx : x ∈ column A z i j N) (hy : y ∈ column A z i' j' N)
    (hi : -1 ≤ i'-i ∧ i'-i ≤ 1) (hj : -1 ≤ j'-j ∧ j'-j ≤ 1) :
    (i'-i = 0 → j'-j = 0 → Allow B Eq (y-x)) ∧
    (i'-i = 1 → j'-j = 0 → Allow B R (y-x)) ∧
    (i'-i = 0 → j'-j = 1 → Allow B Q (y-x)) := by
  obtain ⟨k,hk,ha,rfl⟩ := column_mem hx
  obtain ⟨l,hl,hb,rfl⟩ := column_mem hy
  have he : Legal B R Q ((z+(l:ℤ),i',j')-(z+(k:ℤ),i,j)) := by
    by_contra hn
    apply h _ hb _ ha
    refine Finset.mem_filter.mpr ⟨?_,Or.inl hn⟩
    simp only [boxes, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    omega
  simpa only [Legal,Prod.fst_sub,Prod.snd_sub,Int.cast_sub] using he

lemma upper [Nonempty α] (hB : Incidence B) (r : α → α) (rwgt : ∀ a, w (r a) = w a)
    (rr : ∀ a b, R a b → R (r b) (r a)) (rq : ∀ a b, Q a b → Q (r b) (r a))
    (h : FreeD (forbidden B R Q) A) (z : ℤ) :
    ∃ a : ℤ → ℤ → α, ∀ i j : ℤ, 3 ≤ window N A z i j →
      window N A z i j ≤ L + w (a i j) ∧
      (3 ≤ window N A z (i+1) j → R (a i j) (a (i+1) j)) ∧
      (3 ≤ window N A z i (j+1) → Q (a i j) (a i (j+1))) := by
  let C := fun i j : ℤ => column A z i j N
  have hs (i j : ℤ) : Match B Eq (C i j) (C i j) := by
    intro x hx y hy
    exact (read_legal h hx hy (by omega) (by omega)).1 (by omega) (by omega)
  have hr (i j : ℤ) : Match B R (C i j) (C (i+1) j) := by
    intro x hx y hy
    exact (read_legal h hx hy (by omega) (by omega)).2.1 (by omega) (by omega)
  have hq (i j : ℤ) : Match B Q (C i j) (C i (j+1)) := by
    intro x hx y hy
    exact (read_legal h hx hy (by omega) (by omega)).2.2 (by omega) (by omega)
  have hc (i j : ℤ) : (C i j).card = window N A z i j := column_card _ _ _ _ _
  have hfr (i j : ℤ) : ∃ o t a, 2 < (C i j).card → Frame B (C i j) o t a := by
    by_cases hg : 2 < (C i j).card
    · obtain ⟨o,t,a,ha⟩ := (hs i j).frame hB hg
      exact ⟨o,t,a,fun _ => ha⟩
    · exact ⟨true,0,Classical.arbitrary α,fun he => (hg he).elim⟩
  choose o t a ha using hfr
  refine ⟨fun i j => readSpin r (o i j) (a i j), ?_⟩
  intro i j
  rw [← hc, ← hc, ← hc]
  intro hg
  refine ⟨?_,fun hk => (hr i j).step hB (hs _ _) (hs _ _) hg hk (ha _ _ hg) (ha _ _ hk) rr,
    fun hk => (hq i j).step hB (hs _ _) (hs _ _) hg hk (ha _ _ hg) (ha _ _ hk) rq⟩
  have bound := (ha i j hg).card
  cases hcase : o i j <;> simpa [readSpin,hcase,rwgt] using bound

/- Repeating the full set of labels for each spin makes every
   consecutive window of length N attain the desired count. -/
def realize (B : Label w L → ZMod N) (a : ℤ → ℤ → α) : Set Point :=
  {p | ∃ k : Fin (L+w (a p.2.1 p.2.2)), (p.1 : ZMod N) = B ⟨a p.2.1 p.2.2,k⟩}

lemma realization_legal (a : ℤ → ℤ → α) (hr : ∀ i j, R (a i j) (a (i+1) j))
    (hq : ∀ i j, Q (a i j) (a i (j+1))) (u v : Point)
    (hu : u ∈ realize B a) (hv : v ∈ realize B a) : Legal B R Q (u-v) := by
  rcases u with ⟨z',i',j'⟩
  rcases v with ⟨z,i,j⟩
  obtain ⟨k',ek'⟩ := hu
  obtain ⟨k,ek⟩ := hv
  simp only [Legal,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  refine ⟨?_,?_,?_⟩
  · intro hi hj
    refine Or.inr ⟨⟨a i j,k⟩,⟨a i' j',k'⟩,congrArg₂ (· - ·) ek' ek,?_⟩
    change a i j = a i' j'
    rw [show i'=i by omega,show j'=j by omega]
  · intro hi hj
    refine Or.inr ⟨⟨a i j,k⟩,⟨a i' j',k'⟩,congrArg₂ (· - ·) ek' ek,?_⟩
    change R (a i j) (a i' j')
    rw [show i'=i+1 by omega,show j'=j by omega]
    exact hr i j
  · intro hi hj
    refine Or.inr ⟨⟨a i j,k⟩,⟨a i' j',k'⟩,congrArg₂ (· - ·) ek' ek,?_⟩
    change Q (a i j) (a i' j')
    rw [show i'=i by omega,show j'=j+1 by omega]
    exact hq i j

lemma realization_free (a : ℤ → ℤ → α) (hr : ∀ i j, R (a i j) (a (i+1) j))
    (hq : ∀ i j, Q (a i j) (a i (j+1))) : FreeD (forbidden B R Q) (realize B a) := by
  intro u hu v hv bad
  rcases (Finset.mem_filter.mp bad).2 with h|h
  · exact h (realization_legal a hr hq u v hu hv)
  · rw [neg_sub] at h
    exact h (realization_legal a hr hq v u hv hu)

lemma realization_card [NeZero N] (hB : Incidence B) (a : ℤ → ℤ → α) (z i j : ℤ) :
    window N (realize B a) z i j = L+w (a i j) := by
  let f : Fin (L+w (a i j)) → ZMod N := fun k => B ⟨a i j,k⟩
  have hf : Function.Injective f := by
    intro u v huv
    have e : (⟨a i j,u⟩ : Label w L) = ⟨a i j,v⟩ := hB.inj huv
    simpa using e
  have he : column (realize B a) z i j N = Finset.univ.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,⟨u,hu⟩,rfl⟩ := column_mem hx
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu.symm⟩
    · intro hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      let y := f u - (z : ZMod N)
      have hy : ((z + (y.val : ℤ) : ℤ) : ZMod N) = f u := by
        rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact add_sub_cancel _ _
      refine Finset.mem_image.mpr ⟨y.val,?_,hy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt y),u,hy⟩
  rw [← column_card,he,Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin]

end
end Register

open Register
/-- Encode a finite system of weighted spins by a symmetric set of
forbidden differences in three dimensions. Any window containing
at least three points determines a spin and pays at most its weight
plus L. A valid spin field attains all the prescribed counts. -/
theorem encode {α : Type} [Fintype α] [Nonempty α] (w : α → ℕ) (L : ℕ)
    (R T : α → α → Prop) (r : α → α)
    (rwgt : ∀ a, w (r a) = w a)
    (rr : ∀ a b, R a b → R (r b) (r a)) (rt : ∀ a b, T a b → T (r b) (r a)) :
    ∃ (N : ℕ) (F : Finset (ℤ × ℤ × ℤ)), 0 < N ∧ (∀ g ∈ F, -g ∈ F) ∧
      (∀ A, FreeD F A → ∀ z : ℤ, ∃ a : ℤ → ℤ → α, ∀ i j : ℤ,
        3 ≤ window N A z i j →
          window N A z i j ≤ L + w (a i j) ∧
          (3 ≤ window N A z (i+1) j → R (a i j) (a (i+1) j)) ∧
          (3 ≤ window N A z i (j+1) → T (a i j) (a i (j+1)))) ∧
      (∀ a : ℤ → ℤ → α, (∀ i j, R (a i j) (a (i+1) j)) →
        (∀ i j, T (a i j) (a i (j+1))) →
         ∃ A, FreeD F A ∧ ∀ z i j : ℤ, window N A z i j = L + w (a i j)) := by
  obtain ⟨N,hN,B,hB⟩ := exists_code (Label w L)
  let _ : NeZero N := ⟨ne_of_gt hN⟩
  refine ⟨N, forbidden B R T, hN, symmetric, ?_, ?_⟩
  · exact fun _ h z => upper hB r rwgt rr rt h z
  · intro a ha ht
    exact ⟨Register.realize B a, realization_free a ha ht, realization_card hB a⟩

end Pk

noncomputable section
open Filter Topology
open OMA.S_mo_454946

namespace Pk

def coords : Grid ≃+ (Fin 4 → ℤ) where
  toFun u := ![u.1, u.2.1, u.2.2.1, u.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl

namespace Cubes

private abbrev Lattice := Fin 4 → ℤ

private def cube (n : ℕ) : Finset Lattice :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem in_cube (v : Lattice) (n : ℕ) :
    v ∈ cube n ↔ ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ (n : ℤ) := by
  unfold cube
  rw [Finset.mem_Icc]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private def vol (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) ^ 4

private theorem vol_pos (n : ℕ) : 0 < vol n := by unfold vol; positivity

private theorem cube_size (n : ℕ) : ((cube n).card : ℝ) = vol n := by
  have hz : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by omega
  simp [vol, cube, Pi.card_Icc, Int.card_Icc, hz]

private def val (f : E) (v : Lattice) : ℝ := ev f (coords.symm v)

private def avg (f : E) (n : ℕ) : ℝ := (∑ v ∈ cube n, val f v) / vol n

private theorem avg_mark (U : Set Grid) :
    liminf (avg (mark U)) atTop = lowerDensity (coords '' U) := by
  classical
  unfold lowerDensity
  congr 1
  funext n
  have hs :
      (coords '' U ∩ {v | ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ (n : ℤ)}) =
      (↑((cube n).filter (fun v => coords.symm v ∈ U)) : Set Lattice) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, in_cube]
    rw [and_comm]
    simp [Set.mem_image, ← AddEquiv.eq_symm_apply]
  unfold avg val
  simp only [hs, Set.ncard_coe_finset, ev_mark, Finset.sum_boole, vol]

private theorem sum_bd (f : E) {C : ℝ} (hf : bd f C) (s : Finset Lattice) :
    |∑ v ∈ s, val f v| ≤ (s.card : ℝ) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [val] using (Finset.sum_le_sum (s := s) (fun v _ => hf (coords.symm v)))

private theorem avg_bd (f : E) {C : ℝ} (hf : bd f C) (n : ℕ) :
    |avg f n| ≤ C := by
  have hp := vol_pos n
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm C, ← cube_size]
  exact sum_bd f hf _

private theorem avg_lim (L : Ultrafilter ℕ) (f : E) :
    Tendsto (avg f) L (𝓝 (limUnder L (avg f))) := by
  obtain ⟨C,hC⟩ := f.property
  apply tendsto_nhds_limUnder
  obtain ⟨r, _, hr⟩ := isCompact_Icc (a := -C) (b := C) |>.ultrafilter_le_nhds
    (L.map (avg f)) (le_principal_iff.mpr (show ∀ᶠ n in (L : Filter ℕ),
      avg f n ∈ Set.Icc (-C) C from Eventually.of_forall (fun n => abs_le.mp (avg_bd f hC n))))
  exact ⟨r,hr⟩

private theorem rad (w : Lattice) : ∃ k : ℕ, w ∈ cube k := by
  let k := Finset.univ.sup (fun i => (w i).natAbs)
  refine ⟨k, (in_cube _ _).mpr (fun i => ?_)⟩
  have h : (w i).natAbs ≤ k :=
    Finset.le_sup (f := fun i => (w i).natAbs) (Finset.mem_univ i)
  omega

private theorem sum_edge (f : E) {C : ℝ} (hf : bd f C) (s : Finset Lattice)
    (n k : ℕ) (hs : s ⊆ cube (n+k)) (hc : s.card = (cube n).card) :
    |(∑ v ∈ cube (n+k), val f v) - ∑ v ∈ s, val f v| ≤ (vol (n+k) - vol n) * C := by
  rw [← Finset.sum_sdiff_eq_sub hs]
  have h := sum_bd f hf (cube (n+k) \ s)
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs),
    hc, cube_size, cube_size] at h
  exact h

private theorem shift_est (f : E) (w : Grid) {C : ℝ} (hf : bd f C)
    (n k : ℕ) (hw : coords w ∈ cube k) :
    |avg (tr w f) n - avg f n| ≤ 2 * C * (vol (n+k) / vol n - 1) := by
  let shift : Lattice ↪ Lattice := ⟨fun v => v + coords w, fun _ _ h => add_right_cancel h⟩
  have hs : (cube n).map shift ⊆ cube (n+k) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    refine (in_cube _ _).mpr (fun i => ?_)
    have hv' := (in_cube _ _).mp hv i
    have hw' := (in_cube _ _).mp hw i
    change -(↑(n+k) : ℤ) ≤ v i + coords w i ∧ v i + coords w i ≤ ↑(n+k)
    omega
  have hi : cube n ⊆ cube (n+k) := by
    intro v hv
    refine (in_cube _ _).mpr (fun i => ?_)
    have hv' := (in_cube _ _).mp hv i
    omega
  have h₁ := sum_edge f hf _ n k hs (Finset.card_map _)
  have h₂ := sum_edge f hf _ n k hi rfl
  have hsum : (∑ v ∈ (cube n).map shift, val f v) = ∑ v ∈ cube n, val (tr w f) v := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    change ev f (coords.symm (v + coords w)) = ev f (coords.symm v + w)
    rw [map_add, AddEquiv.symm_apply_apply]
  rw [hsum, abs_sub_comm] at h₁
  have hp := vol_pos n
  unfold avg
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sub_le _ (∑ v ∈ cube (n+k), val f v) _).trans ((add_le_add h₁ h₂).trans ?_)
  apply le_of_eq
  field_simp
  ring

private theorem edge_lim (k : ℕ) (C : ℝ) :
    Tendsto (fun n => 2 * C * (vol (n+k) / vol n - 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => 1 + (2 * (k : ℝ)) / (2 * (n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 2 * (k : ℝ))).div_atTop ht)
  have hv : Tendsto (fun n : ℕ => vol (n+k) / vol n) atTop (𝓝 1) := by
    have he (n : ℕ) : vol (n+k) / vol n = (1 + (2 * (k : ℝ)) / (2 * (n : ℝ) + 1)) ^ 4 := by
      unfold vol
      rw [← div_pow, Nat.cast_add]
      congr 1
      field_simp
      ring
    simpa only [he, one_pow] using hr.pow 4
  simpa using ((tendsto_const_nhds (x := 2 * C)).mul (hv.sub (tendsto_const_nhds (x := (1 : ℝ)))))

-- Every ultralimit of the cube averages is a translation-invariant mean.
private def toMean (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop) : Mean where
  m :=
    { toFun := fun f => limUnder L (avg f)
      map_add' := by
        intro f g
        refine tendsto_nhds_unique (avg_lim L (f+g)) ?_
        have he : avg (f+g) = fun n => avg f n + avg g n := by
          funext n
          simp [avg, val, Finset.sum_add_distrib, add_div]
        rw [he]
        exact (avg_lim L f).add (avg_lim L g)
      map_smul' := by
        intro r f
        refine tendsto_nhds_unique (avg_lim L (r • f)) ?_
        have he : avg (r • f) = fun n => r * avg f n := by
          funext n
          simp [avg, val, ← Finset.mul_sum, mul_div_assoc]
        rw [he]
        exact (tendsto_const_nhds (x := r)).mul (avg_lim L f) }
  mono := by
    intro f g h
    apply le_of_tendsto_of_tendsto (avg_lim L f) (avg_lim L g)
    exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => h (coords.symm v))) (vol_pos n).le
  one := by
    refine tendsto_nhds_unique (avg_lim L 1) ?_
    have h : avg 1 = fun _ => 1 := by
      funext n
      simp [avg, val, cube_size, (vol_pos n).ne']
    rw [h]
    exact tendsto_const_nhds
  inv := by
    intro w f
    obtain ⟨k,hk⟩ := rad (coords w)
    obtain ⟨C,hC⟩ := f.property
    have h := le_of_tendsto_of_tendsto ((avg_lim L (tr w f)).sub (avg_lim L f)).abs
      ((edge_lim k C).mono_left hL) (Eventually.of_forall (fun n => shift_est f w hC n k hk))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Cubes
open Cubes

theorem mean_density (U : Set Grid) :
    ∃ M : Mean, M.m (mark U) = lowerDensity (coords '' U) := by
  obtain ⟨C,hC⟩ := (mark U).property
  have h := fun n => abs_le.mp (avg_bd (mark U) hC n)
  have hc : IsBoundedUnder (· ≤ ·) atTop (avg (mark U)) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (h n).2))
  have hb : IsBoundedUnder (· ≥ ·) atTop (avg (mark U)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => (h n).1))
  obtain ⟨x,hx,ht⟩ := exists_seq_tendsto_liminf hc.isCoboundedUnder_ge hb
  let L := (Ultrafilter.of atTop).map x
  have hL : (L : Filter ℕ) ≤ atTop := ht.mono_left (Ultrafilter.of_le atTop)
  refine ⟨toMean L hL, ?_⟩
  rw [← avg_mark]
  refine tendsto_nhds_unique (avg_lim L (mark U)) ?_
  change Tendsto (avg (mark U)) (Filter.map x (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)) _
  rw [tendsto_map'_iff]
  exact hx.mono_left (Ultrafilter.of_le atTop)

namespace Coverage

private def covered (S : Finset Grid) (A : Set Grid) : Set Grid :=
  {u | ∃ p ∈ S, u + -p ∈ A}

private theorem eval_sum (S : Finset Grid) (g : Grid → E) (u : Grid) :
    ev (∑ p ∈ S, g p) u = ∑ p ∈ S, ev (g p) u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, ev_add, ih]

private theorem mark_cov {S : Finset Grid} {A : Set Grid} (ha : Separated S A) :
    mark (covered S A) = ∑ p ∈ S, tr (-p) (mark A) := by
  classical
  apply ev_ext
  intro u
  rw [eval_sum, ev_mark]
  simp only [ev_tr, ev_mark]
  by_cases h : u ∈ covered S A
  · rw [if_pos h]
    obtain ⟨p,hp,hu⟩ := h
    rw [Finset.sum_eq_single p, if_pos hu]
    · intro q hq hn
      apply if_neg
      intro hv
      have he := ha _ hv _ hu _ hq _ hp (by abel)
      exact hn (neg_injective (add_left_cancel he))
    · exact fun hn => False.elim (hn hp)
  · rw [if_neg h]
    exact (Finset.sum_eq_zero (fun p hp => if_neg (fun hu => h ⟨p,hp,hu⟩))).symm

private theorem cov_mean (M : Mean) {S : Finset Grid} {A : Set Grid} (ha : Separated S A) :
    M.m (mark (covered S A)) = (S.card : ℝ) * M.m (mark A) := by
  rw [mark_cov ha, map_sum]
  simp [M.inv]

private theorem translate_iff {a v : Grid} {S : Finset Grid} :
    coords v ∈ translate (coords a) (S.map coords.toEquiv.toEmbedding) ↔
      ∃ p ∈ S, v = a + p := by
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    exact ⟨p,hp,coords.injective (by rw [map_add]; exact he)⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coords p, Finset.mem_map.mpr ⟨p,hp,rfl⟩, map_add _ _ _⟩

private theorem cov_eq (S : Finset Grid) (A : Set Grid) :
    {v | ∃ a ∈ coords '' A, v ∈ translate a (S.map coords.toEquiv.toEmbedding)} =
      coords '' covered S A := by
  ext v
  obtain ⟨u,rfl⟩ := coords.surjective v
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,ht⟩
    obtain ⟨p,hp,rfl⟩ := translate_iff.mp ht
    exact ⟨b+p, ⟨p,hp,by simpa using hb⟩, rfl⟩
  · rintro ⟨w,⟨p,hp,hw⟩,he⟩
    obtain rfl := coords.injective he
    refine ⟨coords (w + -p), ⟨_,hw,rfl⟩, translate_iff.mpr ⟨p,hp,?_⟩⟩
    simp

private theorem sep_iff (S : Finset Grid) (A : Set Grid) :
    (∀ a ∈ coords '' A, ∀ b ∈ coords '' A, a ≠ b →
      Disjoint (translate a (S.map coords.toEquiv.toEmbedding))
               (translate b (S.map coords.toEquiv.toEmbedding))) ↔ Separated S A := by
  constructor
  · intro hd a ha b hb p hp q hq he
    by_contra hn
    have d := hd (coords a) ⟨a,ha,rfl⟩ (coords b) ⟨b,hb,rfl⟩ (coords.injective.ne hn)
    have ht : coords (a+p) ∈ translate (coords a) (S.map coords.toEquiv.toEmbedding) :=
      translate_iff.mpr ⟨p,hp,rfl⟩
    exact Set.disjoint_left.mp d ht (translate_iff.mpr ⟨q,hq,he⟩)
  · rintro hs _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨v,rfl⟩ := coords.surjective z
    obtain ⟨p,hp,rfl⟩ := translate_iff.mp hz
    obtain ⟨q,hq,he⟩ := translate_iff.mp hz'
    exact hn (congrArg coords (hs a ha b hb p hp q hq he))

end Coverage
open Coverage

theorem pack_bound (S : Finset Grid) (r : ℝ)
    (hu : ∀ A : Set Grid, Separated S A → ∀ M : Mean, M.m (mark A) ≤ r)
    (hl : ∃ A : Set Grid, Separated S A ∧ ∀ M : Mean, M.m (mark A) = r) :
    packingDensity (S.map coords.toEquiv.toEmbedding) = (S.card : ℝ) * r := by
  unfold packingDensity
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨A,ha,hA⟩ := hl
    refine ⟨coords '' A, (sep_iff _ _).mpr ha, ?_⟩
    obtain ⟨M,hM⟩ := mean_density (covered S A)
    rw [cov_eq, ← hM, cov_mean M ha, hA]
  · rintro z ⟨B,hb,rfl⟩
    let A := coords ⁻¹' B
    have he : coords '' A = B := Set.image_preimage_eq B coords.surjective
    rw [← he] at hb ⊢
    have ha := (sep_iff S A).mp hb
    obtain ⟨M,hM⟩ := mean_density (covered S A)
    rw [cov_eq, ← hM, cov_mean M ha]
    exact mul_le_mul_of_nonneg_left (hu A ha M) (Nat.cast_nonneg _)

end Pk
end

noncomputable section
namespace Pk
namespace Energy

def ab (f : E) : E := ⟨fun u => |ev f u|, by
  obtain ⟨C,hC⟩ := f.property
  exact ⟨C, fun u => (abs_abs _).le.trans (hC u)⟩⟩
def D (h : Grid) (f : E) := tr h f - f
def H (h : Grid) (f : E) := (2 : ℝ)⁻¹ • (tr h f + f)
def J (h : Grid) (f : E) := H h (H h f)

@[simp] theorem ev_ab (f : E) (u : Grid) : ev (ab f) u = |ev f u| := rfl
@[simp] theorem ev_D (h : Grid) (f : E) (u : Grid) :
    ev (D h f) u = ev f (u+h) - ev f u := rfl
@[simp] theorem ev_H (h : Grid) (f : E) (u : Grid) :
    ev (H h f) u = 2⁻¹ * (ev f (u+h) + ev f u) := rfl

variable {h k : Grid} {f g a b r : E} {c t δ : ℝ}

theorem tr2 (u h : Grid) : u+(h+h)=u+h+h := (add_assoc _ _ _).symm

theorem hd (h k : Grid) (f : E) : D k (H h f) = H h (D k f) := by
  apply ev_ext
  intro u
  simp only [ev_D, ev_H, add_right_comm u k h]
  ring

theorem d_double (h : Grid) (a : E) :
    J h (D h (D h a)) = D (h+h) (D (h+h) ((4:ℝ)⁻¹ • a)) := by
  apply ev_ext
  intro u
  simp only [J, ev_D, ev_H, ev_smul, tr2]
  ring

theorem j_decomp (h k : Grid) (f g r a b : E)
    (e : f-g-r = D h (D h a) + D k (D k b)) :
    J h f - J h g - J h r =
      D (h+h) (D (h+h) ((4:ℝ)⁻¹ • a)) + D k (D k (J h b)) := by
  calc
    _ = J h (f-g-r) := by apply ev_ext; intro u; simp only [J, ev_H, ev_sub]; ring
    _ = J h (D h (D h a)) + J h (D k (D k b)) := by
      rw [e]
      apply ev_ext; intro u; simp only [J, ev_H, ev_add]; ring
    _ = _ := by rw [d_double]; simp only [J,hd]

theorem sm_decomp (h k : Grid) (f g r a b : E)
    (e : f-g-r = D h (D h a) + D k (D k b)) :
    J k (J h f) - J k (J h g) - J k (J h r) =
      D (h+h) (D (h+h) (J k ((4:ℝ)⁻¹ • a))) +
      D (k+k) (D (k+k) ((4:ℝ)⁻¹ • J h b)) := by
  have t := j_decomp h k f g r a b e
  rw [add_comm (D (h+h) _)] at t
  exact (j_decomp k (h+h) _ _ _ (J h b) ((4:ℝ)⁻¹ • a) t).trans (add_comm _ _)

theorem bdD (h : Grid) (hf : bd f c) : bd (D h f) (c+c) := by
  intro u
  rw [ev_D]
  exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))

theorem bdH (h : Grid) (hf : bd f c) : bd (H h f) c := by
  intro u
  rw [ev_H, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  linarith [abs_add_le (ev f (u+h)) (ev f u), hf (u+h), hf u]

theorem bdScaled (hf : bd f (20*t^2)) :
    bd ((4:ℝ)⁻¹ • f) (20*(t/2)^2) := by
  intro u
  rw [ev_smul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4⁻¹)]
  linarith [hf u]

theorem bdDiff (h : Grid) (hf : bd (f-g-r) c) :
    bd (H h f - H h g - H h r) c := by
  have he : H h f - H h g - H h r = H h (f-g-r) := by
    apply ev_ext; intro u; simp only [ev_sub,ev_H]; ring
  rw [he]; exact bdH h hf

variable (M : Mean)

theorem meanH (h : Grid) (f : E) : M.m (H h f) = M.m f := by
  simp only [H,map_smul,map_add, M.inv, smul_eq_mul]; ring

theorem ach (h : Grid) (f : E) : M.m (ab (H h f)) ≤ M.m (ab f) := by
  rw [← meanH M h (ab f)]
  apply M.mono
  intro u
  simp only [ev_ab, ev_H, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)

theorem acd (h k : Grid) (f : E) :
    M.m (ab (D h (H k f))) ≤ M.m (ab (D h f)) := by
  rw [hd]; exact ach M _ _

theorem acj (h k : Grid) (f : E) :
    M.m (ab (D h (J k f))) ≤ M.m (ab (D h f)) :=
  (acd M _ _ _).trans (acd M _ _ _)

theorem doubleL (h : Grid) (f : E) :
    M.m (ab (D (h+h) f)) ≤ 2 * M.m (ab (D h f)) := by
  have e : M.m (ab (D (h+h) f)) ≤ M.m (tr h (ab (D h f)) + ab (D h f)) := by
    apply M.mono
    intro u
    simp only [ev_add,ev_tr,ev_ab,ev_D,tr2]
    exact abs_sub_le _ _ _
  rw [map_add,M.inv, ← two_mul (M.m _)] at e
  exact e

def energy (f g r : E) := M.m (f*g + r^2)

theorem splitE (h : Grid) (f g r : E) :
    4 * (energy M f g r - energy M (H h f) (H h g) (H h r)) =
      energy M (D h f) (D h g) (D h r) := by
  have e : D h f * D h g + (D h r)^2 =
      (2:ℝ) • (tr h (f*g+r^2) + (f*g+r^2)) -
        (4:ℝ) • (H h f * H h g + (H h r)^2) := by
    apply ev_ext
    intro u
    simp only [ev_add,ev_tr,ev_D,ev_H,ev_sub,ev_mul,ev_pow,ev_smul]
    ring
  unfold energy
  rw [e,map_sub,map_smul,map_add M.m (tr h _) _,M.inv,map_smul]
  simp only [smul_eq_mul]
  ring
theorem quad_bound (x y z a : ℝ) (h : |x-y-z| ≤ a) :
    -(a * |y|) ≤ x*y + z^2 := by
  have b := mul_le_mul_of_nonneg_right h (abs_nonneg y)
  rw [← abs_mul] at b
  nlinarith [neg_le_abs ((x-y-z)*y), sq_nonneg (y+z), sq_nonneg y, sq_nonneg z]

theorem move (h : Grid) (hc : 0 ≤ c) (he : bd (f-g-r) c)
    (hl : M.m (ab (D h g)) ≤ δ) :
    energy M (H h f) (H h g) (H h r) ≤ energy M f g r + c * δ / 2 := by
  have e : M.m ((-(c+c)) • ab (D h g)) ≤ energy M (D h f) (D h g) (D h r) := by
    apply M.mono
    intro u
    simp only [ev_smul,ev_ab,ev_add,ev_mul,ev_pow, neg_mul]
    apply quad_bound
    have t := bdD h he u
    simp only [ev_D, ev_sub] at t ⊢
    convert t using 2
    ring
  rw [map_smul,smul_eq_mul] at e
  linarith [splitE M h f g r, mul_le_mul_of_nonneg_left hl hc]

theorem move2 (h : Grid) (hc : 0 ≤ c) (he : bd (f-g-r) c)
    (hl : M.m (ab (D h g)) ≤ δ) :
    energy M (J h f) (J h g) (J h r) ≤ energy M f g r + c * δ := by
  unfold J
  linarith [move M h hc he hl, move M h hc (bdDiff h he) ((acd M h h g).trans hl)]

theorem move4 (h k : Grid) (hc : 0 ≤ c) (he : bd (f-g-r) c)
    (hl : M.m (ab (D h g)) ≤ δ) (hl' : M.m (ab (D k f)) ≤ δ) :
    energy M (J k (J h f)) (J k (J h g)) (J k (J h r)) ≤
      energy M f g r + 2*c*δ := by
  have b : bd (J h f - J h g - J h r) c := bdDiff h (bdDiff h he)
  -- Reverse the roles of the fields, negating the residual.
  have b' : bd (J h g - J h f - (0-J h r)) c := by
    intro u
    have e := b u
    simp only [ev_sub,ev_zero] at e ⊢
    rw [← abs_neg]
    convert e using 2
    ring
  have aux (x y z : E) : energy M y x (0-z) = energy M x y z := by
    unfold energy
    have qq : (0-z)^2 = z^2 := by apply ev_ext; intro u; simp only [ev_pow,ev_zero,ev_sub]; ring
    rw [mul_comm y x,qq]
  have rev (j : Grid) (x : E) : J j (0-x) = 0-J j x := by
    apply ev_ext; intro u; simp only [J,ev_H, ev_sub,ev_zero]; ring
  have w := move2 M k hc b' ((acj M k h f).trans hl')
  rw [rev,aux,aux] at w
  linarith [move2 M h hc he hl]

theorem coarse (_hc : 0 ≤ c) (e : bd (f-g-r) c) :
    -c^2 ≤ energy M f g r := by
  have y : M.m ((-c^2) • (1:E)) ≤ M.m (f*g + r^2) := by
    apply M.mono
    intro u
    have eq := e u
    simp only [ev_smul,ev_one,ev_add,ev_sub,ev_mul,ev_pow] at eq ⊢
    have h := pow_le_pow_left₀ (abs_nonneg _) eq 2
    rw [sq_abs] at h
    generalize ev f u = p, ev g u = q, ev r u = s at h ⊢
    nlinarith [sq_nonneg (p-s), sq_nonneg (q+s), sq_nonneg (p-q-s),sq_nonneg (p+q),sq_nonneg s]
  rw [map_smul,smul_eq_mul,M.one,mul_one] at y
  exact y

theorem induct_bound (n : ℕ) (h k : Grid) (ht : 0 ≤ t) (hl : 0 ≤ δ)
    (ha : bd a t) (hb : bd b t)
    (e : f-g-r = D h (D h a) + D k (D k b))
    (hx : M.m (ab (D h g)) ≤ δ) (hy : M.m (ab (D k f)) ≤ δ) :
    -(8*t)^2 * ((1:ℝ)/16)^n ≤ energy M f g r + 32*t*δ := by
  have be : bd (f-g-r) (8*t) := by
    rw [e]
    intro u
    rw [ev_add]
    refine (abs_add_le _ _).trans ?_
    linarith only [bdD h (bdD h ha) u, bdD k (bdD k hb) u]
  induction n generalizing h k a b f g r t δ with
  | zero =>
    rw [pow_zero,mul_one]
    linarith [coarse M (by positivity : 0 ≤ 8*t) be, mul_nonneg ht hl]
  | succ n ih =>
    have qa : bd (J k ((4:ℝ)⁻¹ • a)) (t/4) := by
      apply bdH; apply bdH
      intro u; rw [ev_smul,abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4⁻¹)]
      linarith [ha u]
    have qb : bd ((4:ℝ)⁻¹ • J h b) (t/4) := by
      intro u; rw [ev_smul,abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4⁻¹)]
      unfold J; linarith [bdH h (bdH h hb) u]
    have qx : M.m (ab (D (h+h) (J k (J h g)))) ≤ 2*δ :=
      (doubleL M h _).trans (mul_le_mul_of_nonneg_left
        ((acj M _ _ _).trans ((acj M _ _ _).trans hx)) (by norm_num))
    have qy : M.m (ab (D (k+k) (J k (J h f)))) ≤ 2*δ :=
      (doubleL M k _).trans (mul_le_mul_of_nonneg_left
        ((acj M _ _ _).trans ((acj M _ _ _).trans hy)) (by norm_num))
    have w := ih (h+h) (k+k) (by positivity : 0 ≤ t/4) (by positivity : 0 ≤ 2*δ)
      qa qb (sm_decomp h k _ _ _ _ _ e) qx qy
    have w := w (by
      rw [sm_decomp h k _ _ _ _ _ e]
      intro u; rw [ev_add]; refine (abs_add_le _ _).trans ?_
      linarith only [bdD (h+h) (bdD (h+h) qa) u, bdD (k+k) (bdD (k+k) qb) u])
    rw [pow_succ ((1:ℝ)/16) n]
    linarith only [w, move4 M h k (by positivity : 0 ≤ 8*t) be hx hy]

open Filter Topology
theorem correlation (h k : Grid) (ht : 0 ≤ t) (hl : 0 ≤ δ)
    (ha : bd a t) (hb : bd b t)
    (e : f-g-r = D h (D h a) + D k (D k b))
    (hx : M.m (ab (D h g)) ≤ δ) (hy : M.m (ab (D k f)) ≤ δ) :
    0 ≤ energy M f g r + 32*t*δ := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).const_mul (-(8*t)^2)
  rw [mul_zero] at lim
  exact le_of_tendsto lim (Eventually.of_forall fun n =>
    induct_bound M n h k ht hl ha hb e hx hy)

end Energy
end Pk
end

noncomputable section
namespace Pk
open Energy

theorem zeroDiff (M : Mean) (h : Grid) (f : E) : M.m (D h f) = 0 := by
  rw [D,map_sub,M.inv,sub_self]

theorem err_est (M : Mean) (h k : Grid) (X Y A B F G Q : E)
    (ha : bd A 20) (hb : bd B 20)
    (hQ : ∀ u, 0 ≤ ev Q u)
    (hr : ∀ u, |ev (X-Y-(D h (D h A) + D k (D k B))) u| ≤ 200 * ev Q u)
    (hb2 : bd (X-Y-(D h (D h A) + D k (D k B))) 200)
    (hxy : ∀ u, 2 * ev X u * ev Y u ≤ 1 + ev (D h F) u + ev (D k G) u + 900 * ev Q u)
    (hy : ∀ u, |ev (D h Y) u| ≤ 40 * ev Q u)
    (hx : ∀ u, |ev (D k X) u| ≤ 40 * ev Q u) :
    M.m X ≤ Real.sqrt 2 / 2 + 70000 * M.m Q := by
  let p := Real.sqrt 2 / 2
  let R := X-Y-(D h (D h A) + D k (D k B))
  have hq : 0 ≤ M.m Q := by
    rw [← map_zero M.m]
    exact M.mono hQ
  have eh : X - p • (1:E) - (Y - p • (1:E)) - R = D h (D h A) + D k (D k B) := by
    unfold R; abel
  have aux (d : Grid) (W : E) (w : ∀ u, |ev (D d W) u| ≤ 40 * ev Q u) :
      M.m (ab (D d (W - p • (1:E)))) ≤ 40 * M.m Q := by
    have he : D d (W - p • (1:E)) = D d W := by
      apply ev_ext; intro u; simp only [ev_D, ev_sub, ev_smul, ev_one]; ring
    rw [he]
    exact (M.mono (g := (40:ℝ) • Q) (f := ab (D d W)) w).trans_eq (by rw [map_smul,smul_eq_mul])
  have t := correlation M h k (by norm_num : (0:ℝ) ≤ 20)
    (by positivity : 0 ≤ 40 * M.m Q) ha hb eh (aux h Y hy) (aux k X hx)
  have small : M.m (R^2) ≤ 40000 * M.m Q := by
    have le : M.m (R^2) ≤ M.m ((40000:ℝ) • Q) := by
      apply M.mono
      intro u
      rw [ev_pow,ev_smul,←sq_abs]
      have hu : |ev R u| ≤ 200 := hb2 u
      have hv : |ev R u| ≤ 200 * ev Q u := hr u
      nlinarith [abs_nonneg (ev R u)]
    rwa [map_smul,smul_eq_mul] at le
  have diff : M.m X - M.m Y ≤ 200 * M.m Q := by
    have le : M.m R ≤ M.m ((200:ℝ) • Q) :=
      M.mono fun u => (le_abs_self _).trans (hr u)
    unfold R at le
    rwa [map_sub, map_sub, map_add, zeroDiff, zeroDiff, add_zero, sub_zero,
      map_smul, smul_eq_mul] at le
  have prod : 2 * M.m (X*Y) ≤ 1 + 900 * M.m Q := by
    have le : M.m ((2:ℝ) • (X*Y)) ≤ M.m (1 + D h F + D k G + (900:ℝ) • Q) := by
      apply M.mono; intro u
      simp only [ev_smul,ev_mul,ev_add,ev_one,←mul_assoc]
      exact hxy u
    rwa [map_smul,smul_eq_mul,map_add,map_add,map_add,M.one,zeroDiff,zeroDiff,
      map_smul,smul_eq_mul,add_zero,add_zero] at le
  have p2 : p^2 = 1/2 := by
    unfold p; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have p1 : 1/2 ≤ p := by
    have h : 0 ≤ p := by unfold p; positivity
    nlinarith
  have eq : energy M (X - p • (1:E)) (Y - p • (1:E)) R =
      M.m (X*Y) - p * M.m X - p * M.m Y + p^2 + M.m (R^2) := by
    have eq1 : (X - p • (1:E)) * (Y - p • (1:E)) =
        X*Y - p • X - p • Y + (p^2) • (1:E) := by
      apply ev_ext; intro u; simp only [ev_mul,ev_sub,ev_add,ev_smul,ev_one]; ring
    rw [energy,eq1,map_add,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
      M.one,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one]
  rw [eq] at t
  change M.m X ≤ p + 70000 * M.m Q
  have hmul := mul_le_mul_of_nonneg_left diff (by linarith : 0 ≤ p)
  by_contra! hf
  have hneg := mul_lt_mul_of_pos_left hf (by linarith : 0 < p)
  linarith only [t, small, prod, hmul, hneg, p2, mul_le_mul_of_nonneg_right p1 hq, hq]

end Pk
end

noncomputable section
namespace Pk
open Energy

def fee : ℕ := 100000000

def east : Grid := (0,0,1,0)
def north : Grid := (0,0,0,1)

theorem wt_eq (s : Spin) : (s.w : ℝ) = 20 + (s.x : ℝ) := by
  have y := (abs_le.mp s.bx).1
  have l : ((s.w : ℕ) : ℤ) = 20 + s.x := by unfold Spin.w; omega
  exact_mod_cast l

def sf (a : Grid → Spin) (f : Spin → ℤ) (hf : ∀ s, |f s| ≤ 20) : E :=
  ⟨fun u => (f (a u) : ℝ), 20, by intro u; dsimp only; exact_mod_cast hf (a u)⟩

theorem sf_bound (a : Grid → Spin) (f : Spin → ℤ) (hf : ∀ s, |f s| ≤ 20) :
    bd (sf a f hf) 20 := fun u => by
  change |(f (a u) : ℝ)| ≤ 20
  exact_mod_cast hf (a u)

@[simp] theorem ev_sf (a : Grid → Spin) (f : Spin → ℤ) (hf : ∀ s, |f s| ≤ 20) (u : Grid) :
    ev (sf a f hf) u = (f (a u) : ℝ) := rfl

def area (c : E) : E :=
  c + tr east c + tr north c + tr (-east) c + tr (-north) c

theorem m_area (c : E) (M : Mean) : M.m (area c) = 5 * M.m c := by
  simp only [area,map_add,M.inv]; ring

theorem nonneg_mark (c : Set Grid) (u : Grid) : 0 ≤ ev (mark c) u := by
  classical
  rw [ev_mark]; split <;> norm_num

theorem nonneg_area (c : Set Grid) (u : Grid) : 0 ≤ ev (area (mark c)) u := by
  simp only [area,ev_add,ev_tr]
  repeat' first | apply add_nonneg | apply nonneg_mark

def missing (C : E) := mark {u | ev C u < 3}

theorem links (a : Grid → Spin) (C : E)
    (ok : ∀ u : Grid, 3 ≤ ev C u →
      (3 ≤ ev C (u+east) → Spin.R (a u) (a (u+east))) ∧
      (3 ≤ ev C (u+north) → Spin.T (a u) (a (u+north))))
    {u : Grid} (e : ev (area (missing C)) u < 1) :
    Spin.R (a u) (a (u+east)) ∧ Spin.T (a u) (a (u+north)) ∧
    Spin.R (a (u + -east)) (a u) ∧ Spin.T (a (u + -north)) (a u) := by
  have t (v : Grid) (h : ev (missing C) v < 1) : 3 ≤ ev C v := by
    classical
    by_contra! hh
    simp [missing, ev_mark,hh] at h
  have n (v : Grid) : 0 ≤ ev (missing C) v := nonneg_mark _ _
  simp only [area, ev_add, ev_tr] at e
  have u0 := n u
  have u1 := n (u+east)
  have u2 := n (u+north)
  have u3 := n (u + -east)
  have u4 := n (u + -north)
  have l := t u (by linarith)
  have ve := (ok _ (t (u + -east) (by linarith))).1
  have vn := (ok _ (t (u + -north) (by linarith))).2
  rw [neg_add_cancel_right] at ve vn
  exact ⟨(ok _ l).1 (t _ (by linarith)),(ok _ l).2 (t _ (by linarith)),ve l,vn l⟩

private theorem d2 (a : E) (h u : Grid) :
    ev (D h (D h (tr (-h) a))) u =
    ev a (u+h) - 2 * ev a u + ev a (u + -h) := by
  simp only [ev_D,ev_tr, add_neg_cancel_right]
  ring

set_option maxHeartbeats 1200000 in
theorem score (a : Grid → Spin) (C : E)
    (ok : ∀ u : Grid, 3 ≤ ev C u →
      (3 ≤ ev C (u+east) → Spin.R (a u) (a (u+east))) ∧
      (3 ≤ ev C (u+north) → Spin.T (a u) (a (u+north)))) (M : Mean) :
    M.m (sf a Spin.x Spin.bx) ≤ Real.sqrt 2 / 2 + 70000 * M.m (area (missing C)) := by
  let X := sf a Spin.x Spin.bx
  let Y := sf a Spin.y Spin.by'
  let A := tr (-east) (sf a Spin.a Spin.ba)
  let B := tr (-north) (sf a Spin.b Spin.bb)
  let F := sf a Spin.fl Spin.bfl
  let G := sf a Spin.gd Spin.bgd
  let Q := area (missing C)
  let R := X-Y-(D east (D east A)+D north (D north B))
  have hA : bd A 20 := fun u => sf_bound a _ Spin.ba _
  have hB : bd B 20 := fun u => sf_bound a _ Spin.bb _
  have hX : bd X 20 := sf_bound a _ _
  have hY : bd Y 20 := sf_bound a _ _
  have hQ : ∀ u, 0 ≤ ev Q u := nonneg_area _
  have hR : bd R 200 := by
    intro u
    simp only [R,ev_sub,ev_add]
    refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) (abs_add_le _ _)) ?_)
    linarith only [hX u,hY u,bdD east (bdD east hA) u,bdD north (bdD north hB) u]
  refine err_est M east north X Y A B F G Q hA hB hQ ?_ hR ?_ ?_ ?_
  · intro u
    change |ev R u| ≤ _
    by_cases q : ev Q u < 1
    · obtain ⟨hr,ht,hl,hd⟩ := links a C ok q
      have z : ev R u = 0 := by
        simp only [R,A,B,X,Y,ev_sub,ev_add,d2,ev_sf,←hr.2.1,←ht.2.1,hl.2.2.1,hd.2.2.1]
        have w : (a u).x - (a u).y - ((a u).ar - 2*(a u).a + (a u).al +
            ((a u).bu - 2*(a u).b + (a u).bd0)) = 0 := sub_eq_zero.mpr (a u).second
        exact_mod_cast w
      rw [z,abs_zero]
      exact mul_nonneg (by norm_num) (hQ u)
    · linarith only [q,hR u]
  · intro u
    by_cases q : ev Q u < 1
    · obtain ⟨hr,ht,_⟩ := links a C ok q
      have w : 2 * ev X u * ev Y u - 1 = ev (D east F) u + ev (D north G) u := by
        simp only [X,Y,F,G,ev_D,ev_sf,←hr.2.2.2,←ht.2.2.2]
        exact_mod_cast (a u).first
      linarith only [w,hQ u]
    · have t := (abs_le.mp (bdD east (show bd F 20 from sf_bound a _ Spin.bfl) u)).1
      have v := (abs_le.mp (bdD north (show bd G 20 from sf_bound a _ Spin.bgd) u)).1
      have w := mul_le_mul (hX u) (hY u) (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at w
      linarith only [q,t,v,(le_abs_self _).trans w]
  · intro u
    by_cases q : ev Q u < 1
    · have hr := (links a C ok q).1
      have s : ev (D east Y) u = 0 := by simp only [Y,ev_D,ev_sf,hr.1,sub_self]
      rw [s,abs_zero]
      exact mul_nonneg (by norm_num) (hQ u)
    · linarith only [q,bdD east hY u]
  · intro u
    by_cases q : ev Q u < 1
    · have ht := (links a C ok q).2.1
      have s : ev (D north X) u = 0 := by simp only [X,ev_D,ev_sf,ht.1,sub_self]
      rw [s,abs_zero]
      exact mul_nonneg (by norm_num) (hQ u)
    · linarith only [q,bdD north hX u]
theorem estimate (C : E) (a : Grid → Spin)
    (ok : ∀ p z i j : ℤ, 3 ≤ ev C (p,z,i,j) →
      ev C (p,z,i,j) ≤ (fee:ℝ) + (Spin.w (a (p,z,i,j)):ℝ) ∧
      (3 ≤ ev C (p,z,i+1,j) → Spin.R (a (p,z,i,j)) (a (p,z,i+1,j))) ∧
      (3 ≤ ev C (p,z,i,j+1) → Spin.T (a (p,z,i,j)) (a (p,z,i,j+1)))) (M : Mean) :
    M.m C ≤ (fee:ℝ) + 20 + Real.sqrt 2 / 2 := by
  have good (u : Grid) (h : 3 ≤ ev C u) :
      ev C u ≤ (fee:ℝ) + (Spin.w (a u):ℝ) ∧
      (3 ≤ ev C (u+east) → Spin.R (a u) (a (u+east))) ∧
      (3 ≤ ev C (u+north) → Spin.T (a u) (a (u+north))) := by
    obtain ⟨p,z,i,j⟩ := u
    simpa [east,north] using ok p z i j h
  have bound := score a C (fun u h => (good u h).2) M
  rw [m_area] at bound
  have u : M.m C ≤ M.m (((fee:ℝ)+20) • (1:E) + sf a Spin.x Spin.bx -
      (350000:ℝ) • missing C) := by
    apply M.mono
    intro v
    classical
    simp only [ev_sub,ev_add,ev_smul,ev_one,ev_sf,missing,ev_mark,Set.mem_ofPred_eq]
    split
    · have low : (-20:ℝ) ≤ ((a v).x : ℝ) := by exact_mod_cast (abs_le.mp (a v).bx).1
      norm_num only [fee, Nat.cast_ofNat]
      linarith
    · rename_i h
      have t := (good v (not_lt.mp h)).1
      rw [wt_eq] at t
      linarith
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,M.one,mul_one] at u
  linarith only [bound,u]

theorem exact_count (C : E) (s : ℤ → ℤ → Spin) (U : ℤ → ℝ)
    (hu : ∀ i, |U i| ≤ 2)
    (hx : ∀ i j, ((s i j).x : ℝ) - Real.sqrt 2 / 2 = U (i+1) - U i)
    (eq : ∀ p z i j : ℤ, ev C (p,z,i,j) = (fee:ℝ) + (Spin.w (s i j):ℝ)) (M : Mean) :
    M.m C = (fee:ℝ) + 20 + Real.sqrt 2 / 2 := by
  let f : E := ⟨fun u => U u.2.2.1, 2, fun _ => hu _⟩
  have h : C = ((fee:ℝ)+20+Real.sqrt 2/2) • (1:E) + D east f := by
    apply ev_ext
    rintro ⟨p,z,i,j⟩
    rw [ev_add,ev_smul,ev_one,eq,wt_eq,ev_D]
    change (fee:ℝ) + (20 + ((s i j).x:ℝ)) = _ * 1 + (U (i+1) - U i)
    linarith only [hx i j]
  rw [h,map_add,map_smul,M.one,smul_eq_mul,mul_one,zeroDiff,add_zero]

end Pk
end

namespace Pk

/- The register density is the optimal mean count divided by the
   volume of the moving window. The additional coordinate converts
   forbidden differences into disjointness of translates. -/
private theorem window_bounds {α : Type} [Fintype α] [Nonempty α]
    (w : α → ℕ) (fee : ℕ) (hfee : 0 < fee)
    (R T : α → α → Prop) (r : α → α)
    (rwgt : ∀ a, w (r a) = w a)
    (rr : ∀ a b, R a b → R (r b) (r a)) (rt : ∀ a b, T a b → T (r b) (r a))
    (η : ℝ) (hη : Irrational η)
    (hu : ∀ (C : E) (a : Grid → α),
      (∀ p z i j : ℤ, 3 ≤ ev C (p,z,i,j) →
        ev C (p,z,i,j) ≤ (fee : ℝ) + w (a (p,z,i,j)) ∧
        (3 ≤ ev C (p,z,i+1,j) → R (a (p,z,i,j)) (a (p,z,i+1,j))) ∧
        (3 ≤ ev C (p,z,i,j+1) → T (a (p,z,i,j)) (a (p,z,i,j+1)))) →
      ∀ M : Mean, M.m C ≤ η)
    (hl : ∃ s : ℤ → ℤ → α,
      (∀ i j, R (s i j) (s (i+1) j)) ∧ (∀ i j, T (s i j) (s i (j+1))) ∧
      ∀ C : E, (∀ p z i j : ℤ, ev C (p,z,i,j) = (fee : ℝ) + w (s i j)) →
        ∀ M : Mean, M.m C = η) :
    ∃ (S : Finset Grid) (δ : ℝ), Irrational ((S.card : ℝ) * δ) ∧
      (∀ A : Set Grid, Separated S A → ∀ M : Mean, M.m (mark A) ≤ δ) ∧
      (∃ A : Set Grid, Separated S A ∧ ∀ M : Mean, M.m (mark A) = δ) := by
  classical
  obtain ⟨N,F,hN,hF,hdecode,hencode⟩ := encode w fee R T r rwgt rr rt
  obtain ⟨s,hs,ht,hsharp⟩ := hl
  obtain ⟨B,hB,hcount⟩ := hencode s hs ht
  have h0 : 0 ∉ F := by
    have hw : 0 < window N B 0 0 0 := by rw [hcount]; omega
    unfold window at hw
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hw
    have hb := (Finset.mem_filter.mp hk).2
    simpa only [sub_self] using hB _ hb _ hb
  obtain ⟨S,L,hSim⟩ := exists_simulates F hF
  have hL := hSim.pos
  have hv : 0 < (L:ℝ)*N := by positivity
  refine ⟨S, η / ((L:ℝ)*N), ?_, ?_, ?_⟩
  · apply Irrational.natCast_mul _ (Finset.card_pos.mpr hSim.nonempty).ne'
    rw [← Nat.cast_mul]
    exact hη.div_natCast (Nat.mul_pos hL hN).ne'
  · intro A hA M
    have aux (p z : ℤ) := layers hSim h0 N hA p z
    choose D hD hwindow using aux
    choose a ha using fun p z => hdecode (D p z) (hD p z) z
    have hbound : M.m (counts L N A) ≤ η := by
      refine hu _ (fun u => a u.1 u.2.1 u.2.2.1 u.2.2.2) ?_ M
      intro p z i j
      rw [hwindow, hwindow, hwindow]
      intro hg
      obtain ⟨bd,hR,hT⟩ := ha p z i j (by exact_mod_cast hg)
      refine ⟨by exact_mod_cast bd, fun hn => hR ?_, fun hn => hT ?_⟩
      · exact_mod_cast hn
      · exact_mod_cast hn
    rw [mcounts] at hbound
    exact (le_div_iff₀' hv).mpr hbound
  · obtain ⟨A,hA,hw⟩ := lift_layers hSim N hB
    refine ⟨A,hA,fun M => ?_⟩
    have he : M.m (counts L N A) = η := by
      refine hsharp _ ?_ M
      intro p z i j
      rw [hw,hcount,Nat.cast_add]
    rw [mcounts] at he
    rw [eq_div_iff hv.ne',mul_comm]
    exact he

private theorem irrational_count (fee : ℕ) :
    Irrational ((fee:ℝ) + 20 + Real.sqrt 2 / 2) := by
  have h := (irrational_sqrt_two.div_natCast (show (2:ℕ) ≠ 0 by decide)).natCast_add
    (fee+20)
  push_cast at h
  exact h

theorem conclusion : ∃ d : ℕ, 0 < d ∧ ∃ S : Finset (Fin d → ℤ),
    Irrational (OMA.S_mo_454946.packingDensity S) := by
  obtain ⟨s,U,hr,ht,hu,hx⟩ := Spin.attained
  obtain ⟨S,δ,hδ,hupper,hlower⟩ :=
    window_bounds Spin.w fee (by decide) Spin.R Spin.T Spin.refl Spin.rwgt Spin.rr Spin.rt
      _ (irrational_count fee) estimate
      ⟨s,hr,ht,fun C => exact_count C s U hu hx⟩
  refine ⟨4,by decide,S.map coords.toEquiv.toEmbedding,?_⟩
  rw [pack_bound S δ hupper hlower]
  exact hδ

end Pk

theorem OMA.solution : type_of% @OMA.S_mo_454946.main := by
  exact Pk.conclusion

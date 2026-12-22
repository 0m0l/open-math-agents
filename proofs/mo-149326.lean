import OMAStatements.S_mo_149326

/-!
Disproof of Diestel's fourth problem (1973; MathOverflow 149326):
a real Grothendieck Banach space whose continuous bidual is not Grothendieck.
Preprint: https://doi.org/10.5281/zenodo.25322788
-/

private lemma ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

private lemma ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := if_neg h

-- ===== Base =====



/-!
Real duals, bounded rows and their scalar limits.
The generalized limits used below are always along filters finer than atTop.
-/
noncomputable section
open Filter Topology
open scoped ENNReal

namespace Diestel

abbrev D (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def Groth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f : ℕ → D E) (g : D E),
    (∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      ∀ z : D (D E), Tendsto (fun n => z (f n)) atTop (𝓝 (z g))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma groth_of_zero (h : ∀ (f : ℕ → D E),
    (∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 0)) →
    ∀ z : D (D E), Tendsto (fun n => z (f n)) atTop (𝓝 0)) : Groth E := by
  intro f g hf z
  have ht := h (fun n => f n - g) (fun x => by
    simpa using (hf x).sub (tendsto_const_nhds (x := g x))) z
  simpa using ht.add (tendsto_const_nhds (x := z g))

lemma null_bound [CompleteSpace E] {f : ℕ → D E}
    (h : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖f n‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨r, hr⟩ := (h x).norm.bddAbove_range
    exact ⟨r,fun i => hr (Set.mem_range_self i)⟩
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun n => (hC n).trans (le_max_right ..)⟩

lemma abs_apply (f : D E) (x : E) : |f x| ≤ ‖f‖ * ‖x‖ := by
  simpa only [Real.norm_eq_abs] using f.le_opNorm x

lemma pos_test (f : D E) {r : ℝ} (h : r < ‖f‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < f x := by
  obtain ⟨x,hx,hfx⟩ := f.exists_lt_apply_of_lt_opNorm h
  rw [Real.norm_eq_abs,lt_abs] at hfx
  rcases hfx with hp | hn
  · exact ⟨x,hx.le,hp⟩
  · exact ⟨-x, by simpa using hx.le, by rw [map_neg]; linarith⟩

end

abbrev Row := lp (fun _ : ℕ => ℝ) ∞

namespace Row

lemma coord (x : Row) (i : ℕ) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i

lemma bound {x : Row} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ c :=
  lp.norm_le_of_forall_le' c fun i => by simpa only [Real.norm_eq_abs] using h i

def make (f : ℕ → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) : Row :=
  ⟨f, memℓp_infty_iff.mpr ⟨M, by
    rintro _ ⟨i,rfl⟩
    exact (Real.norm_eq_abs _).le.trans (h i)⟩⟩

@[simp] lemma make_val (f : ℕ → ℝ) (M : ℝ) (h : ∀ i, |f i| ≤ M) (i : ℕ) :
    make f M h i = f i := rfl

def ev (i : ℕ) : D Row := lp.evalCLM ℝ (fun _ : ℕ => ℝ) ∞ i

@[simp] lemma ev_val (i : ℕ) (x : Row) : ev i x = x i := rfl

lemma ev_le (i : ℕ) : ‖ev i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
  rw [Real.norm_eq_abs, ev_val]
  exact (coord x i).trans hx.le

end Row

abbrev Free := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ atTop}

namespace Free

instance : Inhabited Free := ⟨⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩⟩

abbrev filt (u : Free) := (u.1 : Filter ℕ)

lemma select {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ u : Free, ∀ᶠ n in u.filt, P n := by
  have hb := frequently_iff_neBot.mp h
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | P n} : Filter ℕ)
  exact ⟨⟨u, hu.trans inf_le_left⟩, (le_principal_iff.mp (hu.trans inf_le_right))⟩

def valLim (u : Free) (f : ℕ → ℝ) := limUnder u.filt f

lemma converge (u : Free) {f : ℕ → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) :
    Tendsto f u.filt (𝓝 (u.valLim f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨r,_,hr⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds'
    (Ultrafilter.map f u.1) (by
      rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
      exact Eventually.of_forall fun i => abs_le.mp (h i))
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r,hr⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (u : Free) (f : ℕ → D E) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C)

include h in
lemma converge_eval (x : E) :
    Tendsto (fun n => f n x) u.filt (𝓝 (u.valLim fun n => f n x)) :=
  u.converge (M := C * ‖x‖) fun n => (abs_apply _ _).trans
    (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))

def weakLim : D E :=
  LinearMap.mkContinuous
    { toFun := fun x => u.valLim (fun n => f n x)
      map_add' := fun x y => tendsto_nhds_unique (u.converge_eval f C h (x+y))
        (by simpa only [map_add] using
          (u.converge_eval f C h x).add (u.converge_eval f C h y))
      map_smul' := fun c x => tendsto_nhds_unique (u.converge_eval f C h (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using
          (u.converge_eval f C h x).const_smul c) }
    C (fun x => le_of_tendsto (u.converge_eval f C h x).norm
      (Eventually.of_forall fun n => ((f n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (h n) (norm_nonneg x))))

lemma tendsto_weakLim (x : E) :
    Tendsto (fun n => f n x) u.filt (𝓝 (u.weakLim f C h x)) :=
  u.converge_eval f C h x

lemma norm_weakLim (hC : 0 ≤ C) : ‖u.weakLim f C h‖ ≤ C := by
  refine (u.weakLim f C h).opNorm_le_bound hC ?_
  intro x
  exact le_of_tendsto (u.tendsto_weakLim f C h x).norm (Eventually.of_forall fun n =>
    ((f n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg x)))

def evalAt (x : E) : D (D E) := ContinuousLinearMap.apply ℝ ℝ x

@[simp] lemma evalAt_val (x : E) (g : D E) : evalAt x g = g x := rfl

lemma evalAt_le (x : E) : ‖evalAt x‖ ≤ ‖x‖ := by
  apply (evalAt x).opNorm_le_bound (norm_nonneg _)
  intro g
  rw [evalAt_val,mul_comm]
  exact g.le_opNorm x
end

def read (u : Free) : D Row := u.weakLim Row.ev 1 Row.ev_le

lemma norm_read (u : Free) : ‖u.read‖ ≤ 1 :=
  u.norm_weakLim Row.ev 1 Row.ev_le zero_le_one

lemma tendsto_read (u : Free) (x : Row) :
    Tendsto (fun n => x n) u.filt (𝓝 (u.read x)) :=
  u.tendsto_weakLim Row.ev 1 Row.ev_le x

lemma read_of_tendsto (u : Free) {x : Row} {r : ℝ}
    (h : Tendsto (fun n => x n) atTop (𝓝 r)) : u.read x = r :=
  tendsto_nhds_unique (u.tendsto_read x) (h.mono_left u.2)

lemma eventually_small {x : Row} {r : ℝ} (h : ∀ u : Free, |u.read x| < r) :
    ∀ᶠ n in atTop, |x n| < r := by
  by_contra ht
  obtain ⟨u,hu⟩ := select (P := fun n => r ≤ |x n|) (by
    intro hno
    exact ht (hno.mono fun _ hh => lt_of_not_ge hh))
  exact (h u).not_ge (ge_of_tendsto (u.tendsto_read x).abs hu)

end Free
end Diestel

-- ===== Variation =====



/-! Positive majorants on bounded sequences, obtained from nearly norming vectors. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

@[simp] lemma add_val (x y : Row) (i : ℕ) : (x+y) i = x i + y i := rfl
@[simp] lemma sub_val (x y : Row) (i : ℕ) : (x-y) i = x i - y i := rfl
@[simp] lemma neg_val (x : Row) (i : ℕ) : (-x) i = -x i := rfl
@[simp] lemma zero_val (i : ℕ) : (0 : Row) i = 0 := rfl
@[simp] lemma smul_val (c : ℝ) (x : Row) (i : ℕ) : (c • x) i = c * x i := rfl
@[simp] lemma one_val (i : ℕ) : (1 : Row) i = 1 := rfl
@[simp] lemma mul_val (x y : Row) (i : ℕ) : (x*y) i = x i * y i := rfl

def twist (f : D Row) (a : Row) : D Row :=
  LinearMap.mkContinuous
    { toFun := fun x => f (a*x)
      map_add' := fun x y => by simp only [mul_add,map_add]
      map_smul' := fun c x => by simp only [mul_smul_comm,map_smul,RingHom.id_apply] }
    (‖f‖ * ‖a‖) fun x => by
      change ‖f (a*x)‖ ≤ _
      rw [mul_assoc]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le a x) (norm_nonneg f))

lemma twist_le (f : D Row) {a : Row} (ha : ‖a‖ ≤ 1) : ‖twist f a‖ ≤ ‖f‖ := by
  apply (twist f a).opNorm_le_bound (norm_nonneg f)
  intro x
  exact (f.le_opNorm (a*x)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le a x).trans (mul_le_of_le_one_left (norm_nonneg x) ha)) (norm_nonneg f))

def Positive (μ : D Row) : Prop := ∀ y : Row, (∀ i, 0 ≤ y i) → 0 ≤ μ y

lemma Positive.mono {μ : D Row} (h : Positive μ) {x y : Row} (hxy : ∀ i, x i ≤ y i) :
    μ x ≤ μ y := by
  have ht := h (y-x) (fun i => sub_nonneg.mpr (hxy i))
  rwa [map_sub,sub_nonneg] at ht

lemma Positive.sq {μ : D Row} (h : Positive μ) (x : Row) : 0 ≤ μ (x*x) :=
  h _ fun i => mul_self_nonneg (x i)

def Dominates (f μ : D Row) : Prop :=
  ∀ x y : Row, (∀ i, |x i| ≤ y i) → |f x| ≤ μ y

lemma Dominates.positive {f μ : D Row} (h : Dominates f μ) : Positive μ := by
  intro y hy
  simpa using h 0 y (by simpa using hy)

lemma twist_estimate (f : D Row) {a : Row} (ha : ‖a‖ ≤ 1)
    (x y : Row) (hxy : ∀ i, |x i| ≤ y i) :
    f x ≤ twist f a y + ‖y‖ * (‖f‖ - f a) := by
  have hn : ‖x + (‖y‖ • a - a*y)‖ ≤ ‖y‖ := by
    refine bound fun i => ?_
    have hi := hxy i
    have hu := (le_abs_self (y i)).trans (coord y i)
    simp only [add_val, sub_val, smul_val, mul_val]
    refine (abs_add_le ..).trans ?_
    rw [mul_comm (a i), ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    have hb := mul_le_of_le_one_right (sub_nonneg.mpr hu) ((coord a i).trans ha)
    linarith
  have hv := (le_abs_self _).trans ((abs_apply f _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg f)))
  rw [map_add, map_sub, map_smul, smul_eq_mul] at hv
  change f x ≤ f (a*y) + ‖y‖ * (‖f‖ - f a)
  linarith

lemma majorant (f : D Row) : ∃ μ : D Row, ‖μ‖ ≤ ‖f‖ ∧ Dominates f μ := by
  choose a ha hfa using fun n : ℕ =>
    pos_test f (show ‖f‖ - 1 / ((n:ℝ) + 1) < ‖f‖ from sub_lt_self _ (by positivity))
  let u : Free := default
  have hp (n : ℕ) := twist_le f (ha n)
  let μ := u.weakLim (fun n => twist f (a n)) ‖f‖ hp
  have h (x y : Row) (hxy : ∀ i, |x i| ≤ y i) : f x ≤ μ y := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) u.filt (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u.2
    have hlim : Tendsto (fun n => twist f (a n) y + ‖y‖ * (1 / ((n:ℝ)+1)))
        u.filt (𝓝 (μ y)) := by
      simpa only [mul_zero,add_zero] using
        (u.tendsto_weakLim (fun n => twist f (a n)) ‖f‖ hp y).add (ht.const_mul ‖y‖)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact (twist_estimate f (ha n) x y hxy).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith [hfa n]) (norm_nonneg y)) _)
  refine ⟨μ,u.norm_weakLim _ _ _ (norm_nonneg f), fun x y hxy => abs_le.mpr ⟨?_,h x y hxy⟩⟩
  have hl := h (-x) y (by simpa using hxy)
  rw [map_neg] at hl
  linarith

end Row
end Diestel

-- ===== Tests =====



/-!
Each row has ordinary readings strictly to the right of its index, plus a
weighted limiting reading at its index. A test assigns any finite set of
rows to each of finitely many columns, with no row used twice. Column
loads are measured together in Euclidean norm.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


abbrev MatrixRows := ℕ → Row

def entry (i k : ℕ) (u : Free) : D Row :=
  if i < k then Row.ev (k-(i+1)) else if i = k then (2:ℝ)^i • u.read else 0

lemma entry_lt {i k : ℕ} (h : i < k) (u : Free) (x : Row) :
    entry i k u x = x (k-(i+1)) := by simp [entry,h]

lemma entry_diag (i : ℕ) (u : Free) (x : Row) :
    entry i i u x = (2:ℝ)^i * u.read x := by simp [entry]

lemma entry_gt {i k : ℕ} (h : k < i) (u : Free) (x : Row) :
    entry i k u x = 0 := by simp [entry,h.ne',h.not_gt]

lemma entry_le (i k : ℕ) (u : Free) (x : Row) :
    |entry i k u x| ≤ (2:ℝ)^i * ‖x‖ := by
  rcases lt_trichotomy i k with h | h | h
  · rw [entry_lt h]
    exact (Row.coord x _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num)))
  · subst k
    rw [entry_diag,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)]
    exact mul_le_mul_of_nonneg_left ((abs_apply _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) u.norm_read)) (by positivity)
  · rw [entry_gt h,abs_zero]
    positivity

structure Test where
  cols : Finset ℕ
  rows : ℕ → Finset ℕ
  once : ∀ {i k l : ℕ}, i ∈ rows k → i ∈ rows l → k = l
  dir : ℕ → Free

namespace Test

def atColumn (k : ℕ) (s : Finset ℕ) (u : Free) : Test where
  cols := {k}
  rows l := if l = k then s else ∅
  once := by
    intro i a b ha hb
    by_cases h : a = k
    · by_cases h' : b = k
      · exact h.trans h'.symm
      · simp [h'] at hb
    · simp [h] at ha
  dir _ := u

instance : Inhabited Test := ⟨atColumn 0 ∅ default⟩

def load (t : Test) (x : MatrixRows) (k : ℕ) : ℝ :=
  ∑ i ∈ t.rows k, |entry i k (t.dir i) (x i)|

def energy (t : Test) (x : MatrixRows) : ℝ := ∑ k ∈ t.cols, (t.load x k)^2

def size (t : Test) (x : MatrixRows) : ℝ := Real.sqrt (t.energy x)

variable (t : Test) (x y : MatrixRows) (k : ℕ)

lemma load_nonneg : 0 ≤ t.load x k := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma energy_nonneg : 0 ≤ t.energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma size_nonneg : 0 ≤ t.size x := Real.sqrt_nonneg _

lemma size_sq : (t.size x)^2 = t.energy x := Real.sq_sqrt (t.energy_nonneg x)

@[simp] lemma size_atColumn (s : Finset ℕ) (u : Free) :
    (atColumn k s u).size x = ∑ i ∈ s, |entry i k u (x i)| := by
  simp only [size,energy,atColumn,Finset.sum_singleton,load,↓reduceIte]
  exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

@[simp] lemma size_zero : t.size 0 = 0 := by simp [size,energy,load]

lemma load_le (hk : k ∈ t.cols) : t.load x k ≤ t.size x := by
  rw [size,Real.le_sqrt (t.load_nonneg ..) (t.energy_nonneg x)]
  exact Finset.single_le_sum (f := fun j => t.load x j ^ 2) (fun _ _ => sq_nonneg _) hk

lemma load_add : t.load (x+y) k ≤ t.load x k + t.load y k := by
  unfold load
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Pi.add_apply, map_add]; exact abs_add_le ..

lemma energy_add :
    t.energy (x+y) ≤ t.energy x + t.energy y +
      2 * ∑ k ∈ t.cols, t.load x k * t.load y k := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (t.load_nonneg (x+y) j) (t.load_add x y j) 2
  linarith

lemma size_add : t.size (x+y) ≤ t.size x + t.size y := by
  have hc : (∑ j ∈ t.cols, t.load x j * t.load y j) ≤ t.size x * t.size y := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ => mul_nonneg (t.load_nonneg x j)
      (t.load_nonneg y j)) (mul_nonneg (t.size_nonneg x) (t.size_nonneg y))).mp
    rw [mul_pow,size_sq,size_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply (sq_le_sq₀ (t.size_nonneg _) (add_nonneg (t.size_nonneg _) (t.size_nonneg _))).mp
  rw [size_sq,add_sq,size_sq,size_sq]
  linarith [t.energy_add x y]

lemma size_smul (c : ℝ) : t.size (c • x) = |c| * t.size x := by
  have he (j : ℕ) : t.load (c • x) j = |c| * t.load x j := by
    simp only [load, Pi.smul_apply, map_smul, smul_eq_mul, abs_mul, Finset.mul_sum]
  apply (sq_eq_sq₀ (t.size_nonneg _) (mul_nonneg (abs_nonneg _) (t.size_nonneg _))).mp
  simp only [size_sq, mul_pow, energy, he, Finset.mul_sum]

lemma size_tendsto {a : ℕ → MatrixRows} {b : MatrixRows}
    (h : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) :
    Tendsto (fun n => t.size (a n)) atTop (𝓝 (t.size b)) := by
  apply Filter.Tendsto.sqrt
  unfold energy
  refine tendsto_finsetSum _ fun j _ => Filter.Tendsto.pow ?_ 2
  unfold load
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((entry i j (t.dir i)).continuous.continuousAt.tendsto.comp (h i)).abs

end Test
end Diestel

-- ===== Space =====



/-!
The space consists of all arrays whose finite tests are uniformly bounded.
We construct its norm directly, without using a representation theorem.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

def arrays : Submodule ℝ MatrixRows where
  carrier := {x | ∃ C : ℝ, ∀ t : Test, t.size x ≤ C}
  zero_mem' := ⟨0,fun t => (t.size_zero).le⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨B,hB⟩
    exact ⟨C+B,fun t => (t.size_add x y).trans (add_le_add (hC t) (hB t))⟩
  smul_mem' := by
    rintro c x ⟨C,hC⟩
    refine ⟨|c| * C,fun t => ?_⟩
    rw [t.size_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg c)

/-- A separate type keeps the array norm independent of any product topology. -/
def Grid := ↥arrays

namespace Grid

instance instGroup : AddCommGroup Grid := inferInstanceAs (AddCommGroup ↥arrays)
instance instModule : Module ℝ Grid := inferInstanceAs (Module ℝ ↥arrays)

def make (x : MatrixRows) (C : ℝ) (h : ∀ t : Test, t.size x ≤ C) : Grid :=
  (⟨x,C,h⟩ : ↥arrays)

def data (x : Grid) : MatrixRows := (show ↥arrays from x).val

@[simp] lemma data_make (x : MatrixRows) (C : ℝ) (h : ∀ t : Test, t.size x ≤ C) :
    (make x C h).data = x := rfl
@[simp] lemma data_zero : data 0 = 0 := rfl
@[simp] lemma data_add (x y : Grid) : data (x+y) = data x + data y := rfl
@[simp] lemma data_sub (x y : Grid) : data (x-y) = data x - data y := rfl
@[simp] lemma data_neg (x : Grid) : data (-x) = -data x := rfl
@[simp] lemma data_smul (c : ℝ) (x : Grid) : data (c • x) = c • data x := rfl

lemma ext {x y : Grid} (h : ∀ i, data x i = data y i) : x = y :=
  Subtype.ext (funext h)

def width (x : Grid) := sSup (Set.range fun t : Test => t.size x.data)

lemma size_bound (x : Grid) (t : Test) : t.size x.data ≤ width x := by
  obtain ⟨C,hC⟩ : ∃ C, ∀ t : Test, t.size x.data ≤ C := (show ↥arrays from x).property
  refine le_csSup ⟨C,?_⟩ (Set.mem_range_self t)
  rintro _ ⟨a,rfl⟩
  exact hC a

lemma width_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.size x.data ≤ C) : width x ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact h t

lemma width_smul (x : Grid) (c : ℝ) : width (c • x) ≤ |c| * width x := by
  apply width_le
  intro t
  rw [data_smul,t.size_smul]
  exact mul_le_mul_of_nonneg_left (x.size_bound t) (abs_nonneg c)

lemma slot (x : Grid) (i k : ℕ) (u : Free) :
    |entry i k u (x.data i)| ≤ width x := by
  have h := size_bound x (Test.atColumn k {i} u)
  rwa [Test.size_atColumn, Finset.sum_singleton] at h

lemma norm_row_le_width (x : Grid) (i : ℕ) : ‖x.data i‖ ≤ width x := by
  apply Row.bound
  intro j
  have h := slot x i (j+(i+1)) default
  rwa [entry_lt (by omega : i < j+(i+1)),Nat.add_sub_cancel] at h

def realNorm : AddGroupNorm Grid where
  toFun := width
  map_zero' := by
    refine le_antisymm (width_le 0 (C := 0) fun t => by rw [data_zero, t.size_zero]) ?_
    exact (Test.size_nonneg default (data 0)).trans (size_bound 0 default)
  add_le' := fun x y => width_le (x+y) fun t => by
    rw [data_add]
    exact (t.size_add x.data y.data).trans (add_le_add (x.size_bound t) (y.size_bound t))
  neg' := by
    intro x
    have h (y : Grid) : width (-y) ≤ width y := by simpa using width_smul y (-1)
    exact le_antisymm (h x) (by simpa using h (-x))
  eq_zero_of_map_eq_zero' := by
    intro x hx
    apply ext
    intro i
    change width x = 0 at hx
    rw [data_zero,Pi.zero_apply]
    exact norm_le_zero_iff.mp ((x.norm_row_le_width i).trans hx.le)

instance instNormed : NormedAddCommGroup Grid := realNorm.toNormedAddCommGroup

instance instSpace : NormedSpace ℝ Grid where
  norm_smul_le c x := by rw [Real.norm_eq_abs]; exact width_smul x c

lemma test_le (x : Grid) (t : Test) : t.size x.data ≤ ‖x‖ := x.size_bound t

lemma norm_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.size x.data ≤ C) : ‖x‖ ≤ C :=
  x.width_le h

lemma energy_le (x : Grid) (t : Test) : t.energy x.data ≤ ‖x‖^2 := by
  rw [← Test.size_sq]
  exact pow_le_pow_left₀ (t.size_nonneg _) (x.test_le t) _

lemma norm_sq_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.energy x.data ≤ C) : ‖x‖^2 ≤ C := by
  have hC := (Test.energy_nonneg default _).trans (h default)
  apply (Real.le_sqrt (norm_nonneg x) hC).mp
  exact x.norm_le fun t => Real.sqrt_le_sqrt (h t)

lemma row_le (x : Grid) (i : ℕ) : ‖x.data i‖ ≤ ‖x‖ := x.norm_row_le_width i

def row (i : ℕ) : Grid →L[ℝ] Row :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Grid => x.data i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Grid →ₗ[ℝ] Row) 1 fun x => by
        rw [one_mul]
        exact x.row_le i

@[simp] lemma row_val (i : ℕ) (x : Grid) : row i x = x.data i := rfl

lemma col_bound (x : Grid) (s : Finset ℕ) (k : ℕ) (u : Free) :
    (∑ i ∈ s, |entry i k u (x.data i)|) ≤ ‖x‖ := by
  simpa only [Test.size_atColumn] using x.test_le (Test.atColumn k s u)

end Grid
end Diestel

-- ===== Complete =====



/-! Completeness follows by taking a norm limit separately in each row,
then passing the Cauchy estimates through each finite test. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

lemma rows_cauchy {a : ℕ → Grid} (h : CauchySeq a) (i : ℕ) :
    CauchySeq (fun n => (a n).data i) := by
  rw [Metric.cauchySeq_iff] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have hh := hN m hm n hn
  rw [dist_eq_norm] at hh ⊢
  exact ((a m - a n).row_le i).trans_lt hh

lemma limit_tests {a : ℕ → Grid} {v : MatrixRows}
    (h : CauchySeq a) (hv : ∀ i, Tendsto (fun n => (a n).data i) atTop (𝓝 (v i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ t : Test, t.size ((a m).data - v) ≤ ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h ε hε
  refine ⟨N,fun m hm t => ?_⟩
  have ht := t.size_tendsto (a := fun n => (a m).data - (a n).data)
    (b := (a m).data - v) (fun i => (tendsto_const_nhds (x := (a m).data i)).sub (hv i))
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := hN m hm n hn
  rw [dist_eq_norm] at hh
  exact ((a m - a n).test_le t).trans hh.le

instance instComplete : CompleteSpace Grid := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  choose v hv using fun i => cauchySeq_tendsto_of_complete (rows_cauchy ha i)
  obtain ⟨N,hN⟩ := limit_tests ha hv zero_lt_one
  have hb (t : Test) : t.size v ≤ ‖a N‖ + 1 := by
    have h := hN N le_rfl t
    have hn : t.size (-((a N).data - v)) = t.size ((a N).data - v) := by
      simpa using t.size_smul ((a N).data - v) (-1)
    have h' := (t.size_add (a N).data (-((a N).data - v))).trans
      (add_le_add ((a N).test_le t) (hn.le.trans h))
    simpa using h'
  let x := make v (‖a N‖ + 1) hb
  refine ⟨x,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := limit_tests ha hv (half_pos hε)
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [dist_eq_norm]
  exact ((a j - x).norm_le (hm j hj)).trans_lt (half_lt_self hε)

end Grid
end Diestel

-- ===== Projection =====



/-! Row insertions and coordinate projections. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Test

def oneRow (i : ℕ) (v : Row) : MatrixRows := fun j => if j = i then v else 0

lemma load_one (t : Test) (i k : ℕ) (v : Row) : t.load (oneRow i v) k =
    if i ∈ t.rows k then |entry i k (t.dir i) v| else 0 := by
  unfold load
  by_cases hi : i ∈ t.rows k
  · rw [ite_eq_left hi,Finset.sum_eq_single_of_mem i hi]
    · simp [oneRow]
    · intro j _ hj
      simp [oneRow,hj]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [oneRow,hji]

lemma size_one_le (t : Test) {i : ℕ} {v : Row} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k u, |entry i k u v| ≤ B) : t.size (oneRow i v) ≤ B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hB,?_⟩
  unfold energy
  by_cases hmem : ∃ k ∈ t.cols, i ∈ t.rows k
  · obtain ⟨k,hk,hik⟩ := hmem
    rw [Finset.sum_eq_single_of_mem k hk,load_one,ite_eq_left hik]
    · exact pow_le_pow_left₀ (abs_nonneg _) (h k _) 2
    · intro l _ hl
      have hli : i ∉ t.rows l := fun h' => hl (t.once h' hik)
      rw [load_one,ite_eq_right hli]
      norm_num
  · rw [Finset.sum_eq_zero (fun k hk => by
      rw [load_one,ite_eq_right (show i ∉ t.rows k from fun hi => hmem ⟨k,hk,hi⟩)]
      norm_num)]
    exact sq_nonneg _

end Test

namespace Grid

def putAt (i : ℕ) (v : Row) : Grid :=
  make (Test.oneRow i v) ((2:ℝ)^i * ‖v‖) fun t =>
    t.size_one_le (by positivity) fun k u => entry_le i k u v

lemma putAt_le (i : ℕ) (v : Row) : ‖putAt i v‖ ≤ (2:ℝ)^i * ‖v‖ :=
  (putAt i v).norm_le fun t => t.size_one_le (by positivity) fun k u => entry_le i k u v

@[simp] lemma putAt_data (i : ℕ) (v : Row) (j : ℕ) :
    (putAt i v).data j = if j = i then v else 0 := rfl

def put (i : ℕ) : Row →L[ℝ] Grid :=
  LinearMap.mkContinuous
    ({ toFun := putAt i
       map_add' := fun x y => by
         apply ext
         intro j
         by_cases h : j = i <;> simp [h]
       map_smul' := fun c x => by
         apply ext
         intro j
         by_cases h : j = i <;> simp [h] } : Row →ₗ[ℝ] Grid)
    ((2:ℝ)^i) (putAt_le i)

@[simp] lemma put_data (i : ℕ) (v : Row) (j : ℕ) :
    (put i v).data j = if j = i then v else 0 := rfl

lemma put_bound {v : Row} (i : ℕ) (hv : ‖v‖ ≤ 1) (hz : ∀ u : Free, u.read v = 0) :
    ‖put i v‖ ≤ 1 := by
  apply norm_le
  intro t
  refine t.size_one_le (i := i) (v := v) zero_le_one fun k u => ?_
  rcases lt_trichotomy i k with h | h | h
  · rw [entry_lt h]
    exact (Row.coord v _).trans hv
  · subst k
    simp [entry_diag,hz]
  · simp [entry_gt h]

open scoped Classical

def piece (s : Set ℕ) (x : Grid) : MatrixRows := fun i => if i ∈ s then x.data i else 0

lemma piece_bound (s : Set ℕ) (x : Grid) (t : Test) : t.size (piece s x) ≤ ‖x‖ := by
  refine le_trans (Real.sqrt_le_sqrt (show t.energy (piece s x) ≤ t.energy x.data from ?_))
    (x.test_le t)
  unfold Test.energy
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (t.load_nonneg _ _) ?_ 2
  unfold Test.load
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i ∈ s
  · simp [piece,h]
  · simp [piece,h,abs_nonneg]

def keepAt (s : Set ℕ) (x : Grid) : Grid := make (piece s x) ‖x‖ (piece_bound s x)

@[simp] lemma keepAt_data (s : Set ℕ) (x : Grid) (i : ℕ) :
    (keepAt s x).data i = if i ∈ s then x.data i else 0 := rfl

def keep (s : Set ℕ) : Grid →L[ℝ] Grid :=
  LinearMap.mkContinuous
    ({ toFun := keepAt s
       map_add' := fun x y => by
         apply ext
         intro i
         by_cases h : i ∈ s <;> simp [h]
       map_smul' := fun c x => by
         apply ext
         intro i
         by_cases h : i ∈ s <;> simp [h] } : Grid →ₗ[ℝ] Grid)
    1 fun x => by
      rw [one_mul]
      exact (keepAt s x).norm_le (piece_bound s x)

@[simp] lemma keep_data (s : Set ℕ) (x : Grid) (i : ℕ) :
    (keep s x).data i = if i ∈ s then x.data i else 0 := rfl

lemma keep_le (s : Set ℕ) (x : Grid) : ‖keep s x‖ ≤ ‖x‖ :=
  (keep s x).norm_le (piece_bound s x)

abbrev front (m : ℕ) := keep {i | i < m}
abbrev back (m : ℕ) := keep {i | m ≤ i}

lemma front_val (m : ℕ) (x : Grid) (i : ℕ) :
    (front m x).data i = if i < m then x.data i else 0 := by simp [front]

lemma back_val (m : ℕ) (x : Grid) (i : ℕ) :
    (back m x).data i = if m ≤ i then x.data i else 0 := by simp [back]

lemma split (m : ℕ) (x : Grid) : front m x + back m x = x := by
  apply ext
  intro i
  rw [data_add,Pi.add_apply,front_val,back_val]
  rcases lt_or_ge i m with h | h
  · rw [ite_eq_left h,ite_eq_right h.not_ge,add_zero]
  · rw [ite_eq_left h,ite_eq_right h.not_gt,zero_add]

lemma front_succ (m : ℕ) (x : Grid) :
    front (m+1) x = front m x + put m (row m x) := by
  apply ext
  intro i
  rw [data_add, Pi.add_apply, front_val,front_val,put_data,row_val]
  rcases lt_trichotomy i m with h | h | h
  · rw [ite_eq_left (by omega : i < m+1),ite_eq_left h,ite_eq_right h.ne,add_zero]
  · subst i
    simp
  · rw [ite_eq_right (by omega : ¬ i < m+1),ite_eq_right h.not_gt,ite_eq_right h.ne',zero_add]

lemma back_back {m l : ℕ} (h : m ≤ l) (x : Grid) : back m (back l x) = back l x := by
  apply ext
  intro i
  rw [back_val,back_val]
  by_cases hi : l ≤ i
  · rw [ite_eq_left (h.trans hi)]
  · rw [ite_eq_right hi,ite_self]

end Grid
end Diestel

-- ===== Lower =====



/-! Gluing tests at a row cut yields a lower square-sum estimate.
In particular finite row truncations converge in the array norm. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Test

open Grid

def merge (a b : Test) (m : ℕ) : Test where
  cols := a.cols ∪ b.cols
  rows k := ((a.rows k).filter (· < m)) ∪ ((b.rows k).filter (m ≤ ·))
  once := by
    intro i k l hk hl
    simp only [Finset.mem_union,Finset.mem_filter] at hk hl
    rcases hk with ⟨hk,hi⟩ | ⟨hk,hi⟩ <;> rcases hl with ⟨hl,hj⟩ | ⟨hl,hj⟩
    · exact a.once hk hl
    · omega
    · omega
    · exact b.once hk hl
  dir i := if i < m then a.dir i else b.dir i

lemma load_merge (a b : Test) (m k : ℕ) (x : Grid) :
    (merge a b m).load x.data k =
    a.load (front m x).data k + b.load (back m x).data k := by
  have hd : Disjoint ((a.rows k).filter (· < m)) ((b.rows k).filter (m ≤ ·)) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (Finset.mem_filter.mp ha).2.not_ge (Finset.mem_filter.mp hb).2
  simp only [load,merge,Finset.sum_union hd,Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [front_val]
    by_cases h : i < m <;> simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [back_val]
    rcases lt_or_ge i m with h | h
    · simp [h.not_ge]
    · rw [ite_eq_right h.not_gt,ite_eq_left h,ite_eq_left h]

lemma merge_lower (a b : Test) (m : ℕ) (x : Grid) :
    a.energy (front m x).data + b.energy (back m x).data ≤ (merge a b m).energy x.data := by
  let f := a.load (front m x).data
  let g := b.load (back m x).data
  have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => f k ^ 2)
    (Finset.subset_union_left (s₂ := b.cols) (s₁ := a.cols)) (fun k _ _ => sq_nonneg _)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => g k ^ 2)
    (Finset.subset_union_right (s₂ := b.cols) (s₁ := a.cols)) (fun k _ _ => sq_nonneg _)
  refine (add_le_add ha hb).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [load_merge]
  dsimp only [f,g]
  nlinarith [mul_nonneg (a.load_nonneg (front m x).data k) (b.load_nonneg (back m x).data k)]

end Test

namespace Grid

lemma lower (x : Grid) (m : ℕ) :
    ‖front m x‖^2 + ‖back m x‖^2 ≤ ‖x‖^2 := by
  apply le_sub_iff_add_le.mp
  apply norm_sq_le
  intro a
  rw [le_sub_iff_add_le,add_comm]
  apply le_sub_iff_add_le.mp
  apply norm_sq_le
  intro b
  rw [le_sub_iff_add_le,add_comm]
  exact (a.merge_lower b m x).trans (x.energy_le _)

lemma front_converges (x : Grid) : Tendsto (fun m => front m x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have near : ∃ t : Test, ‖x‖^2 - ε^2 < t.energy x.data := by
    by_contra! h
    have := norm_sq_le x h
    nlinarith
  obtain ⟨t,ht⟩ := near
  have hpt (i : ℕ) : Tendsto (fun m => (front m x).data i) atTop (𝓝 (x.data i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with m hm
    rw [front_val,ite_eq_left hm]
  have hlim := (t.size_tendsto (a := fun m => (front m x).data) hpt).pow 2
  simp only [Test.size_sq] at hlim
  filter_upwards [hlim.eventually_const_lt ht] with m hm
  rw [dist_comm,dist_eq_norm,show x - front m x = back m x by
    exact sub_eq_of_eq_add' (split m x).symm]
  nlinarith [lower x m,energy_le (front m x) t]

end Grid
end Diestel

-- ===== Upper =====



/-!
A finite initial group of rows has a small total contribution in far columns
if each weighted diagonal reading is bounded by one. This controls the
interaction term when a new block is added far enough out.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def Before (x : Grid) (m : ℕ) : Prop := ∀ i ≥ m, x.data i = 0

def After (x : Grid) (m : ℕ) : Prop := ∀ i < m, x.data i = 0

def Capped (x : Grid) : Prop := ∀ i u, |entry i i u (x.data i)| ≤ 1

lemma front_before (x : Grid) (m : ℕ) : Before (front m x) m := by
  intro i hi
  rw [front_val,ite_eq_right hi.not_gt]

lemma back_after (x : Grid) (m : ℕ) : After (back m x) m := by
  intro i hi
  rw [back_val,ite_eq_right hi.not_ge]

lemma unit_capped {x : Grid} (hx : ‖x‖ ≤ 1) : Capped x :=
  fun i u => (x.slot i i u).trans hx

lemma cap_add {x y : Grid} {m : ℕ} (hx : Capped x) (hy : Capped y)
    (hxm : Before x m) (hym : After y m) : Capped (x+y) := by
  intro i u
  rw [data_add,Pi.add_apply]
  rcases lt_or_ge i m with h | h
  · rw [hym i h,add_zero]
    exact hx i u
  · rw [hxm i h,zero_add]
    exact hy i u

lemma eventual_reading {x : Grid} (hc : Capped x) (i : ℕ) :
    ∀ᶠ k in atTop, ∀ u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i := by
  have hh (u : Free) : |u.read (x.data i)| < 2*(1/2:ℝ)^i := by
    have hu := hc i u
    rw [entry_diag,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)] at hu
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact lt_of_le_of_lt hu (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Free.eventually_small hh)
  filter_upwards [eventually_ge_atTop (N+i+1)] with k hk
  intro u
  rw [entry_lt (by omega : i < k)]
  exact (hN _ (by omega)).le

lemma late_bound {x : Grid} {m : ℕ} (hx : Before x m) (hc : Capped x) :
    ∃ N ≥ m, ∀ k ≥ N, ∀ i u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i := by
  have h : ∀ᶠ k in atTop, ∀ i ∈ Finset.range m,
      ∀ u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i :=
    (Finset.eventually_all _).mpr fun i _ => eventual_reading hc i
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max m N,le_max_left ..,fun k hk i u => ?_⟩
  rcases lt_or_ge i m with hi | hi
  · exact hN k ((le_max_right ..).trans hk) i (Finset.mem_range.mpr hi) u
  · rw [hx i hi,map_zero,abs_zero]
    positivity

lemma load_early {y : Grid} {m k : ℕ} (hy : After y m) (hk : k < m) (t : Test) :
    t.load y.data k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i m with hi | hi
  · rw [hy i hi,map_zero,abs_zero]
  · rw [entry_gt (hk.trans_le hi),abs_zero]

lemma weight_sum (s : Finset ℕ) : (∑ i ∈ s, 2*(1/2:ℝ)^i) ≤ 4 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := h.summable.sum_le_tsum s (fun i _ => by positivity)
  rw [h.tsum_eq] at ht
  rw [← Finset.mul_sum]
  linarith

lemma interaction {x y : Grid} {m : ℕ}
    (hx : ∀ k ≥ m, ∀ i u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i)
    (hy : After y m) (hn : ‖y‖ ≤ 1) (t : Test) :
    ∑ k ∈ t.cols, t.load x.data k * t.load y.data k ≤ 4 := by
  have hd : Set.PairwiseDisjoint (↑t.cols) t.rows := by
    intro k _ l _ hk
    exact Finset.disjoint_left.mpr fun _ h h' => hk (t.once h h')
  have hs := weight_sum (t.cols.biUnion t.rows)
  rw [Finset.sum_biUnion hd] at hs
  refine le_trans (Finset.sum_le_sum ?_) hs
  intro k hk
  rcases lt_or_ge k m with h | h
  · rw [load_early hy h,mul_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · have hb := (t.load_le y.data k hk).trans ((y.test_le t).trans hn)
    exact (mul_le_of_le_one_right (t.load_nonneg _ _) hb).trans
      (Finset.sum_le_sum fun i _ => hx k h i _)

lemma upper {x : Grid} {m : ℕ} (hx : Before x m) (hc : Capped x) :
    ∃ N ≥ m, ∀ y : Grid, After y N → ‖y‖ ≤ 1 → ‖x+y‖^2 ≤ ‖x‖^2 + 9 := by
  obtain ⟨N,hN,he⟩ := late_bound hx hc
  refine ⟨N,hN,fun y hy hn => ?_⟩
  apply norm_sq_le
  intro t
  rw [data_add]
  have hb : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith [t.energy_add x.data y.data, interaction he hy hn t, x.energy_le t, y.energy_le t]

end Grid
end Diestel

-- ===== Shrinking =====



/-!
A functional cannot detect arbitrarily late unit blocks with fixed strength:
a sum of many such blocks would have squared norm growing at most linearly.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def pull (T : E →L[ℝ] F) : D F →L[ℝ] D E :=
  LinearMap.mkContinuous
    ({ toFun := fun f : D F => f.comp T
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : D F →ₗ[ℝ] D E)
    ‖T‖ fun f => by rw [mul_comm]; exact f.opNorm_comp_le T

@[simp] lemma pull_val (T : E →L[ℝ] F) (f : D F) (x : E) : pull T f x = f (T x) := rfl

lemma no_growth (f : D E) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ n : ℕ, ∃ x : E, ‖x‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ f x) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (9*‖f‖^2 / δ^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨x,hx,hfx⟩ := h n
  have hh := hfx.trans ((le_abs_self _).trans (abs_apply _ _))
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*δ) hh 2
  rw [mul_pow,mul_pow] at hs
  have hp := hs.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg ‖f‖))
  have hq := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hn
  nlinarith only [hp,mul_lt_mul_of_pos_left hq hn']
end

namespace Grid

lemma pull_keep_le (s : Set ℕ) (f : D Grid) : ‖pull (keep s) f‖ ≤ ‖f‖ := by
  refine (pull (keep s) f).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [pull_val]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (keep_le s x) (norm_nonneg f))

lemma back_antitone (f : D Grid) :
    Antitone (fun m => ‖pull (back m) f‖) := by
  intro m l h
  have he : pull (back l) (pull (back m) f) = pull (back l) f := by
    ext x
    simp only [pull_val, back_back h]
  change ‖pull (back l) f‖ ≤ ‖pull (back m) f‖
  rw [← he]
  exact pull_keep_le ..

lemma late_vector (f : D Grid) {δ : ℝ} {m : ℕ} (h : δ < ‖pull (back m) f‖) :
    ∃ (y : Grid) (k : ℕ), m ≤ k ∧ Before y k ∧ After y m ∧ ‖y‖ ≤ 1 ∧ δ < f y := by
  obtain ⟨v,hv,hfv⟩ := pos_test _ h
  let w := back m v
  have ht := f.continuous.continuousAt.tendsto.comp (front_converges w)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop m).and (ht.eventually_const_lt hfv)).exists
  refine ⟨front k w,k,hk,front_before w k,?_,
    (keep_le _ _).trans ((keep_le _ _).trans hv),hk'⟩
  intro i hi
  rw [front_val,ite_eq_left (hi.trans_le hk)]
  exact back_after v m i hi

lemma small_back (f : D Grid) {δ : ℝ} (hd : 0 < δ) :
    ∃ m, ‖pull (back m) f‖ ≤ δ := by
  by_contra! h
  have build (n : ℕ) : ∃ (x : Grid) (m : ℕ), Before x m ∧ Capped x ∧
      ‖x‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ f x := by
    induction n with
    | zero =>
      refine ⟨0,0,fun _ _ => rfl,unit_capped (by simp),?_⟩
      simp
    | succ n ih =>
      obtain ⟨x,m,hx,hc,hn,hf⟩ := ih
      obtain ⟨j,hj,hup⟩ := upper hx hc
      obtain ⟨y,k,hk,hy,ha,hyn,hfy⟩ := late_vector f (h j)
      have hxj : Before x j := fun i hi => hx i (hj.trans hi)
      refine ⟨x+y,k,?_,cap_add hc (unit_capped hyn) hxj ha,?_,?_⟩
      · intro i hi
        rw [data_add,Pi.add_apply,hxj i (hk.trans hi),hy i hi,zero_add]
      · rw [Nat.cast_succ]; linarith [hup y ha hyn]
      · rw [Nat.cast_succ,map_add]; linarith
  apply no_growth f hd
  intro n
  obtain ⟨x,_,_,_,hn,hf⟩ := build n
  exact ⟨x,hn,hf⟩

lemma pull_split (m : ℕ) (f : D Grid) : pull (front m) f + pull (back m) f = f := by
  ext x
  rw [add_apply,pull_val,pull_val,← map_add,split]

lemma dual_front_converges (f : D Grid) : Tendsto (fun m => pull (front m) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := small_back f (half_pos hε)
  filter_upwards [eventually_ge_atTop m] with l hl
  rw [dist_comm,dist_eq_norm,sub_eq_of_eq_add' (pull_split l f).symm]
  exact ((back_antitone f hl).trans hm).trans_lt (half_lt_self hε)

end Grid
end Diestel

-- ===== DualBlocks =====



/-! Applying the lower estimate to a cut bounds the norm of the sum
of two functionals on opposite sides of the cut. This gives approximation
in the bidual as well. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


namespace Grid

lemma front_front {m k : ℕ} (hm : m ≤ k) (x : Grid) :
    front m (front k x) = front m x := by
  apply ext
  intro i
  rw [front_val,front_val,front_val]
  rcases lt_or_ge i m with h | h
  · rw [ite_eq_left (h.trans_le hm)]
  · rw [ite_eq_right h.not_gt,ite_eq_right h.not_gt]

lemma back_front (m k : ℕ) (x : Grid) :
    front k (back m x) = back m (front k x) := by
  apply ext
  intro i
  rw [front_val,back_val,back_val,front_val]
  by_cases h : i < k <;> by_cases h' : m ≤ i <;> simp only [h,h',↓reduceIte]

def Early (f : D Grid) (m : ℕ) : Prop := ∀ x, f (front m x) = f x
def Late (f : D Grid) (m : ℕ) : Prop := ∀ x, f (back m x) = f x

lemma dual_upper {f g : D Grid} {m : ℕ} (he : Early f m) (hl : Late g m) :
    ‖f+g‖^2 ≤ ‖f‖^2 + ‖g‖^2 := by
  have hn := add_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖g‖)
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro x hx
  rw [Real.norm_eq_abs,add_apply,← he x,← hl x]
  refine (abs_add_le ..).trans ((add_le_add (abs_apply _ _) (abs_apply _ _)).trans ?_)
  apply (Real.le_sqrt (by positivity) hn).mpr
  have h := lower x m
  rw [hx,one_pow] at h
  have hh := mul_le_of_le_one_right hn h
  nlinarith only [hh,sq_nonneg (‖f‖ * ‖back m x‖ - ‖g‖ * ‖front m x‖)]

lemma late_form (z : D (D Grid)) {δ : ℝ} {m : ℕ}
    (h : δ < ‖pull (pull (back m)) z‖) :
    ∃ (g : D Grid) (k : ℕ), m ≤ k ∧ Early g k ∧ Late g m ∧ ‖g‖ ≤ 1 ∧ δ < z g := by
  obtain ⟨f,hf,hzf⟩ := pos_test _ h
  let w := pull (back m) f
  have ht := z.continuous.continuousAt.tendsto.comp (dual_front_converges w)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop m).and (ht.eventually_const_lt hzf)).exists
  refine ⟨pull (front k) w,k,hk,?_,?_,
    (pull_keep_le _ _).trans ((pull_keep_le _ _).trans hf),hk'⟩
  · intro x
    change w (front k (front k x)) = w (front k x)
    rw [front_front le_rfl]
  · intro x
    dsimp only [w]
    simp only [pull_val,back_front,back_back le_rfl]

lemma small_dual_back (z : D (D Grid)) {δ : ℝ} (hd : 0 < δ) :
    ∃ m, ‖pull (pull (back m)) z‖ ≤ δ := by
  by_contra! h
  have build (n : ℕ) : ∃ (f : D Grid) (m : ℕ), Early f m ∧
      ‖f‖^2 ≤ 9 * (n:ℝ) ∧ (n:ℝ)*δ ≤ z f := by
    induction n with
    | zero =>
      refine ⟨0,0,fun _ => rfl,?_⟩
      simp
    | succ n ih =>
      obtain ⟨f,m,he,hn,hf⟩ := ih
      obtain ⟨g,k,hk,hg,hl,hgn,hzg⟩ := late_form z (h m)
      refine ⟨f+g,k,?_,?_,?_⟩
      · intro x
        rw [add_apply, add_apply, hg x, ← he (front k x), front_front hk, he x]
      · rw [Nat.cast_succ]; nlinarith [dual_upper he hl,norm_nonneg g]
      · rw [Nat.cast_succ,map_add]; linarith
  apply no_growth z hd
  intro n
  obtain ⟨f,_,_,hn,hf⟩ := build n
  exact ⟨f,hn,hf⟩

end Grid
end Diestel

-- ===== Masks =====



/-! Localizing a bounded scalar sequence on subsets of its coordinate set. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

def mask (s : Set ℕ) : Row :=
  make (fun k => if k ∈ s then 1 else 0) 1 fun k => by split <;> norm_num

@[simp] lemma mask_val (s : Set ℕ) (k : ℕ) :
    mask s k = if k ∈ s then 1 else 0 := rfl

lemma mask_pos (s : Set ℕ) (k : ℕ) : 0 ≤ mask s k := by
  rw [mask_val]
  split <;> norm_num

@[simp] lemma mask_empty : mask ∅ = 0 := by
  apply lp.ext
  funext k
  simp

lemma mass_pos {μ : D Row} (h : Positive μ) (s : Set ℕ) : 0 ≤ μ (mask s) :=
  h _ (mask_pos s)

lemma mass_union {μ : D Row} (h : Positive μ) (s t : Set ℕ) :
    μ (mask (s ∪ t)) ≤ μ (mask s) + μ (mask t) := by
  rw [← map_add]
  apply h.mono
  intro k
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs,ht]

lemma mass_mono {μ : D Row} (h : Positive μ) {s t : Set ℕ} (hst : s ⊆ t) :
    μ (mask s) ≤ μ (mask t) := by
  apply h.mono
  intro k
  by_cases hk : k ∈ s
  · simp [hk,hst hk]
  · simpa [hk] using mask_pos t k

def cut (s : Set ℕ) (x : Row) : Row := mask s * x

lemma cut_in {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (x : Row) : cut s x k = x k := by
  simp [cut,hk]

lemma cut_out {s : Set ℕ} {k : ℕ} (hk : k ∉ s) (x : Row) : cut s x k = 0 := by
  simp [cut,hk]

lemma norm_cut (s : Set ℕ) (x : Row) : ‖cut s x‖ ≤ ‖x‖ := by
  refine bound fun k => ?_
  by_cases hk : k ∈ s
  · rw [cut_in hk]
    exact coord x k
  · rw [cut_out hk,abs_zero]
    exact norm_nonneg _

lemma limited {f μ : D Row} (h : Dominates f μ) (s : Set ℕ) (x : Row) {M : ℝ}
    (hx : ‖x‖ ≤ M) (ho : ∀ k ∉ s, x k = 0) :
    |f x| ≤ M * μ (mask s) := by
  rw [← smul_eq_mul, ← map_smul]
  apply h
  intro k
  by_cases hk : k ∈ s
  · simpa [hk] using (coord x k).trans hx
  · simp [hk,ho k hk]

lemma cut_estimate {f μ : D Row} (h : Dominates f μ) (s : Set ℕ) (x : Row)
    {M : ℝ} (hx : ‖x‖ ≤ M) :
    |f (cut s x)| ≤ M * μ (mask s) :=
  limited h s _ ((norm_cut _ _).trans hx) fun _ hk => cut_out hk x

lemma split_infinite {s : Set ℕ} (hs : s.Infinite) :
    ∃ a b : Set ℕ, a ⊆ s ∧ b ⊆ s ∧ a.Infinite ∧ b.Infinite ∧ Disjoint a b := by
  let e := hs.natEmbedding s
  let g : ℕ → ℕ := fun i => (e i).val
  have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨range (fun i => g (2*i)), range (fun i => g (2*i+1)), ?_, ?_,
    infinite_range_of_injective ?_, infinite_range_of_injective ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (e _).property
  · rintro _ ⟨i,rfl⟩
    exact (e _).property
  · intro i j h
    have := inj h
    omega
  · intro i j h
    have := inj h
    omega
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have := inj h
    omega

end Row
end Diestel

-- ===== Fusion =====



/-! A nested choice argument for constructing a single set of coordinates. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

open Set

lemma iterate_steps {α : Type} {p : ℕ → α → Prop} {r : ℕ → α → α → Prop}
    (init : ∃ x, p 0 x) (step : ∀ n x, p n x → ∃ y, p (n+1) y ∧ r n x y) :
    ∃ a : ℕ → α, (∀ n, p n (a n)) ∧ ∀ n, r n (a n) (a (n+1)) := by
  obtain ⟨x,hx⟩ := init
  have aux (n : ℕ) (u : {x // p n x}) : ∃ v : {x // p (n+1) x}, r n u v := by
    obtain ⟨y,hy,hr⟩ := step n _ u.property
    exact ⟨⟨y,hy⟩,hr⟩
  choose nextStep ht using aux
  let a := fun n => Nat.rec (motive := fun m => {x // p m x}) ⟨x,hx⟩ nextStep n
  exact ⟨fun n => (a n).1,fun n => (a n).2,fun n => ht n (a n)⟩

lemma fuse_sets (P : ℕ → Set ℕ → Prop)
    (step : ∀ (n : ℕ) (s t : Set ℕ), t.Infinite → Disjoint s t →
      ∃ s' t' : Set ℕ, t'.Infinite ∧ Disjoint s' t' ∧ s ⊆ s' ∧ s' ∪ t' ⊆ s ∪ t ∧
        ∀ b : Set ℕ, s' ⊆ b → b ⊆ s' ∪ t' → P n b) :
    ∃ b : Set ℕ, ∀ n, P n b := by
  let p (_ : ℕ) (x : Set ℕ × Set ℕ) := x.2.Infinite ∧ Disjoint x.1 x.2
  let r (n : ℕ) (x y : Set ℕ × Set ℕ) := x.1 ⊆ y.1 ∧ y.1 ∪ y.2 ⊆ x.1 ∪ x.2 ∧
    ∀ b : Set ℕ, y.1 ⊆ b → b ⊆ y.1 ∪ y.2 → P n b
  obtain ⟨a,_,ha⟩ := iterate_steps (p := p) (r := r)
    ⟨(∅,univ),Set.infinite_univ,by simp⟩ (by
      intro n x hx
      obtain ⟨s,t,hi,hd,hs,ht,hb⟩ := step n x.1 x.2 hx.1 hx.2
      exact ⟨(s,t),⟨hi,hd⟩,hs,ht,hb⟩)
  have hlo : Monotone (fun n => (a n).1) := monotone_nat_of_le_succ (fun n => (ha n).1)
  have hhi : Antitone (fun n => (a n).1 ∪ (a n).2) :=
    antitone_nat_of_succ_le (fun n => (ha n).2.1)
  refine ⟨⋃ n, (a n).1, fun n => (ha n).2.2 _ (subset_iUnion (fun m => (a m).1) (n+1)) ?_⟩
  refine iUnion_subset fun m => ?_
  rcases le_total m (n+1) with hm | hm
  · exact (hlo hm).trans subset_union_left
  · exact subset_union_left.trans (hhi hm)

namespace Row

def sites (E : ℕ → Set ℕ) (s : Set ℕ) := {k | ∃ i ∈ s, k ∈ E i}

lemma sites_mono {E : ℕ → Set ℕ} {a b : Set ℕ} (h : a ⊆ b) :
    sites E a ⊆ sites E b := by
  rintro k ⟨i,hi,hk⟩
  exact ⟨i,h hi,hk⟩

lemma sites_disjoint {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {s t : Set ℕ} (h : Disjoint s t) : Disjoint (sites E s) (sites E t) := by
  rw [Set.disjoint_left]
  rintro k ⟨i,hi,hki⟩ ⟨j,hj,hkj⟩
  by_cases hij : i = j
  · exact Set.disjoint_left.mp h hi (hij.symm ▸ hj)
  · exact Set.disjoint_left.mp (hd hij) hki hkj

lemma small_sites {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {μ : D Row} (hμ : Positive μ) {t : Set ℕ} (ht : t.Infinite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ⊆ t, u.Infinite ∧ μ (mask (sites E u)) < δ := by
  let S := {r : ℝ | ∃ u ⊆ t, u.Infinite ∧ r = μ (mask (sites E u))}
  have hs : S.Nonempty := ⟨_,t,Subset.rfl,ht,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    exact mass_pos hμ _
  obtain ⟨_,⟨u,hu,hi,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hδ)
  obtain ⟨a,b,ha,hb',hai,hbi,hab⟩ := split_infinite hi
  have ho : μ (mask (sites E a)) + μ (mask (sites E b)) ≤ μ (mask (sites E u)) := by
    rw [← map_add]
    refine hμ.mono fun k => ?_
    by_cases hka : k ∈ sites E a
    · have hkb := Set.disjoint_left.mp (sites_disjoint hd hab) hka
      simp [hka,hkb,sites_mono ha hka]
    · by_cases hkb : k ∈ sites E b
      · simp [hka,hkb,sites_mono hb' hkb]
      · simpa [hka,hkb] using mask_pos (sites E u) k
  have hl := csInf_le hb (show μ (mask (sites E b)) ∈ S from ⟨b,hb'.trans hu,hbi,rfl⟩)
  exact ⟨a,ha.trans hu,hai,by linarith⟩

end Row
end Diestel

-- ===== Disjoint =====



/-! A weak-star null sequence on bounded sequences cannot stay large on
a uniformly bounded family of disjointly supported tests. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

lemma paste {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {y : ℕ → Row} {M : ℝ} (hy : ∀ i, ‖y i‖ ≤ M) :
    ∃ x : Row, ‖x‖ ≤ M ∧ ∀ i k, k ∈ E i → x k = y i k := by
  have hh (k : ℕ) : ∃ t : ℝ, |t| ≤ M ∧ ∀ i, k ∈ E i → t = y i k := by
    by_cases h : ∃ i, k ∈ E i
    · obtain ⟨i,hi⟩ := h
      refine ⟨_,(coord (y i) k).trans (hy i),fun j hj => ?_⟩
      by_cases he : i = j
      · rw [he]
      · exact (Set.disjoint_left.mp (hd he) hi hj).elim
    · exact ⟨0, by rw [abs_zero]; exact (norm_nonneg _).trans (hy 0),
        fun i hk => (h ⟨i,hk⟩).elim⟩
  choose v hv he using hh
  exact ⟨make v M hv, bound hv,fun i k => he k i⟩

lemma enlarging {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {x y : Row} {s : Set ℕ} {i : ℕ} (hi : i ∉ s)
    (hon : ∀ k ∈ E i, x k = y k) (hoff : ∀ k ∉ E i, y k = 0) :
    cut (sites E (insert i s)) x = cut (sites E s) x + y := by
  apply lp.ext
  funext k
  by_cases hk : k ∈ E i
  · have hn : k ∉ sites E s := by
      rintro ⟨j,hj,hkj⟩
      exact Set.disjoint_left.mp (hd (show i ≠ j from fun he => hi (he.symm ▸ hj))) hk hkj
    rw [add_val,cut_out hn,zero_add,cut_in (show k ∈ sites E (insert i s) from
      ⟨i,mem_insert i s,hk⟩)]
    exact hon k hk
  · have he : k ∈ sites E (insert i s) ↔ k ∈ sites E s := by
      constructor
      · rintro ⟨j,hj,hkj⟩
        rcases mem_insert_iff.mp hj with rfl | hj'
        · exact (hk hkj).elim
        · exact ⟨j,hj',hkj⟩
      · exact fun h => sites_mono (subset_insert i s) h
    simp [cut,he,hoff k hk]

lemma further {E : ℕ → Set ℕ} {s t b : Set ℕ}
    (hs : s ⊆ b) (hb : b ⊆ s ∪ t) (x : Row) (k : ℕ) (hk : k ∉ sites E t) :
    (cut (sites E b) x - cut (sites E s) x) k = 0 := by
  have he : k ∈ sites E b ↔ k ∈ sites E s := by
    constructor
    · rintro ⟨i,hi,hki⟩
      rcases hb hi with his | hit
      · exact ⟨i,his,hki⟩
      · exact (hk ⟨i,hit,hki⟩).elim
    · exact fun h => sites_mono hs h
  simp [cut,he]

theorem disjoint_tests {f : ℕ → D Row} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {y : ℕ → Row} (hy : ∀ i, ‖y i‖ ≤ M) (ho : ∀ i k, k ∉ E i → y i k = 0)
    {l : ℕ → ℕ} (hl : ∀ i, i ≤ l i) (hbig : ∀ i, δ < |f (l i) (y i)|) : False := by
  obtain ⟨x,hx,hxy⟩ := paste hd hy
  let z (s : Set ℕ) := cut (sites E s) x
  have hz (s : Set ℕ) : ‖z s‖ ≤ M := (norm_cut _ _).trans hx
  let P (n : ℕ) (s : Set ℕ) := ∃ j ≥ n, δ / 2 < |f j (z s)|
  have step (n : ℕ) (s t : Set ℕ) (ht : t.Infinite) (hst : Disjoint s t) :
      ∃ s' t' : Set ℕ, t'.Infinite ∧ Disjoint s' t' ∧ s ⊆ s' ∧ s' ∪ t' ⊆ s ∪ t ∧
        ∀ b : Set ℕ, s' ⊆ b → b ⊆ s' ∪ t' → P n b := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((hf (z s)).abs.eventually_lt_const (show |(0:ℝ)| < δ/4 by rw [abs_zero]; positivity))
    obtain ⟨i,hi,hin⟩ := ht.exists_gt (max N n)
    have hne : i ∉ s := Set.disjoint_right.mp hst hi
    have hsmall := hN (l i) ((le_max_left ..).trans (hin.le.trans (hl i)))
    obtain ⟨μ,_,hμ⟩ := majorant (f (l i))
    obtain ⟨u,hu,hui,hcut⟩ := small_sites hd hμ.positive
      (ht.sdiff (finite_singleton i)) (show (0:ℝ) < δ / (8*M) by positivity)
    have hu' : u ⊆ t := fun k hk => (hu hk).1
    have hu'' : i ∉ u := fun h => (hu h).2 (mem_singleton i)
    refine ⟨insert i s,u,hui,?_,subset_insert i s,?_,?_⟩
    · rw [Set.disjoint_left]
      intro k hk hku
      rcases mem_insert_iff.mp hk with rfl | hks
      · exact hu'' hku
      · exact Set.disjoint_left.mp hst hks (hu' hku)
    · exact union_subset (insert_subset (Or.inr hi) subset_union_left) (hu'.trans subset_union_right)
    · intro b hsb hb
      refine ⟨l i,(le_max_right ..).trans (hin.le.trans (hl i)),?_⟩
      have hh := limited hμ (sites E u) (z b - z (insert i s))
        (show ‖z b - z (insert i s)‖ ≤ M+M from
          (norm_sub_le ..).trans (add_le_add (hz _) (hz _))) (further hsb hb x)
      have he : z (insert i s) = z s + y i := enlarging hd hne (hxy i) (ho i)
      rw [he,map_sub,map_add] at hh
      have hl' := (lt_div_iff₀ (by positivity : 0 < 8*M)).mp hcut
      have hm := abs_lt.mp hsmall
      have hb' := lt_abs.mp (hbig i)
      rw [lt_abs]
      rcases hb' with hp | hp
      · left; linarith [abs_le.mp hh]
      · right; linarith [abs_le.mp hh]
  obtain ⟨s,hs⟩ := fuse_sets P step
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hf (z s)).abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by rw [abs_zero]; positivity))
  obtain ⟨j,hj,h⟩ := hs N
  exact (hN j hj).not_ge h.le

end Row
end Diestel

-- ===== FiniteTests =====



/-! A finite-coordinate form of weak-star density, proved by separation. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finite_coordinate (z : D (D E)) (N : ℕ) (f : Fin N → D E)
    (L : D (Fin N → ℝ)) :
    z (L.comp (ContinuousLinearMap.pi f)) = L (fun i => z (f i)) := by
  let c : Fin N → ℝ := fun i => L (Pi.single i (1 : ℝ))
  have expL (a : Fin N → ℝ) : L a = ∑ i, c i * a i := by
    calc
      L a = L (∑ i, Pi.single i (a i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : Pi.single i (a i) = a i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [h, map_smul, smul_eq_mul, mul_comm]
  have he : L.comp (ContinuousLinearMap.pi f) = ∑ i, c i • f i := by
    ext x
    rw [ContinuousLinearMap.comp_apply, expL, sum_apply]
    rfl
  rw [he,map_sum,expL]
  simp only [map_smul, smul_eq_mul]

lemma finite_approx (z : D (D E)) (f : ℕ → D E) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ‖x‖ ≤ ‖z‖ ∧ ∀ i < N, |f i x - z (f i)| < δ := by
  let F : Fin N → D E := fun i => f i
  let T := ContinuousLinearMap.pi F
  let S := T '' Metric.closedBall (0 : E) ‖z‖
  let b : Fin N → ℝ := fun i => z (F i)
  have hc : Convex ℝ S := (convex_closedBall (0 : E) ‖z‖).linear_image T.toLinearMap
  have hb : b ∈ closure S := by
    by_contra ht
    obtain ⟨L,u,hl,hb⟩ := geometric_hahn_banach_closed_point hc.closure isClosed_closure ht
    have hu : 0 < u := by
      have h := hl (T 0) (subset_closure ⟨0, by simp, rfl⟩)
      simpa using h
    let l := L.comp T
    have hz : u < z l := by
      dsimp [l,T]
      rw [finite_coordinate]
      exact hb
    have hp : u < ‖z‖ * ‖l‖ :=
      hz.trans_le (le_abs_self _ |>.trans (abs_apply _ _))
    have hr : 0 < ‖z‖ := pos_of_mul_pos_left (hu.trans hp) (norm_nonneg l)
    obtain ⟨x,hx,hxl⟩ := pos_test l ((div_lt_iff₀ hr).2 (by rwa [mul_comm]))
    have hh := hl (T (‖z‖ • x)) (subset_closure ⟨‖z‖ • x, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_norm]
      exact mul_le_of_le_one_right hr.le hx, rfl⟩)
    change l (‖z‖ • x) < u at hh
    rw [map_smul,smul_eq_mul,mul_comm] at hh
    exact hh.not_ge ((div_lt_iff₀ hr).mp hxl).le
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hb δ hδ
  rw [dist_comm,dist_eq_norm] at hd
  refine ⟨x, by simpa [Metric.mem_closedBall] using hx, fun i hi => ?_⟩
  have h := (norm_le_pi_norm (T x - b) (⟨i,hi⟩ : Fin N)).trans_lt hd
  exact h

end Diestel

-- ===== SmallDifference =====



/-!
For any positive functional one can find a single test vector whose nearby
vectors in the associated quadratic form pass arbitrarily many finite tests.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

def tube (f : ℕ → D Row) (z : D (D Row)) (δ : ℝ) (N : ℕ) : Set Row :=
  {x | ‖x‖ ≤ ‖z‖ ∧ ∀ i < N, |f i x - z (f i)| < δ}

lemma tube_mid {f : ℕ → D Row} {z : D (D Row)} {δ : ℝ} {N : ℕ}
    {x y : Row} (hx : x ∈ tube f z δ N) (hy : y ∈ tube f z δ N) :
    (1/2 : ℝ) • (x+y) ∈ tube f z δ N := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith [norm_add_le x y,hx.1,hy.1]
  · intro i hi
    rw [map_smul,map_add,smul_eq_mul]
    obtain ⟨hl,hu⟩ := abs_lt.mp (hx.2 i hi)
    obtain ⟨hl',hu'⟩ := abs_lt.mp (hy.2 i hi)
    rw [abs_lt]
    constructor <;> linarith

lemma energy_id (μ : D Row) (x y : Row) :
    μ ((y-x)*(y-x)) + 4 * μ (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      2 * μ (x*x) + 2 * μ (y*y) := by
  have hh : (y-x)*(y-x) + (4:ℝ) • (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      (2:ℝ) • (x*x) + (2:ℝ) • (y*y) := by
    apply lp.ext
    funext i
    simp only [add_val, sub_val, mul_val, smul_val]
    ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg (fun w => μ w) hh

lemma small_difference (f : ℕ → D Row) (z : D (D Row)) {μ : D Row} (hμ : Positive μ)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∃ x : Row, ‖x‖ ≤ ‖z‖ ∧ ∀ i : ℕ, ∃ y : Row, ‖y‖ ≤ ‖z‖ ∧
      |f i y - z (f i)| < δ ∧ μ ((y-x)*(y-x)) < e := by
  let S := tube f z δ
  let V (N : ℕ) := (fun x : Row => μ (x*x)) '' S N
  let a (N : ℕ) := sInf (V N)
  have vn (N : ℕ) : (V N).Nonempty :=
    Set.Nonempty.image _ (show (S N).Nonempty from finite_approx z f N hδ)
  have vb (N : ℕ) : BddBelow (V N) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact hμ.sq x
  have ha (N : ℕ) (x : Row) (hx : x ∈ S N) : a N ≤ μ (x*x) :=
    csInf_le (vb N) ⟨x,hx,rfl⟩
  have hu : BddAbove (Set.range a) := by
    refine ⟨‖μ‖ * (‖z‖ * ‖z‖), ?_⟩
    rintro _ ⟨N,rfl⟩
    obtain ⟨x,hx⟩ : (S N).Nonempty := finite_approx z f N hδ
    exact (ha N x hx).trans ((le_abs_self _).trans ((abs_apply μ _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le x x).trans
        (mul_self_le_mul_self (norm_nonneg x) hx.1)) (norm_nonneg μ))))
  let r := sSup (Set.range a)
  have approx (N : ℕ) : ∃ x ∈ S N, μ (x*x) < r + e/16 := by
    have hu' : a N ≤ r := le_csSup hu (Set.mem_range_self N)
    obtain ⟨_,⟨x,hx,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (vn N)
      (show a N < r + e/16 by linarith)
    exact ⟨x,hx,hl⟩
  obtain ⟨_,⟨N,rfl⟩,hl⟩ := exists_lt_of_lt_csSup (Set.range_nonempty a)
    (show r - e/16 < r by linarith)
  obtain ⟨x,hx,hqx⟩ := approx N
  refine ⟨x,hx.1,fun i => ?_⟩
  obtain ⟨y,hy,hqy⟩ := approx (N+i+1)
  have hy' : y ∈ S N := ⟨hy.1, fun j hj => hy.2 j (by omega)⟩
  refine ⟨y,hy.1,hy.2 i (by omega),?_⟩
  have hm := ha N _ (tube_mid hx hy')
  linarith [energy_id μ x y]
end Row
end Diestel

-- ===== RowsGroth =====



/-!
The Grothendieck theorem for bounded real sequences. A hypothetical failure of
weak convergence yields large disjoint tests by keeping their total mass small
for an ultralimit of positive majorants.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

lemma find_piece {f μ : ℕ → D Row} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C) (hb : ∀ n, ‖f n‖ ≤ C) (hm : ∀ n, Dominates (f n) (μ n))
    {u : Free} {ν : D Row} (hp : Positive ν)
    (hu : ∀ x, Tendsto (fun n => μ n x) u.filt (𝓝 (ν x)))
    {z : D (D Row)} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ᶠ n in u.filt, 8*δ ≤ |z (f n)|)
    {M : ℝ} (hM : 0 < M) (hM' : ‖z‖+‖z‖ ≤ M)
    (N : ℕ) (s : Set ℕ) (hs : ν (mask s) < δ/M) :
    ∃ (t : Set ℕ) (n : ℕ) (w : Row), ν (mask (s ∪ t)) < δ/M ∧
      Disjoint s t ∧ N ≤ n ∧ ‖w‖ ≤ M ∧ (∀ k ∉ t, w k = 0) ∧ δ < |f n w| := by
  let r := δ/C
  have hr : 0 < r := div_pos hδ hC
  have he : 0 < (δ/M - ν (mask s)) * r^2 := mul_pos (sub_pos.mpr hs) (by positivity)
  obtain ⟨x,hx,hxy⟩ := small_difference f z hp hδ he
  obtain ⟨n,hn,hzn,hsn,hxn⟩ := ((Eventually.filter_mono u.2 (eventually_ge_atTop N)).and
    (hz.and (((hu (mask s)).eventually_lt_const hs).and
      (((hf x).mono_left u.2).abs.eventually_lt_const (show |(0:ℝ)| < δ by simpa))))).exists
  obtain ⟨y,hy,hy',hq⟩ := hxy n
  let v := y-x
  have hv : ‖v‖ ≤ M := (norm_sub_le y x).trans ((add_le_add hy hx).trans hM')
  let t := {k : ℕ | k ∉ s ∧ r < |v k|}
  have ht : ν (mask t) < δ/M - ν (mask s) := by
    have hh : r^2 * ν (mask t) ≤ ν (v*v) := by
      rw [← smul_eq_mul, ← map_smul]
      apply hp.mono
      intro k
      rw [smul_val,mask_val,mul_val]
      split
      · next hk =>
          have hl : r < |v k| := hk.2
          nlinarith [sq_abs (v k)]
      · rw [mul_zero]
        exact mul_self_nonneg _
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ r^2)
    rw [mul_comm (r^2) (δ/M - _)]
    exact hh.trans_lt hq
  have hd : Disjoint s t := Set.disjoint_left.mpr fun _ h h' => h'.1 h
  refine ⟨t,n,cut t v,?_,hd,hn,(norm_cut t v).trans hv,fun _ hk => cut_out hk _,?_⟩
  · linarith [mass_union hp s t]
  have hvs : |f n (cut s v)| ≤ δ :=
    (cut_estimate (hm n) s v hv).trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hM).mp hsn).le)
  have he' : ‖v - cut s v - cut t v‖ ≤ r := by
    refine bound fun k => ?_
    by_cases hks : k ∈ s
    · have hkt := Set.disjoint_left.mp hd hks
      rw [sub_val,sub_val,cut_in hks,cut_out hkt]
      simpa using hr.le
    · by_cases hkt : k ∈ t
      · rw [sub_val,sub_val,cut_out hks,cut_in hkt]
        simpa using hr.le
      · have hk : |v k| ≤ r := le_of_not_gt (fun hl => hkt ⟨hks,hl⟩)
        rwa [sub_val,sub_val,cut_out hks,cut_out hkt,sub_zero,sub_zero]
  have herror : |f n (v - cut s v - cut t v)| ≤ δ :=
    (abs_apply _ _).trans ((mul_le_mul (hb n) he' (norm_nonneg _) hC.le).trans (by
      dsimp [r]; rw [mul_div_cancel₀ _ hC.ne']))
  rw [map_sub,map_sub,show f n v = f n y - f n x from map_sub ..] at herror
  rcases le_abs.mp hzn with h | h <;> rw [lt_abs]
  · left; linarith [abs_le.mp herror,abs_le.mp hvs,abs_lt.mp hxn,abs_lt.mp hy']
  · right; linarith [abs_le.mp herror,abs_le.mp hvs,abs_lt.mp hxn,abs_lt.mp hy']

theorem groth : Groth Row := by
  apply groth_of_zero
  intro f hf z
  obtain ⟨C,hC,hb⟩ := null_bound hf
  choose μ hμ hm using fun n => majorant (f n)
  have hbc (n : ℕ) : ‖μ n‖ ≤ C := (hμ n).trans (hb n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra ht
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨u,hz⟩ := Free.select (P := fun n => 8*δ ≤ |z (f n)|) (by
    intro hh
    apply ht
    filter_upwards [hh] with n hn
    rw [Real.dist_eq,sub_zero]
    dsimp [δ] at hn
    linarith)
  let ν := u.weakLim μ C hbc
  have hu (x : Row) : Tendsto (fun n => μ n x) u.filt (𝓝 (ν x)) := u.tendsto_weakLim μ C hbc x
  have hp : Positive ν := fun x hx => ge_of_tendsto (hu x)
    (Eventually.of_forall fun n => (hm n).positive x hx)
  let M := ‖z‖ + ‖z‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' : ‖z‖+‖z‖ ≤ M := by dsimp [M]; linarith
  let p (_ : ℕ) (s : Set ℕ) := ν (mask s) < δ/M
  let r (i : ℕ) (s a : Set ℕ) := ∃ (t : Set ℕ) (n : ℕ) (w : Row),
    a = s ∪ t ∧ Disjoint s t ∧ i ≤ n ∧ ‖w‖ ≤ M ∧ (∀ k ∉ t, w k = 0) ∧ δ < |f n w|
  obtain ⟨s,_,hs⟩ := iterate_steps (p := p) (r := r)
    ⟨∅, by simp only [p,mask_empty,map_zero]; exact div_pos hδ hM⟩ (by
      intro i s h
      obtain ⟨t,n,w,ht',ht⟩ := find_piece hf hC hb hm hp hu hδ hz hM hM' i s h
      exact ⟨s ∪ t,ht',t,n,w,rfl,ht⟩)
  dsimp only [r] at hs
  choose E l y he hd hl hy ho hh using hs
  have sm : Monotone s := monotone_nat_of_le_succ (by
    intro n
    rw [he n]
    exact subset_union_left)
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (E i) (E j) := by
    have hsub : E i ⊆ s (i+1) := by rw [he i]; exact subset_union_right
    exact (hd j).mono_left (hsub.trans (sm hij))
  have hpair : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  exact disjoint_tests hf hpair hM hδ hy ho hl hh
end Row
end Diestel

-- ===== Positive =====



/-! The finite row argument and uniform tail estimate give the positive half. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

lemma rows_vanish {f : ℕ → D Grid} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (z : D (D Grid)) (m : ℕ) :
    Tendsto (fun n => z (pull (front m) (f n))) atTop (𝓝 0) := by
  induction m with
  | zero =>
    have h0 (g : D Grid) : pull (front 0) g = 0 := by
      have hh (x : Grid) : front 0 x = 0 := by
        apply ext
        intro i
        rw [front_val,ite_eq_right (Nat.not_lt_zero i)]
        rfl
      ext x
      simp only [pull_val,hh,map_zero,zero_apply]
    simp only [h0,map_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    have hs (g : D Grid) : pull (front (m+1)) g =
        pull (front m) g + pull (row m) (pull (put m) g) := by
      ext x
      simp only [add_apply,pull_val,front_succ,map_add]
    have ht := Row.groth (fun n => pull (put m) (f n)) 0
      (fun x => hf (put m x)) (z.comp (pull (row m)))
    have hh : Tendsto (fun n => z (pull (row m) (pull (put m) (f n)))) atTop (𝓝 0) := by
      rw [map_zero] at ht
      exact ht
    simpa only [hs,map_add,add_zero] using ih.add hh

theorem groth : Groth Grid := by
  apply groth_of_zero
  intro f hf z
  obtain ⟨C,hC,hb⟩ := null_bound hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := small_dual_back z (show 0 < (ε/2)/C by positivity)
  have he := (rows_vanish hf z m).abs.eventually_lt_const
    (show |(0:ℝ)| < ε/2 by rw [abs_zero]; positivity)
  filter_upwards [he] with n hn
  have ht : |z (pull (back m) (f n))| ≤ ε/2 := by
    refine (abs_apply (pull (pull (back m)) z) (f n)).trans ?_
    have h := mul_le_mul hm (hb n) (norm_nonneg _) (by positivity)
    rwa [div_mul_cancel₀ _ hC.ne'] at h
  rw [Real.dist_eq,sub_zero,← pull_split m (f n),map_add]
  exact (abs_add_le ..).trans_lt (by linarith)

end Grid
end Diestel

-- ===== Columns =====



/-! A fixed column gives simultaneous bounded readings on the bidual.
Taking a common limit of the columns preserves every finite sum bound. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def cell (i k : ℕ) : D Grid := (entry i k default).comp (row i)

lemma cell_val (i k : ℕ) (x : Grid) : cell i k x = entry i k default (x.data i) := rfl

lemma cell_le (i k : ℕ) : ‖cell i k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact (x.slot i k default).trans hx.le

def polarity (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

lemma polarity_abs (a : ℝ) : |polarity a| = 1 := by
  unfold polarity
  split <;> norm_num

lemma polarity_mul (a : ℝ) : polarity a * a = |a| := by
  unfold polarity
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ → D E)
    (hp : ∀ (x : E) (s : Finset ℕ), (∑ i ∈ s, |p i x|) ≤ ‖x‖)
    (z : D (D E)) (s : Finset ℕ) : (∑ i ∈ s, |z (p i)|) ≤ ‖z‖ := by
  let c (i : ℕ) := polarity (z (p i))
  let L : D E := ∑ i ∈ s, c i • p i
  have hb : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
    dsimp only [L,c]
    rw [Real.norm_eq_abs, sum_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [smul_apply,smul_eq_mul,abs_mul,polarity_abs,one_mul]
    exact (hp x s).trans hx.le
  have he : z L = ∑ i ∈ s, |z (p i)| := by
    simp only [L,c,map_sum,map_smul,smul_eq_mul,polarity_mul]
  rw [← he]
  exact (le_abs_self _).trans ((abs_apply _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb))

lemma column_transfer (z : D (D Grid)) (s : Finset ℕ) (k : ℕ) :
    (∑ i ∈ s, |z (cell i k)|) ≤ ‖z‖ :=
  transfer (fun i => cell i k) (fun x S => x.col_bound S k default) z s

abbrev U : Free := default

lemma cell_test_bound (i k : ℕ) : ‖Free.evalAt (cell i k)‖ ≤ 1 :=
  (Free.evalAt_le _).trans (cell_le i k)

def signal (i : ℕ) : D (D (D Grid)) :=
  U.weakLim (fun k => Free.evalAt (cell i k)) 1 (cell_test_bound i)

lemma read_signal (i : ℕ) (z : D (D Grid)) :
    Tendsto (fun k => z (cell i k)) U.filt (𝓝 (signal i z)) :=
  U.tendsto_weakLim _ _ (cell_test_bound i) z

lemma signal_bound (z : D (D Grid)) (s : Finset ℕ) :
    (∑ i ∈ s, |signal i z|) ≤ ‖z‖ := by
  have h := tendsto_finsetSum s (fun i _ => (read_signal i z).abs)
  exact le_of_tendsto h (Eventually.of_forall fun k => column_transfer z s k)

lemma signal_summable (z : D (D Grid)) : Summable (fun i => |signal i z|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (signal_bound z)

def prefixTest (n : ℕ) : D (D (D Grid)) := ∑ i ∈ Finset.range n, signal i

lemma prefix_le (n : ℕ) : ‖prefixTest n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro z hz
  rw [Real.norm_eq_abs, prefixTest, sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((signal_bound z _).trans hz.le)

def allTest : D (D (D Grid)) := U.weakLim prefixTest 1 prefix_le

lemma prefix_converges (z : D (D Grid)) :
    Tendsto (fun n => prefixTest n z) atTop (𝓝 (allTest z)) := by
  have ht : Tendsto (fun n => prefixTest n z) atTop (𝓝 (∑' i, signal i z)) := by
    simp only [prefixTest,sum_apply]
    exact (signal_summable z).of_abs.hasSum.tendsto_sum_nat
  have he := tendsto_nhds_unique (U.tendsto_weakLim prefixTest 1 prefix_le z) (ht.mono_left U.2)
  rw [show allTest z = _ from he]
  exact ht

end Grid
end Diestel

-- ===== Negative =====



/-!
Constant initial segments of one row have norm one or zero. In the bidual
their weak-star limit has every ordinary entry of that row equal to one.
The prefix functionals converge pointwise, but a fourth-dual functional
distinguishes all of them from their limit.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def segment (m : ℕ) : Row :=
  Row.make (fun j => if j < m then 1 else 0) 1 fun j => by split <;> norm_num

lemma segment_val (m j : ℕ) : segment m j = if j < m then 1 else 0 := rfl

lemma segment_le (m : ℕ) : ‖segment m‖ ≤ 1 := by
  apply Row.bound
  intro j
  rw [segment_val]
  split <;> norm_num

lemma segment_zero (m : ℕ) (u : Free) : u.read (segment m) = 0 := by
  apply u.read_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [segment_val,ite_eq_right hj.not_gt]

lemma segment_test_le (i m : ℕ) : ‖Free.evalAt (put i (segment m))‖ ≤ 1 :=
  (Free.evalAt_le _).trans (put_bound i (segment_le _) (segment_zero _))

def liftRow (i : ℕ) : D (D Grid) :=
  U.weakLim (fun m => Free.evalAt (put i (segment m))) 1 (segment_test_le i)

lemma lift_le (i : ℕ) : ‖liftRow i‖ ≤ 1 :=
  U.norm_weakLim _ _ _ zero_le_one

lemma lift_limit (i : ℕ) (f : D Grid) :
    Tendsto (fun m => f (put i (segment m))) U.filt (𝓝 (liftRow i f)) :=
  U.tendsto_weakLim _ _ (segment_test_le i) f

lemma cell_lift (i j k : ℕ) (h : j < k) :
    liftRow i (cell j k) = if j = i then 1 else 0 := by
  apply tendsto_nhds_unique (lift_limit i (cell j k))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop k).filter_mono U.2] with m hm
  rw [cell_val,put_data,entry_lt h]
  by_cases hji : j = i
  · rw [ite_eq_left hji,ite_eq_left hji,segment_val,ite_eq_left (by omega : k-(j+1) < m)]
  · rw [ite_eq_right hji,ite_eq_right hji,Row.zero_val]

lemma signal_lift (j i : ℕ) : signal j (liftRow i) = if j = i then 1 else 0 := by
  apply tendsto_nhds_unique (read_signal j (liftRow i))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop j).filter_mono U.2] with k hk
  exact (cell_lift i j k hk).symm

lemma prefix_lift (n i : ℕ) : prefixTest n (liftRow i) = if i < n then 1 else 0 := by
  simp [prefixTest,sum_apply,signal_lift]

lemma all_lift (i : ℕ) : allTest (liftRow i) = 1 := by
  apply tendsto_nhds_unique (prefix_converges (liftRow i))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [prefix_lift,ite_eq_left hn]

lemma lift_test_le (i : ℕ) : ‖Free.evalAt (liftRow i)‖ ≤ 1 :=
  (Free.evalAt_le _).trans (lift_le _)

def detector : D (D (D (D Grid))) :=
  U.weakLim (fun i => Free.evalAt (liftRow i)) 1 lift_test_le

lemma detector_limit (f : D (D (D Grid))) :
    Tendsto (fun i => f (liftRow i)) U.filt (𝓝 (detector f)) :=
  U.tendsto_weakLim _ _ lift_test_le f

lemma detector_prefix (n : ℕ) : detector (prefixTest n) = 0 := by
  apply tendsto_nhds_unique (detector_limit (prefixTest n))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_ge_atTop n).filter_mono U.2] with i hi
  rw [prefix_lift,ite_eq_right hi.not_gt]

lemma detector_all : detector allTest = 1 := by
  apply tendsto_nhds_unique (detector_limit allTest)
  simpa only [all_lift] using (tendsto_const_nhds (x := (1:ℝ)) (f := U.filt))

theorem not_groth_bidual : ¬ Groth (D (D Grid)) := by
  intro h
  have ht := h prefixTest allTest prefix_converges detector
  simp only [detector_prefix,detector_all] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end Grid
end Diestel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149326.main) := by
  intro h
  exact Diestel.Grid.not_groth_bidual (h Diestel.Grid Diestel.Grid.groth)

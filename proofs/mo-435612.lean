import OMAStatements.S_mo_435612
import Mathlib

namespace OMAx

/-- chains on tuples of length p -/
abbrev TC (V : Type) (p : ℕ) := (Fin p → V) →₀ ℤ

noncomputable section

/-- augmented boundary -/
def tb {V : Type} (p : ℕ) : TC V (p+1) →ₗ[ℤ] TC V p :=
  Finsupp.linearCombination ℤ
    (fun l => ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • Finsupp.single (l ∘ i.succAbove) (1:ℤ))

/-- cone -/
def cn {V : Type} (b : V) {p : ℕ} : TC V p →ₗ[ℤ] TC V (p+1) :=
  Finsupp.lmapDomain ℤ ℤ (fun l => (Fin.cons b l : Fin (p+1) → V))

def tm {V W : Type} (A : V → W) {p : ℕ} : TC V p →ₗ[ℤ] TC W p :=
  Finsupp.lmapDomain ℤ ℤ (fun l => A ∘ l)

lemma tb_single {V : Type} (p : ℕ) (l : Fin (p+1) → V) :
    tb p (Finsupp.single l 1) =
      ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • Finsupp.single (l ∘ i.succAbove) (1:ℤ) := by
  simp [tb]

lemma cn_single {V : Type} (b : V) {p : ℕ} (l : Fin p → V) (m : ℤ) :
    cn b (Finsupp.single l m) = Finsupp.single (Fin.cons b l : Fin (p+1) → V) m := by
  simp [cn]

lemma tm_single {V W : Type} (A : V → W) {p : ℕ} (l : Fin p → V) (m : ℤ) :
    tm A (Finsupp.single l m) = Finsupp.single (A ∘ l) m := by
  simp [tm]

lemma tb_cn_zero {V : Type} (b : V) (c : TC V 0) : tb 0 (cn b c) = c := by
  have : (tb 0 ∘ₗ cn b : TC V 0 →ₗ[ℤ] TC V 0) = LinearMap.id := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cn_single, tb_single]
    simp
  exact LinearMap.congr_fun this c

lemma cons_succAbove_succ {V : Type} (b : V) {p : ℕ} (l : Fin (p+1) → V) (j : Fin (p+1)) :
    (Fin.cons b l : Fin (p+2) → V) ∘ (j.succ).succAbove = Fin.cons b (l ∘ j.succAbove) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

lemma cons_succAbove_zero {V : Type} (b : V) {p : ℕ} (l : Fin p → V) :
    (Fin.cons b l : Fin (p+1) → V) ∘ (0 : Fin (p+1)).succAbove = l := by
  ext k; simp

lemma tb_cn {V : Type} (b : V) {p : ℕ} (c : TC V (p+1)) :
    tb (p+1) (cn b c) = c - cn b (tb p c) := by
  have : (tb (p+1) ∘ₗ cn b : TC V (p+1) →ₗ[ℤ] TC V (p+1)) = LinearMap.id - cn b ∘ₗ tb p := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cn_single, tb_single,
      LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ, cons_succAbove_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [cons_succAbove_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul]
  exact LinearMap.congr_fun this c

lemma tb_tb {V : Type} (p : ℕ) (c : TC V (p+2)) : tb p (tb (p+1) c) = 0 := by
  induction p with
  | zero =>
    have : (tb 0 ∘ₗ tb 1 : TC V 2 →ₗ[ℤ] TC V 0) = 0 := by
      ext l : 2
      obtain ⟨b, l', rfl⟩ : ∃ b l', l = (Fin.cons b l' : Fin 2 → V) :=
        ⟨l 0, Fin.tail l, (Fin.cons_self_tail l).symm⟩
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← cn_single, tb_cn, map_sub, tb_cn_zero]; simp
    exact LinearMap.congr_fun this c
  | succ p ih =>
    have : (tb (p+1) ∘ₗ tb (p+2) : TC V (p+3) →ₗ[ℤ] TC V (p+1)) = 0 := by
      ext l : 2
      obtain ⟨b, l', rfl⟩ : ∃ b l', l = (Fin.cons b l' : Fin (p+3) → V) :=
        ⟨l 0, Fin.tail l, (Fin.cons_self_tail l).symm⟩
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← cn_single, tb_cn, map_sub, tb_cn, ih]; simp
    exact LinearMap.congr_fun this c

lemma tb_tm {V W : Type} (A : V → W) {p : ℕ} (c : TC V (p+1)) :
    tb p (tm A c) = tm A (tb p c) := by
  have : (tb p ∘ₗ tm A : TC V (p+1) →ₗ[ℤ] TC W p) = tm A ∘ₗ tb p := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single, tb_single, map_sum,
      map_zsmul]
    rfl
  exact LinearMap.congr_fun this c

lemma tm_cn {V W : Type} (A : V → W) (b : V) {p : ℕ} (c : TC V p) :
    tm A (cn b c) = cn (A b) (tm A c) := by
  have : (tm A ∘ₗ cn b : TC V p →ₗ[ℤ] TC W (p+1)) = cn (A b) ∘ₗ tm A := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single, cn_single]
    congr 1
    ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
  exact LinearMap.congr_fun this c

/-! subdivision -/
section Sd
variable {V : Type} (bc : ∀ p, (Fin (p+1) → V) → V)

def Sd : ∀ p, TC V p →ₗ[ℤ] TC V p
  | 0 => LinearMap.id
  | p+1 => Finsupp.linearCombination ℤ
      (fun l => cn (bc p l) (Sd p (tb p (Finsupp.single l 1))))

def Td : ∀ p, TC V p →ₗ[ℤ] TC V (p+1)
  | 0 => 0
  | p+1 => Finsupp.linearCombination ℤ
      (fun l => cn (bc p l) (Finsupp.single l 1 - Sd bc (p+1) (Finsupp.single l 1)
        - Td p (tb p (Finsupp.single l 1))))

lemma Sd_zero (c : TC V 0) : Sd bc 0 c = c := rfl

lemma Sd_single (p : ℕ) (l : Fin (p+1) → V) :
    Sd bc (p+1) (Finsupp.single l 1) = cn (bc p l) (Sd bc p (tb p (Finsupp.single l 1))) := by
  rw [Sd]; simp

lemma Td_zero (c : TC V 0) : Td bc 0 c = 0 := rfl

lemma Td_single (p : ℕ) (l : Fin (p+1) → V) :
    Td bc (p+1) (Finsupp.single l 1) = cn (bc p l) (Finsupp.single l 1
      - Sd bc (p+1) (Finsupp.single l 1) - Td bc p (tb p (Finsupp.single l 1))) := by
  rw [Td]; simp

lemma tb_Sd (p : ℕ) (c : TC V (p+1)) : tb p (Sd bc (p+1) c) = Sd bc p (tb p c) := by
  have : (tb p ∘ₗ Sd bc (p+1) : TC V (p+1) →ₗ[ℤ] TC V p) = Sd bc p ∘ₗ tb p := by
    induction p with
    | zero =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [Sd_single, tb_cn_zero]
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [Sd_single, tb_cn]
      have := LinearMap.congr_fun (ih 0) (tb (p+1) (Finsupp.single l 1))
      simp only [LinearMap.comp_apply] at this
      rw [this, tb_tb]; simp
  exact LinearMap.congr_fun this c

lemma tb_Td (p : ℕ) (c : TC V (p+1)) :
    tb (p+1) (Td bc (p+1) c) = c - Sd bc (p+1) c - Td bc p (tb p c) := by
  have : (tb (p+1) ∘ₗ Td bc (p+1) : TC V (p+1) →ₗ[ℤ] TC V (p+1)) =
      LinearMap.id - Sd bc (p+1) - Td bc p ∘ₗ tb p := by
    induction p with
    | zero =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      rw [Td_single, tb_cn, map_sub (tb _), map_sub (tb _), tb_Sd]
      simp [Sd_zero, Td_zero]
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      rw [Td_single, tb_cn, map_sub (tb _), map_sub (tb _), tb_Sd]
      have := LinearMap.congr_fun (ih 0) (tb (p+1) (Finsupp.single l 1))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
      rw [this, tb_tb]; simp
  exact LinearMap.congr_fun this c

variable {W : Type} (bc' : ∀ p, (Fin (p+1) → W) → W) (A : V → W)
  (hA : ∀ p l, A (bc p l) = bc' p (A ∘ l))
include hA

lemma tm_Sd (p : ℕ) (c : TC V p) : tm A (Sd bc p c) = Sd bc' p (tm A c) := by
  have : (tm A ∘ₗ Sd bc p : TC V p →ₗ[ℤ] TC W p) = Sd bc' p ∘ₗ tm A := by
    induction p with
    | zero => rfl
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single]
      have := LinearMap.congr_fun (ih 0) (tb p (Finsupp.single l 1))
      simp only [LinearMap.comp_apply] at this
      rw [Sd_single, Sd_single, tm_cn, this, hA, ← tb_tm, tm_single]
  exact LinearMap.congr_fun this c

lemma tm_Td (p : ℕ) (c : TC V p) : tm A (Td bc p c) = Td bc' p (tm A c) := by
  have : (tm A ∘ₗ Td bc p : TC V p →ₗ[ℤ] TC W (p+1)) = Td bc' p ∘ₗ tm A := by
    induction p with
    | zero => rfl
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single]
      have := LinearMap.congr_fun (ih 0) (tb p (Finsupp.single l 1))
      simp only [LinearMap.comp_apply] at this
      rw [Td_single, Td_single, tm_cn, map_sub (tm _), map_sub (tm _), this, hA, ← tb_tm, tm_single,
        tm_Sd bc bc' A hA, tm_single]
  exact LinearMap.congr_fun this c

end Sd

/-! prism -/
section Pr
variable {V J : Type} (j0 j1 : J)

def Pr : ∀ p, TC V p →ₗ[ℤ] TC (V × J) (p+1)
  | 0 => 0
  | p+1 => Finsupp.linearCombination ℤ
      (fun l => cn (l 0, j0) (Finsupp.single (fun i => (l i, j1)) 1
        - Finsupp.single (fun i => (l i, j0)) 1 - Pr p (tb p (Finsupp.single l 1))))

lemma Pr_zero (c : TC V 0) : Pr j0 j1 0 c = 0 := rfl

lemma Pr_single (p : ℕ) (l : Fin (p+1) → V) :
    Pr j0 j1 (p+1) (Finsupp.single l 1) = cn (l 0, j0) (tm (fun v => (v, j1)) (Finsupp.single l 1)
        - tm (fun v => (v, j0)) (Finsupp.single l 1) - Pr j0 j1 p (tb p (Finsupp.single l 1))) := by
  rw [Pr, tm_single, tm_single]; simp; rfl

lemma tb_Pr (p : ℕ) (c : TC V (p+1)) :
    tb (p+1) (Pr j0 j1 (p+1) c) = tm (fun v => (v, j1)) c - tm (fun v => (v, j0)) c
      - Pr j0 j1 p (tb p c) := by
  have : (tb (p+1) ∘ₗ Pr j0 j1 (p+1) : TC V (p+1) →ₗ[ℤ] TC (V × J) (p+1)) =
      tm (fun v => (v, j1)) - tm (fun v => (v, j0)) - Pr j0 j1 p ∘ₗ tb p := by
    induction p with
    | zero =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply]
      rw [Pr_single, tb_cn, map_sub (tb _), map_sub (tb _), tb_tm, tb_tm]
      have : ∀ c : TC V 0, tm (fun v => (v, j1)) c = tm (fun v => (v, j0)) c := by
        intro c
        have : (tm (fun v => (v, j1)) : TC V 0 →ₗ[ℤ] TC (V × J) 0) = tm (fun v => (v, j0)) := by
          ext l : 2
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single]
          congr 1; exact Subsingleton.elim _ _
        rw [this]
      rw [this]
      simp [Pr_zero]
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply]
      have := LinearMap.congr_fun (ih 0) (tb (p+1) (Finsupp.single l 1))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at this
      rw [Pr_single, tb_cn, map_sub (tb _), map_sub (tb _), tb_tm, tb_tm, this, tb_tb]
      simp
  exact LinearMap.congr_fun this c

lemma tm_Pr {W : Type} (A : V → W) (p : ℕ) (c : TC V p) :
    tm (fun x : V × J => (A x.1, x.2)) (Pr j0 j1 p c) = Pr j0 j1 p (tm A c) := by
  have : (tm (fun x : V × J => (A x.1, x.2)) ∘ₗ Pr j0 j1 p : TC V p →ₗ[ℤ] TC (W × J) (p+1)) =
      Pr j0 j1 p ∘ₗ tm A := by
    induction p with
    | zero => rfl
    | succ p ih =>
      ext l : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tm_single]
      have := LinearMap.congr_fun (ih 0) (tb p (Finsupp.single l 1))
      simp only [LinearMap.comp_apply] at this
      rw [Pr_single, Pr_single, tm_cn, map_sub (tm _), map_sub (tm _), this, ← tb_tm, tm_single]
      simp only [tm_single]
      rfl
  exact LinearMap.congr_fun this c

end Pr

end

end OMAx

namespace OMAx

open Finset

/-- topological simplex with p vertices -/
abbrev Dl (p : ℕ) : Type := stdSimplex ℝ (Fin p)

class AffSp (V : Type) [TopologicalSpace V] where
  aff : ∀ {p : ℕ}, (Fin p → V) → C(Dl p, V)
  aff_map : ∀ {p q : ℕ} (l : Fin q → V) (f : Fin p → Fin q) (t : Dl p),
    aff l (stdSimplex.map f t) = aff (l ∘ f) t

open AffSp

noncomputable section

lemma sum_map {p q : ℕ} (f : Fin p → Fin q) (t : Dl p) (g : Fin q → ℝ) :
    ∑ j, (stdSimplex.map f t) j * g j = ∑ i, t i * g (f i) := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f) (f := fun i => t i * g (f i))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun i hi => ?_
  · rfl
  · simp only [Finset.mem_filter] at hi
    rw [hi.2]

instance : AffSp ℝ where
  aff l := ⟨fun t => ∑ i, t i * l i, by
    refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply i).comp continuous_subtype_val⟩
  aff_map l f t := sum_map f t l

instance : AffSp unitInterval where
  aff {p} l := ⟨fun t => ⟨∑ i, t i * (l i : ℝ), by
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) (l i).2.1
      · calc ∑ i, t i * (l i : ℝ) ≤ ∑ i, t i * 1 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i).2.2 (t.2.1 i)
          _ = 1 := by simp⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply i).comp continuous_subtype_val⟩
  aff_map l f t := Subtype.ext (sum_map f t fun i => (l i : ℝ))

instance (N : ℕ) : AffSp (Dl N) where
  aff {p} l := ⟨fun t => ⟨fun k => ∑ i, t i * l i k, by
      constructor
      · exact fun k => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((l i).2.1 k)
      · rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun k => ?_
    refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply i).comp continuous_subtype_val⟩
  aff_map l f t := Subtype.ext (funext fun k => sum_map f t fun i => (l i) k)

instance (V W : Type) [TopologicalSpace V] [TopologicalSpace W] [AffSp V] [AffSp W] :
    AffSp (V × W) where
  aff l := (aff fun i => (l i).1).prodMk (aff fun i => (l i).2)
  aff_map l f t := Prod.ext (aff_map _ f t) (aff_map _ f t)

lemma aff_real {p : ℕ} (l : Fin p → ℝ) (t : Dl p) : aff l t = ∑ i, t i * l i := rfl
lemma aff_I {p : ℕ} (l : Fin p → unitInterval) (t : Dl p) :
    ((aff l t : unitInterval) : ℝ) = ∑ i, t i * (l i : ℝ) := rfl
lemma aff_Dl {p N : ℕ} (l : Fin p → Dl N) (t : Dl p) (k : Fin N) :
    (aff l t) k = ∑ i, t i * l i k := rfl
lemma aff_prod {V W : Type} [TopologicalSpace V] [TopologicalSpace W] [AffSp V] [AffSp W]
    {p : ℕ} (l : Fin p → V × W) (t : Dl p) :
    aff l t = (aff (fun i => (l i).1) t, aff (fun i => (l i).2) t) := rfl

lemma aff_const_I {p : ℕ} (a : unitInterval) (t : Dl p) : aff (fun _ : Fin p => a) t = a := by
  apply Subtype.ext
  rw [aff_I, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

lemma aff_aff {p q N : ℕ} (l : Fin q → Dl N) (m : Fin p → Dl q) (t : Dl p) :
    aff l (aff m t) = aff (fun i => aff l (m i)) t := by
  refine Subtype.ext (funext fun k => ?_)
  change ∑ j, (∑ i, t i * m i j) * l j k = ∑ i, t i * ∑ j, m i j * l j k
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- identity tuple -/
def idt (p : ℕ) : Fin p → Dl p := fun i => stdSimplex.vertex i

lemma aff_idt (p : ℕ) (t : Dl p) : aff (idt p) t = t := by
  refine Subtype.ext (funext fun k => ?_)
  change ∑ i, t i * (Pi.single i (1:ℝ) : Fin p → ℝ) k = t k
  simp [Pi.single_apply]

lemma aff_vertex {p N : ℕ} (l : Fin p → Dl N) (i : Fin p) : aff l (idt p i) = l i := by
  refine Subtype.ext (funext fun k => ?_)
  change ∑ j, (Pi.single i (1:ℝ) : Fin p → ℝ) j * l j k = l i k
  simp [Pi.single_apply]

/-- singular chains, indexed by number of vertices -/
abbrev Ch (p : ℕ) (X : Type) [TopologicalSpace X] := C(Dl p, X) →₀ ℤ

def fc {p : ℕ} (i : Fin (p+1)) : C(Dl p, Dl (p+1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def bd (p : ℕ) : Ch (p+1) X →ₗ[ℤ] Ch p X :=
  Finsupp.linearCombination ℤ
    (fun σ => ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • Finsupp.single (σ.comp (fc i)) (1:ℤ))

lemma bd_single (p : ℕ) (σ : C(Dl (p+1), X)) :
    bd p (Finsupp.single σ 1) =
      ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • Finsupp.single (σ.comp (fc i)) (1:ℤ) := by
  simp [bd]

def cm (f : C(X, Y)) {p : ℕ} : Ch p X →ₗ[ℤ] Ch p Y :=
  Finsupp.lmapDomain ℤ ℤ (fun σ => f.comp σ)

lemma cm_single (f : C(X, Y)) {p : ℕ} (σ : C(Dl p, X)) (m : ℤ) :
    cm f (Finsupp.single σ m) = Finsupp.single (f.comp σ) m := by simp [cm]

lemma bd_cm (f : C(X, Y)) {p : ℕ} (c : Ch (p+1) X) : bd p (cm f c) = cm f (bd p c) := by
  have : (bd p ∘ₗ cm f : Ch (p+1) X →ₗ[ℤ] Ch p Y) = cm f ∘ₗ bd p := by
    ext σ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cm_single, bd_single, map_sum,
      map_zsmul]
    rfl
  exact LinearMap.congr_fun this c

variable {V W : Type} [TopologicalSpace V] [AffSp V] [TopologicalSpace W] [AffSp W]

def push (g : C(V, X)) {p : ℕ} : TC V p →ₗ[ℤ] Ch p X :=
  Finsupp.lmapDomain ℤ ℤ (fun l => g.comp (aff l))

lemma push_single (g : C(V, X)) {p : ℕ} (l : Fin p → V) (m : ℤ) :
    push g (Finsupp.single l m) = Finsupp.single (g.comp (aff l)) m := by simp [push]

lemma bd_push (g : C(V, X)) {p : ℕ} (c : TC V (p+1)) : bd p (push g c) = push g (tb p c) := by
  have : (bd p ∘ₗ push g : TC V (p+1) →ₗ[ℤ] Ch p X) = push g ∘ₗ tb p := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, bd_single, tb_single,
      map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext t
    exact congrArg g (aff_map l i.succAbove t)
  exact LinearMap.congr_fun this c

lemma push_tm (g : C(W, X)) (A : C(V, W)) (g' : C(V, X)) (hg : g' = g.comp A)
    (hA : ∀ {p : ℕ} (l : Fin p → V) (t : Dl p), A (aff l t) = aff (A ∘ l) t) {p : ℕ} (c : TC V p) :
    push g (tm A c) = push g' c := by
  have : (push g ∘ₗ tm A : TC V p →ₗ[ℤ] Ch p X) = push g' := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, tm_single]
    congr 1
    ext t
    rw [hg]
    exact congrArg g (hA l t).symm
  exact LinearMap.congr_fun this c

lemma cm_push (g : C(V, X)) (f : C(X, Y)) {p : ℕ} (c : TC V p) :
    cm f (push g c) = push (f.comp g) c := by
  have : (cm f ∘ₗ push g : TC V p →ₗ[ℤ] Ch p Y) = push (f.comp g) := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, cm_single]
    rfl
  exact LinearMap.congr_fun this c

lemma single_eq_push {p : ℕ} (σ : C(Dl p, X)) (m : ℤ) :
    Finsupp.single σ m = push σ (Finsupp.single (idt p) m) := by
  rw [push_single]; congr 1; ext t; exact congrArg σ (aff_idt p t).symm

lemma bd_bd (p : ℕ) (c : Ch (p+2) X) : bd p (bd (p+1) c) = 0 := by
  have : (bd p ∘ₗ bd (p+1) : Ch (p+2) X →ₗ[ℤ] Ch p X) = 0 := by
    ext σ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [single_eq_push, bd_push, bd_push, tb_tb]; simp
  exact LinearMap.congr_fun this c

/-! ### subdivision -/

def bcD (N : ℕ) : ∀ p, (Fin (p+1) → Dl N) → Dl N :=
  fun _ l => aff l stdSimplex.barycenter

lemma aff_bcD {p N : ℕ} (l : Fin p → Dl N) (q : ℕ) (m : Fin (q+1) → Dl p) :
    aff l (bcD p q m) = bcD N q (aff l ∘ m) := aff_aff l m _

def sd (p : ℕ) : Ch p X →ₗ[ℤ] Ch p X :=
  Finsupp.linearCombination ℤ (fun σ => push σ (Sd (bcD p) p (Finsupp.single (idt p) 1)))

def td (p : ℕ) : Ch p X →ₗ[ℤ] Ch (p+1) X :=
  Finsupp.linearCombination ℤ (fun σ => push σ (Td (bcD p) p (Finsupp.single (idt p) 1)))

lemma sd_push {N : ℕ} (g : C(Dl N, X)) {p : ℕ} (c : TC (Dl N) p) :
    sd p (push g c) = push g (Sd (bcD N) p c) := by
  have : (sd p ∘ₗ push g : TC (Dl N) p →ₗ[ℤ] Ch p X) = push g ∘ₗ Sd (bcD N) p := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single]
    simp only [sd, Finsupp.linearCombination_single, one_smul]
    rw [← push_tm g (aff l) _ rfl (fun m t => aff_aff l m t),
      tm_Sd (bcD p) (bcD N) (aff l) (fun q m => aff_bcD l q m), tm_single]
    congr 3
    ext i : 1
    exact aff_vertex l i
  exact LinearMap.congr_fun this c

lemma td_push {N : ℕ} (g : C(Dl N, X)) {p : ℕ} (c : TC (Dl N) p) :
    td p (push g c) = push g (Td (bcD N) p c) := by
  have : (td p ∘ₗ push g : TC (Dl N) p →ₗ[ℤ] Ch (p+1) X) = push g ∘ₗ Td (bcD N) p := by
    ext l : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single]
    simp only [td, Finsupp.linearCombination_single, one_smul]
    rw [← push_tm g (aff l) _ rfl (fun m t => aff_aff l m t),
      tm_Td (bcD p) (bcD N) (aff l) (fun q m => aff_bcD l q m), tm_single]
    congr 3
    ext i : 1
    exact aff_vertex l i
  exact LinearMap.congr_fun this c

lemma bd_sd (p : ℕ) (c : Ch (p+1) X) : bd p (sd (p+1) c) = sd p (bd p c) := by
  have : (bd p ∘ₗ sd (p+1) : Ch (p+1) X →ₗ[ℤ] Ch p X) = sd p ∘ₗ bd p := by
    ext σ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [single_eq_push, sd_push, bd_push, bd_push, tb_Sd, sd_push]
  exact LinearMap.congr_fun this c

lemma bd_td (p : ℕ) (c : Ch (p+1) X) :
    bd (p+1) (td (p+1) c) = c - sd (p+1) c - td p (bd p c) := by
  have : (bd (p+1) ∘ₗ td (p+1) : Ch (p+1) X →ₗ[ℤ] Ch (p+1) X) =
      LinearMap.id - sd (p+1) - td p ∘ₗ bd p := by
    ext σ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [single_eq_push, sd_push, bd_push, td_push, td_push, bd_push, tb_Td, map_sub, map_sub]
  exact LinearMap.congr_fun this c

/-! ### stable families of simplices -/

/-- family of simplices closed under precomposition -/
def Stable (Q : ∀ p, Set (C(Dl p, X))) : Prop :=
  ∀ p q (σ : C(Dl p, X)) (g : C(Dl q, Dl p)), σ ∈ Q p → σ.comp g ∈ Q q

abbrev Sp (Q : ∀ p, Set (C(Dl p, X))) (p : ℕ) : Submodule ℤ (Ch p X) :=
  Finsupp.supported ℤ ℤ (Q p)

lemma map_mem_supported {α : Type} {M : Type} [AddCommGroup M]
    (Q : Set α) (N : Submodule ℤ M) (F : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ a ∈ Q, F (Finsupp.single a 1) ∈ N) (c : α →₀ ℤ) (hc : c ∈ Finsupp.supported ℤ ℤ Q) :
    F c ∈ N := by
  rw [Finsupp.supported_eq_span_single] at hc
  have : Submodule.span ℤ ((fun i => Finsupp.single i (1:ℤ)) '' Q) ≤ N.comap F := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact this hc

lemma push_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p q : ℕ} (σ : C(Dl p, X))
    (hσ : σ ∈ Q p) (c : TC (Dl p) q) : push σ c ∈ Sp Q q := by
  refine map_mem_supported Set.univ _ _ (fun l _ => ?_) c (by simp [Finsupp.mem_supported])
  rw [push_single]
  exact Finsupp.single_mem_supported ℤ 1 (hQ _ _ σ _ hσ)

lemma sd_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p : ℕ} (c : Ch p X) (hc : c ∈ Sp Q p) :
    sd p c ∈ Sp Q p := by
  refine map_mem_supported _ _ _ (fun σ hσ => ?_) c hc
  rw [single_eq_push, sd_push]; exact push_mem Q hQ σ hσ _

lemma td_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p : ℕ} (c : Ch p X) (hc : c ∈ Sp Q p) :
    td p c ∈ Sp Q (p+1) := by
  refine map_mem_supported _ _ _ (fun σ hσ => ?_) c hc
  rw [single_eq_push, td_push]; exact push_mem Q hQ σ hσ _

lemma bd_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p : ℕ} (c : Ch (p+1) X)
    (hc : c ∈ Sp Q (p+1)) : bd p c ∈ Sp Q p := by
  refine map_mem_supported _ _ _ (fun σ hσ => ?_) c hc
  rw [single_eq_push, bd_push]; exact push_mem Q hQ σ hσ _

/-- iterated subdivision and homotopy -/
def sdI (p r : ℕ) : Ch p X →ₗ[ℤ] Ch p X := (sd p) ^ r

def tdI (p : ℕ) : ℕ → (Ch p X →ₗ[ℤ] Ch (p+1) X)
  | 0 => 0
  | r+1 => tdI p r + td p ∘ₗ sdI p r

lemma sdI_succ (p r : ℕ) (c : Ch p X) : sdI p (r+1) c = sd p (sdI p r c) := by
  simp [sdI, pow_succ']

lemma sdI_zero (p : ℕ) (c : Ch p X) : sdI p 0 c = c := by simp [sdI]

lemma bd_sdI (p r : ℕ) (c : Ch (p+1) X) : bd p (sdI (p+1) r c) = sdI p r (bd p c) := by
  induction r with
  | zero => simp [sdI_zero]
  | succ r ih => rw [sdI_succ, sdI_succ, bd_sd, ih]

lemma bd_tdI (p r : ℕ) (c : Ch (p+1) X) :
    bd (p+1) (tdI (p+1) r c) = c - sdI (p+1) r c - tdI p r (bd p c) := by
  induction r with
  | zero => simp [sdI_zero, tdI]
  | succ r ih =>
    simp only [tdI, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    rw [ih, bd_td, sdI_succ, bd_sdI]; abel

lemma sdI_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p : ℕ} (r : ℕ) (c : Ch p X)
    (hc : c ∈ Sp Q p) : sdI p r c ∈ Sp Q p := by
  induction r with
  | zero => simpa [sdI_zero] using hc
  | succ r ih => rw [sdI_succ]; exact sd_mem Q hQ _ ih

lemma tdI_mem (Q : ∀ p, Set (C(Dl p, X))) (hQ : Stable Q) {p : ℕ} (r : ℕ) (c : Ch p X)
    (hc : c ∈ Sp Q p) : tdI p r c ∈ Sp Q (p+1) := by
  induction r with
  | zero => simp [tdI]
  | succ r ih => exact Submodule.add_mem _ ih (td_mem Q hQ _ (sdI_mem Q hQ r c hc))

end

end

end OMAx

namespace OMAx

open Finset AffSp

noncomputable section

lemma dist_aff_le {p N : ℕ} (l : Fin p → Dl N) (x : Dl N) (t : Dl p) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i, dist (l i) x ≤ R) : dist (aff l t) x ≤ R := by
  have h2 : ∀ i k, |l i k - x k| ≤ R := by
    intro i k
    have := (dist_pi_le_iff hR).1 (show dist (l i : Fin N → ℝ) (x : Fin N → ℝ) ≤ R from h i) k
    rwa [Real.dist_eq] at this
  change dist ((aff l t : Dl N) : Fin N → ℝ) (x : Fin N → ℝ) ≤ R
  rw [dist_pi_le_iff hR]
  intro k
  rw [Real.dist_eq]
  change |(∑ i, t i * l i k) - x k| ≤ R
  have : (∑ i, t i * l i k) - x k = ∑ i, t i * (l i k - x k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  rw [this]
  calc |∑ i, t i * (l i k - x k)| ≤ ∑ i, |t i * (l i k - x k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t i * R := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le t i)]
        exact mul_le_mul_of_nonneg_left (h2 i k) (stdSimplex.zero_le t i)
    _ = R := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

lemma dist_bary_le {p N : ℕ} (l : Fin (p+1) → Dl N) (j : Fin (p+1)) (R : ℝ)
    (h : ∀ i j, dist (l i) (l j) ≤ R) :
    dist (l j) (bcD N p l) ≤ (p / (p+1) : ℝ) * R := by
  have hR : 0 ≤ R := le_trans dist_nonneg (h j j)
  have hR' : 0 ≤ (p / (p+1) : ℝ) * R := by positivity
  have h2 : ∀ i j k, |l i k - l j k| ≤ R := by
    intro i j k
    have := (dist_pi_le_iff hR).1 (show dist (l i : Fin N → ℝ) (l j : Fin N → ℝ) ≤ R from h i j) k
    rwa [Real.dist_eq] at this
  change dist (l j : Fin N → ℝ) ((bcD N p l : Dl N) : Fin N → ℝ) ≤ _
  rw [dist_pi_le_iff hR']
  intro k
  rw [Real.dist_eq]
  change |l j k - (∑ i, (Fintype.card (Fin (p+1)) : ℝ)⁻¹ * l i k)| ≤ _
  have hp : ((p:ℝ)+1) ≠ 0 := by positivity
  have : l j k - (∑ i, (Fintype.card (Fin (p+1)) : ℝ)⁻¹ * l i k) =
      ∑ i ∈ Finset.univ.erase j, ((p:ℝ)+1)⁻¹ * (l j k - l i k) := by
    rw [Finset.sum_erase _ (by simp)]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [this]
  calc |∑ i ∈ Finset.univ.erase j, ((p:ℝ)+1)⁻¹ * (l j k - l i k)|
      ≤ ∑ i ∈ Finset.univ.erase j, |((p:ℝ)+1)⁻¹ * (l j k - l i k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.univ.erase j, ((p:ℝ)+1)⁻¹ * R := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h2 j i k) (by positivity)
    _ = (p / (p+1) : ℝ) * R := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp; ring

/-- tuples with pairwise distances at most R -/
def Close (N p : ℕ) (R : ℝ) : Set (Fin p → Dl N) := {l | ∀ i j, dist (l i) (l j) ≤ R}

lemma supp_tb {V : Type} {p : ℕ} (l : Fin (p+1) → V) (m : Fin p → V)
    (hm : m ∈ (tb p (Finsupp.single l 1)).support) : ∃ i : Fin (p+1), m = l ∘ i.succAbove := by
  classical
  rw [tb_single] at hm
  have := Finsupp.support_finsetSum hm
  simp only [Finset.mem_biUnion] at this
  obtain ⟨i, _, hi⟩ := this
  refine ⟨i, ?_⟩
  have := Finsupp.support_smul hi
  have := Finsupp.support_single_subset this
  simpa using this

lemma supp_lin {α β : Type} (F : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) (c : α →₀ ℤ) (b : β)
    (hb : b ∈ (F c).support) : ∃ a ∈ c.support, b ∈ (F (Finsupp.single a 1)).support := by
  by_contra hcon
  push Not at hcon
  have : F c ∈ Finsupp.supported ℤ ℤ ({b}ᶜ : Set β) := by
    refine map_mem_supported (c.support : Set α) _ F (fun a ha => ?_) c
      (by rw [Finsupp.mem_supported])
    rw [Finsupp.mem_supported]
    intro x hx hxb
    rw [Set.mem_singleton_iff] at hxb
    subst hxb
    exact hcon a ha hx
  rw [Finsupp.mem_supported] at this
  exact this hb rfl

lemma mesh (N p : ℕ) (hp : p ≤ N + 1) (l : Fin p → Dl N) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i j, dist (l i) (l j) ≤ R) (m : Fin p → Dl N)
    (hm : m ∈ (Sd (bcD N) p (Finsupp.single l 1)).support) :
    (∀ i, ∃ t, m i = aff l t) ∧ ∀ i j, dist (m i) (m j) ≤ (N / (N+1) : ℝ) * R := by
  induction p with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ p ih =>
    rw [Sd_single] at hm
    obtain ⟨m', hm', hmm⟩ := supp_lin (cn (bcD N p l)) _ m hm
    rw [cn_single] at hmm
    have hmm := Finsupp.support_single_subset hmm
    rw [Finset.mem_singleton] at hmm
    obtain ⟨l', hl', hm''⟩ := supp_lin (Sd (bcD N) p) _ m' hm'
    obtain ⟨i, rfl⟩ := supp_tb l l' hl'
    obtain ⟨h1, h2⟩ := ih (by omega) (l ∘ i.succAbove) (fun a b => h _ _) m' hm''
    have h3 : ∀ a, ∃ t, m' a = aff l t := fun a => by
      obtain ⟨t, ht⟩ := h1 a
      exact ⟨stdSimplex.map i.succAbove t, by rw [ht, aff_map]⟩
    have hratio : (p / (p+1) : ℝ) * R ≤ (N / (N+1) : ℝ) * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR
      have : (p:ℝ) ≤ N := by exact_mod_cast (by omega : p ≤ N)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hR' : 0 ≤ (N / (N+1) : ℝ) * R := by positivity
    have h4 : ∀ a, dist (m' a) (bcD N p l) ≤ (N / (N+1) : ℝ) * R := fun a => by
      obtain ⟨t, ht⟩ := h3 a
      rw [ht]
      exact dist_aff_le l _ t _ hR' fun i => (dist_bary_le l i R h).trans hratio
    subst hmm
    refine ⟨fun a => ?_, fun a b => ?_⟩
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact ⟨stdSimplex.barycenter, rfl⟩
      · simpa using h3 a
    · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simpa using hR'
      · simpa [dist_comm] using h4 b
      · simpa using h4 a
      · simpa using h2 a b

lemma mesh_iter (N p : ℕ) (hp : p ≤ N + 1) (R : ℝ) (hR : 0 ≤ R) (r : ℕ)
    (c : TC (Dl N) p) (hc : c ∈ Finsupp.supported ℤ ℤ (Close N p R)) :
    ((Sd (bcD N) p) ^ r) c ∈ Finsupp.supported ℤ ℤ (Close N p ((N / (N+1) : ℝ) ^ r * R)) := by
  induction r with
  | zero => simpa using hc
  | succ r ih =>
    rw [show (Sd (bcD N) p ^ (r+1)) = Sd (bcD N) p * Sd (bcD N) p ^ r from pow_succ' _ _,
      Module.End.mul_apply]
    refine map_mem_supported _ _ _ (fun l hl => ?_) _ ih
    rw [Finsupp.mem_supported]
    intro m hm
    have := (mesh N p hp l _ (by positivity) hl m hm).2
    intro i j
    refine (this i j).trans (le_of_eq ?_)
    rw [pow_succ]; ring

section
variable {X : Type} [TopologicalSpace X]

lemma sdI_push {N : ℕ} (g : C(Dl N, X)) {p : ℕ} (r : ℕ) (c : TC (Dl N) p) :
    sdI p r (push g c) = push g ((Sd (bcD N) p ^ r) c) := by
  induction r with
  | zero => simp [sdI_zero]
  | succ r ih => rw [sdI_succ, ih, sd_push, pow_succ', Module.End.mul_apply]

variable {ι : Type}

/-- simplices contained in a member of the family -/
def Sm (U : ι → Set X) : ∀ p, Set (C(Dl p, X)) := fun _ => {σ | ∃ s, ∀ t, σ t ∈ U s}

/-- simplices contained in P -/
def InP (P : Set X) : ∀ p, Set (C(Dl p, X)) := fun _ => {σ | ∀ t, σ t ∈ P}

lemma stable_Sm (U : ι → Set X) : Stable (Sm U) := by
  rintro p q σ g ⟨s, hs⟩; exact ⟨s, fun t => hs _⟩

lemma stable_InP (P : Set X) : Stable (InP P) := fun _ _ _ _ h _ => h _

variable (U : ι → Set X) (hU : ∀ s, IsOpen (U s)) (hc : ∀ x, ∃ s, x ∈ U s)
include hU hc

lemma small_single {p : ℕ} (σ : C(Dl (p+1), X)) :
    ∃ r0, ∀ r ≥ r0, sdI (p+1) r (Finsupp.single σ 1) ∈ Sp (Sm U) (p+1) := by
  obtain ⟨ε, hε, hL⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Dl (p+1))))
    (c := fun s => σ ⁻¹' (U s)) isCompact_univ (fun s => (hU s).preimage σ.continuous)
    (fun x _ => by obtain ⟨s, hs⟩ := hc (σ x); exact Set.mem_iUnion.2 ⟨s, hs⟩)
  have h1 : Filter.Tendsto (fun r : ℕ => (((p+1 : ℕ):ℝ) / (((p+1 : ℕ):ℝ)+1)) ^ r * 1)
      Filter.atTop (nhds (0 * 1)) := by
    refine Filter.Tendsto.mul_const _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_)
    rw [div_lt_one (by positivity)]; linarith
  rw [zero_mul] at h1
  obtain ⟨r0, hr0⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨r0, fun r hr => ?_⟩
  rw [single_eq_push, sdI_push]
  have h2 := mesh_iter (p+1) (p+1) (by omega) 1 zero_le_one r (Finsupp.single (idt (p+1)) 1) (by
    refine Finsupp.single_mem_supported ℤ 1 (fun i j => ?_)
    exact (Metric.dist_le_diam_of_mem (bounded_stdSimplex _) (idt (p+1) i).2 (idt (p+1) j).2).trans
      diam_stdSimplex_le)
  refine map_mem_supported _ _ _ (fun l hl => ?_) _ h2
  rw [push_single]
  refine Finsupp.single_mem_supported ℤ 1 ?_
  obtain ⟨s, hs⟩ := hL (l 0) (Set.mem_univ _)
  refine ⟨s, fun t => ?_⟩
  refine hs (Metric.mem_ball.2 ?_)
  refine lt_of_le_of_lt (dist_aff_le l (l 0) t _ (by positivity) fun i => hl i 0) (hr0 r hr)

lemma small_chain {p : ℕ} (c : Ch (p+1) X) :
    ∃ r0, ∀ r ≥ r0, sdI (p+1) r c ∈ Sp (Sm U) (p+1) := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, fun r _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨r1, h1⟩ := hf
    obtain ⟨r2, h2⟩ := hg
    refine ⟨max r1 r2, fun r hr => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (h1 r (le_trans (le_max_left _ _) hr))
      (h2 r (le_trans (le_max_right _ _) hr))
  | single σ m =>
    obtain ⟨r1, h1⟩ := small_single U hU hc σ
    refine ⟨r1, fun r hr => ?_⟩
    have : Finsupp.single σ m = m • Finsupp.single σ (1:ℤ) := by simp
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (h1 r hr)

theorem small_bd (P : Set X) {p : ℕ} (w : Ch (p+2) X) (z : Ch (p+1) X)
    (hz : z ∈ Sp (Sm U) (p+1)) (h : bd (p+1) w - z ∈ Sp (InP P) (p+1))
    (hz' : bd p z ∈ Sp (InP P) p) :
    ∃ w' ∈ Sp (Sm U) (p+2), bd (p+1) w' - z ∈ Sp (InP P) (p+1) := by
  obtain ⟨r, hr⟩ := small_chain U hU hc w
  refine ⟨sdI (p+2) r w + tdI (p+1) r z, Submodule.add_mem _ (hr r le_rfl)
    (tdI_mem _ (stable_Sm U) r z hz), ?_⟩
  have h1 := sdI_mem _ (stable_InP P) r _ h
  have h2 := tdI_mem _ (stable_InP P) r _ hz'
  have : bd (p+1) (sdI (p+2) r w + tdI (p+1) r z) - z =
      sdI (p+1) r (bd (p+1) w - z) - tdI p r (bd p z) := by
    rw [map_add, bd_sdI, bd_tdI, map_sub]; abel
  rw [this]
  exact Submodule.sub_mem _ h1 h2

theorem small_cycle {p : ℕ} (z : Ch (p+1) X) (hz : bd p z = 0) :
    ∃ z' ∈ Sp (Sm U) (p+1), bd p z' = 0 ∧ ∃ t, z = z' + bd (p+1) t := by
  obtain ⟨r, hr⟩ := small_chain U hU hc z
  refine ⟨sdI (p+1) r z, hr r le_rfl, by rw [bd_sdI, hz, map_zero], tdI (p+1) r z, ?_⟩
  rw [bd_tdI, hz, map_zero]; abel

end

end

end OMAx

namespace OMAx

noncomputable section

theorem chase {A B : ℕ → ℕ → Type} [∀ p q, AddCommGroup (A p q)] [∀ p q, AddCommGroup (B p q)]
    (δA : ∀ p q, A (p+1) q →ₗ[ℤ] A p q) (dA : ∀ p q, A p (q+1) →ₗ[ℤ] A p q)
    (hA : ∀ p q, A p q →ₗ[ℤ] A (p+1) q)
    (δB : ∀ p q, B (p+1) q →ₗ[ℤ] B p q) (dB : ∀ p q, B p (q+1) →ₗ[ℤ] B p q)
    (hB : ∀ p q, B p q →ₗ[ℤ] B (p+1) q)
    (F : ∀ p q, A p q →ₗ[ℤ] B p q)
    (GA : ∀ p q, Submodule ℤ (A p q)) (GB : ∀ p q, Submodule ℤ (B p q))
    (ddA : ∀ p q c, dA p q (dA p (q+1) c) = 0)
    (dδA : ∀ p q c, dA p q (δA p (q+1) c) = δA p q (dA (p+1) q c))
    (δδA : ∀ p q c, δA p q (δA (p+1) q c) = 0)
    (δhA : ∀ p q c, δA (p+1) q (hA (p+1) q c) = c - hA p q (δA p q c))
    (ddB : ∀ p q c, dB p q (dB p (q+1) c) = 0)
    (dδB : ∀ p q c, dB p q (δB p (q+1) c) = δB p q (dB (p+1) q c))
    (δhB : ∀ p q c, δB (p+1) q (hB (p+1) q c) = c - hB p q (δB p q c))
    (Fδ : ∀ p q c, F p q (δA p q c) = δB p q (F (p+1) q c))
    (Fd : ∀ p q c, F p q (dA p q c) = dB p q (F p (q+1) c))
    (GδA : ∀ p q, ∀ c ∈ GA (p+1) q, δA p q c ∈ GA p q)
    (GdA : ∀ p q, ∀ c ∈ GA p (q+1), dA p q c ∈ GA p q)
    (GhA : ∀ p q, ∀ c ∈ GA p q, hA p q c ∈ GA (p+1) q)
    (GdB : ∀ p q, ∀ c ∈ GB p (q+1), dB p q c ∈ GB p q)
    (GhB : ∀ p q, ∀ c ∈ GB p q, hB p q c ∈ GB (p+1) q)
    (GF : ∀ p q, ∀ c ∈ GA p q, F p q c ∈ GB p q)
    (col : ∀ p q, ∀ y ∈ GA (p+1) (q+2), dA (p+1) (q+1) y = 0 →
      ∃ u ∈ GA (p+1) (q+3), dA (p+1) (q+2) u = y)
    (base : ∀ p, ∀ y ∈ GA (p+1) 1, ∀ w ∈ GB (p+1) 2, ∀ w' ∈ GB (p+2) 1,
      δB (p+1) 1 w' = F (p+1) 1 y - dB (p+1) 1 w →
      ∃ u ∈ GA (p+1) 2, ∃ u' ∈ GA (p+2) 1, y = dA (p+1) 1 u + δA (p+1) 1 u') :
    ∀ q p, ∀ y ∈ GA (p+1) (q+1), ∀ w ∈ GB (p+1) (q+2),
      δA p q (dA (p+1) q y) = 0 → δB p (q+1) (F (p+1) (q+1) y - dB (p+1) (q+1) w) = 0 →
      ∃ u ∈ GA (p+1) (q+2), ∃ u' ∈ GA (p+2) (q+1), y = dA (p+1) (q+1) u + δA (p+1) (q+1) u' := by
  intro q
  induction q with
  | zero =>
    intro p y hy w hw h1 h2
    refine base p y hy w hw (hB (p+1) 1 (F (p+1) 1 y - dB (p+1) 1 w))
      (GhB _ _ _ (Submodule.sub_mem _ (GF _ _ _ hy) (GdB _ _ _ hw))) ?_
    rw [δhB, h2, map_zero, sub_zero]
  | succ q ih =>
    intro p y hy w hw h1 h2
    have e1 : δA (p+1) (q+1) (hA (p+1) (q+1) (dA (p+1) (q+1) y)) = dA (p+1) (q+1) y := by
      rw [δhA, h1, map_zero, sub_zero]
    have e2 : δB (p+1) (q+2) (hB (p+1) (q+2) (F (p+1) (q+2) y - dB (p+1) (q+2) w))
        = F (p+1) (q+2) y - dB (p+1) (q+2) w := by
      rw [δhB, h2, map_zero, sub_zero]
    obtain ⟨u, hu, u', hu', hyu⟩ := ih (p+1) (hA (p+1) (q+1) (dA (p+1) (q+1) y))
      (GhA _ _ _ (GdA _ _ _ hy)) (hB (p+1) (q+2) (F (p+1) (q+2) y - dB (p+1) (q+2) w))
      (GhB _ _ _ (Submodule.sub_mem _ (GF _ _ _ hy) (GdB _ _ _ hw)))
      (by rw [← dδA, e1, ddA])
      (by rw [map_sub, ← Fδ, e1, ← dδB, e2, map_sub, ddB, Fd, sub_zero, sub_self])
    obtain ⟨v, hv, hv'⟩ := col p q (y - δA (p+1) (q+2) u) (Submodule.sub_mem _ hy (GδA _ _ _ hu))
      (by
        have e3 : dA (p+2) (q+1) u = hA (p+1) (q+1) (dA (p+1) (q+1) y) - δA (p+2) (q+1) u' := by
          rw [hyu]; abel
        rw [map_sub, dδA, e3, map_sub, e1, δδA, sub_zero, sub_self])
    exact ⟨v, hv, u, hu, by rw [hv']; abel⟩

theorem chase_final {A B : ℕ → ℕ → Type} [∀ p q, AddCommGroup (A p q)] [∀ p q, AddCommGroup (B p q)]
    (δA : ∀ p q, A (p+1) q →ₗ[ℤ] A p q) (dA : ∀ p q, A p (q+1) →ₗ[ℤ] A p q)
    (hA : ∀ p q, A p q →ₗ[ℤ] A (p+1) q)
    (δB : ∀ p q, B (p+1) q →ₗ[ℤ] B p q) (dB : ∀ p q, B p (q+1) →ₗ[ℤ] B p q)
    (hB : ∀ p q, B p q →ₗ[ℤ] B (p+1) q)
    (F : ∀ p q, A p q →ₗ[ℤ] B p q)
    (GA : ∀ p q, Submodule ℤ (A p q)) (GB : ∀ p q, Submodule ℤ (B p q))
    (ddA : ∀ p q c, dA p q (dA p (q+1) c) = 0)
    (dδA : ∀ p q c, dA p q (δA p (q+1) c) = δA p q (dA (p+1) q c))
    (δδA : ∀ p q c, δA p q (δA (p+1) q c) = 0)
    (δhA : ∀ p q c, δA (p+1) q (hA (p+1) q c) = c - hA p q (δA p q c))
    (δhA0 : ∀ q c, δA 0 q (hA 0 q c) = c)
    (ddB : ∀ p q c, dB p q (dB p (q+1) c) = 0)
    (dδB : ∀ p q c, dB p q (δB p (q+1) c) = δB p q (dB (p+1) q c))
    (δhB : ∀ p q c, δB (p+1) q (hB (p+1) q c) = c - hB p q (δB p q c))
    (δhB0 : ∀ q c, δB 0 q (hB 0 q c) = c)
    (Fδ : ∀ p q c, F p q (δA p q c) = δB p q (F (p+1) q c))
    (Fd : ∀ p q c, F p q (dA p q c) = dB p q (F p (q+1) c))
    (GδA : ∀ p q, ∀ c ∈ GA (p+1) q, δA p q c ∈ GA p q)
    (GdA : ∀ p q, ∀ c ∈ GA p (q+1), dA p q c ∈ GA p q)
    (GhA : ∀ p q, ∀ c ∈ GA p q, hA p q c ∈ GA (p+1) q)
    (GdB : ∀ p q, ∀ c ∈ GB p (q+1), dB p q c ∈ GB p q)
    (GhB : ∀ p q, ∀ c ∈ GB p q, hB p q c ∈ GB (p+1) q)
    (GF : ∀ p q, ∀ c ∈ GA p q, F p q c ∈ GB p q)
    (col : ∀ p q, ∀ y ∈ GA (p+1) (q+2), dA (p+1) (q+1) y = 0 →
      ∃ u ∈ GA (p+1) (q+3), dA (p+1) (q+2) u = y)
    (base : ∀ p, ∀ y ∈ GA (p+1) 1, ∀ w ∈ GB (p+1) 2, ∀ w' ∈ GB (p+2) 1,
      δB (p+1) 1 w' = F (p+1) 1 y - dB (p+1) 1 w →
      ∃ u ∈ GA (p+1) 2, ∃ u' ∈ GA (p+2) 1, y = dA (p+1) 1 u + δA (p+1) 1 u')
    (q : ℕ) (z : A 0 (q+1)) (hz : z ∈ GA 0 (q+1)) (h0 : dA 0 q z = 0)
    (w : B 0 (q+2)) (hw : w ∈ GB 0 (q+2)) (hzw : F 0 (q+1) z = dB 0 (q+1) w) :
    ∃ u, z = dA 0 (q+1) u := by
  obtain ⟨u, _, u', _, h⟩ := chase δA dA hA δB dB hB F GA GB ddA dδA δδA δhA ddB dδB δhB Fδ Fd GδA GdA
    GhA GdB GhB GF col base q 0 (hA 0 (q+1) z) (GhA _ _ _ hz) (hB 0 (q+2) w) (GhB _ _ _ hw)
    (by rw [← dδA, δhA0, h0])
    (by rw [map_sub, ← Fδ, δhA0, ← dδB, δhB0, hzw, sub_self])
  refine ⟨δA 0 (q+2) u, ?_⟩
  rw [dδA, ← δhA0 (q+1) z, h, map_add, δδA, add_zero]

end

end OMAx

namespace OMAx

open unitInterval

noncomputable section

lemma dl_apply_eq {p : ℕ} {t t' : Dl p} (h : ∀ i, t i = t' i) : t = t' :=
  Subtype.ext (funext h)

lemma cont_dl {T : Type} [TopologicalSpace T] {p : ℕ} (f : T → Dl p)
    (h : ∀ i, Continuous fun x => f x i) : Continuous f :=
  Continuous.subtype_mk (continuous_pi h) _

lemma cont_dl_coord {p : ℕ} (i : Fin p) : Continuous fun t : Dl p => t i :=
  (continuous_apply i).comp continuous_subtype_val

/-- join with a new vertex -/
def conePt (q : ℕ) : C(Dl q × I, Dl (q+1)) where
  toFun x := ⟨Fin.cons (x.2:ℝ) (fun i => (1 - (x.2:ℝ)) * x.1 i), by
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact x.2.2.1
      · exact mul_nonneg (sub_nonneg.2 x.2.2.2) (x.1.2.1 i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, stdSimplex.sum_eq_one]; ring⟩
  continuous_toFun := by
    refine cont_dl _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_subtype_val.comp continuous_snd
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((cont_dl_coord i).comp continuous_fst)

lemma conePt_zero {q : ℕ} (t : Dl q) (θ : I) : conePt q (t, θ) 0 = θ := rfl
lemma conePt_succ {q : ℕ} (t : Dl q) (θ : I) (i : Fin q) :
    conePt q (t, θ) i.succ = (1 - (θ:ℝ)) * t i := rfl

lemma conePt_surj (m : ℕ) : Function.Surjective (conePt (m+1)) := by
  intro u
  have hs : u 0 + ∑ i : Fin (m+1), u i.succ = 1 := by
    rw [← Fin.sum_univ_succ (fun i => u i)]; exact stdSimplex.sum_eq_one u
  have h01 : u 0 ≤ 1 := by
    have : 0 ≤ ∑ i : Fin (m+1), u i.succ := Finset.sum_nonneg fun i _ => u.2.1 _
    linarith
  by_cases h : u 0 = 1
  · refine ⟨(idt (m+1) 0, 1), dl_apply_eq fun i => ?_⟩
    have h0 : ∑ i : Fin (m+1), u i.succ = 0 := by linarith
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [conePt_zero, h]; rfl
    · have h2 : u i.succ = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => u.2.1 _)).1 h0 i
        (Finset.mem_univ _)
      rw [conePt_succ, h2]
      simp
  · have hpos : 0 < 1 - u 0 := by
      rcases lt_or_eq_of_le h01 with h' | h'
      · linarith
      · exact absurd h' h
    refine ⟨(⟨fun i => u i.succ / (1 - u 0), fun i => div_nonneg (u.2.1 _) hpos.le, ?_⟩,
      ⟨u 0, u.2.1 0, h01⟩), dl_apply_eq fun i => ?_⟩
    · rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']; linarith
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · rw [conePt_succ]
        exact mul_div_cancel₀ _ hpos.ne'

lemma conePt_quot (m : ℕ) : Topology.IsQuotientMap (conePt (m+1)) :=
  Topology.IsQuotientMap.of_surjective_continuous (conePt_surj m) (conePt (m+1)).continuous

variable {X : Type} [TopologicalSpace X]

lemma cone_factors {m : ℕ} (G : C(Dl (m+1) × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1)) :
    Function.FactorsThrough G (conePt (m+1)) := by
  rintro ⟨t, θ⟩ ⟨t', θ'⟩ h
  have h0 : θ = θ' := Subtype.ext (by
    have := congrArg (fun u : Dl (m+2) => u 0) h
    simpa [conePt_zero] using this)
  subst h0
  by_cases h1 : θ = 1
  · subst h1; exact hG t t'
  · have : (1 - (θ:ℝ)) ≠ 0 := fun h' => h1 (Subtype.ext (by
      change (θ:ℝ) = 1; linarith))
    congr 2
    refine dl_apply_eq fun i => ?_
    have := congrArg (fun u : Dl (m+2) => u i.succ) h
    simp only [conePt_succ] at this
    exact mul_left_cancel₀ (by assumption) this

def coneS {m : ℕ} (G : C(Dl (m+1) × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1)) : C(Dl (m+2), X) :=
  (conePt_quot m).lift G (cone_factors G hG)

lemma coneS_pt {m : ℕ} (G : C(Dl (m+1) × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1))
    (t : Dl (m+1)) (θ : I) : coneS G hG (conePt (m+1) (t, θ)) = G (t, θ) :=
  ContinuousMap.congr_fun ((conePt_quot m).lift_comp G (cone_factors G hG)) (t, θ)

lemma sum_ite_inj {p q : ℕ} (f : Fin p → Fin q) (hf : Function.Injective f) (t : Dl p) (i : Fin p) :
    (stdSimplex.map f t) (f i) = t i := by
  have := sum_map f t (fun j => if j = f i then 1 else 0)
  simpa [hf.eq_iff] using this

lemma map_not_range {p q : ℕ} (f : Fin p → Fin q) (t : Dl p) (j : Fin q) (hj : ∀ i, f i ≠ j) :
    (stdSimplex.map f t) j = 0 := by
  have := sum_map f t (fun k => if k = j then 1 else 0)
  simpa [hj] using this

lemma fc_succAbove {p : ℕ} (i : Fin (p+1)) (t : Dl p) (j : Fin p) :
    fc i t (i.succAbove j) = t j := sum_ite_inj _ Fin.succAbove_right_injective t j

lemma fc_self {p : ℕ} (i : Fin (p+1)) (t : Dl p) : fc i t i = 0 :=
  map_not_range _ t i fun j => Fin.succAbove_ne i j

lemma fc_zero_eq {q : ℕ} (t : Dl q) : fc 0 t = conePt q (t, 0) := by
  refine dl_apply_eq fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [fc_self]; rfl
  · rw [conePt_succ]
    have := fc_succAbove 0 t i
    rw [Fin.succAbove_zero] at this
    rw [this]; simp

lemma fc_succ_conePt {q : ℕ} (i : Fin (q+1)) (t : Dl q) (θ : I) :
    fc i.succ (conePt q (t, θ)) = conePt (q+1) (fc i t, θ) := by
  refine dl_apply_eq fun j => ?_
  by_cases hj : j = i.succ
  · subst hj
    rw [fc_self, conePt_succ, fc_self, mul_zero]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [fc_succAbove]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Fin.succ_succAbove_zero]; rfl
    · rw [Fin.succ_succAbove_succ, conePt_succ, conePt_succ, fc_succAbove]

lemma coneS_fc_zero {m : ℕ} (G : C(Dl (m+1) × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1))
    (t : Dl (m+1)) : coneS G hG (fc 0 t) = G (t, 0) := by
  rw [fc_zero_eq, coneS_pt]

lemma coneS_fc_succ {m : ℕ} (G : C(Dl (m+2) × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1))
    (G' : C(Dl (m+1) × I, X)) (hG' : ∀ t t', G' (t, 1) = G' (t', 1)) (i : Fin (m+2))
    (h : ∀ t θ, G' (t, θ) = G (fc i t, θ)) (u : Dl (m+2)) :
    coneS G hG (fc i.succ u) = coneS G' hG' u := by
  obtain ⟨⟨t, θ⟩, rfl⟩ := conePt_surj m u
  rw [fc_succ_conePt, coneS_pt, coneS_pt, h]

lemma dl_one_eq (t t' : Dl 1) : t = t' := by
  refine dl_apply_eq fun i => ?_
  have h1 := stdSimplex.sum_eq_one t
  have h2 := stdSimplex.sum_eq_one t'
  rw [Fin.sum_univ_one] at h1 h2
  rw [Subsingleton.elim i 0, h1, h2]

lemma coneS_fc_one (G : C(Dl 1 × I, X)) (hG : ∀ t t', G (t, 1) = G (t', 1))
    (t t' : Dl 1) : coneS G hG (fc 1 t) = G (t', 1) := by
  have : fc 1 t = conePt 1 (t', 1) := by
    refine dl_apply_eq fun j => ?_
    have h0 : fc 1 t (0 : Fin 2) = 1 := by
      have := fc_succAbove (1 : Fin 2) t 0
      have h1 := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_one] at h1
      rw [h1] at this
      exact this
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [h0]; rfl
    · rw [conePt_succ, Subsingleton.elim k 0]
      have := fc_self (1 : Fin 2) t
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, this]; simp
  rw [this, coneS_pt]

instance dl_preconn (p : ℕ) : PreconnectedSpace (Dl p) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin p)).isPreconnected

end

end OMAx

namespace OMAx

open unitInterval

noncomputable section

variable {Ω : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev DA (Ω X : Type) [TopologicalSpace X] (p q : ℕ) := ((Fin p → Ω) × C(Dl q, X)) →₀ ℤ

def iL {q : ℕ} (τ : C(Dl q, X)) {p : ℕ} : TC Ω p →ₗ[ℤ] DA Ω X p q :=
  Finsupp.lmapDomain ℤ ℤ (fun s => (s, τ))

def iR {p : ℕ} (s : Fin p → Ω) {q : ℕ} : Ch q X →ₗ[ℤ] DA Ω X p q :=
  Finsupp.lmapDomain ℤ ℤ (fun τ => (s, τ))

lemma iL_single {q : ℕ} (τ : C(Dl q, X)) {p : ℕ} (s : Fin p → Ω) (m : ℤ) :
    iL τ (Finsupp.single s m) = Finsupp.single (s, τ) m := by simp [iL]

lemma iR_single {p : ℕ} (s : Fin p → Ω) {q : ℕ} (τ : C(Dl q, X)) (m : ℤ) :
    iR s (Finsupp.single τ m) = Finsupp.single (s, τ) m := by simp [iR]

def dlt (p q : ℕ) : DA Ω X (p+1) q →ₗ[ℤ] DA Ω X p q :=
  Finsupp.linearCombination ℤ (fun x => iL x.2 (tb p (Finsupp.single x.1 1)))

def ddl (p q : ℕ) : DA Ω X p (q+1) →ₗ[ℤ] DA Ω X p q :=
  Finsupp.linearCombination ℤ (fun x => iR x.1 (bd q (Finsupp.single x.2 1)))

def hh (c : ∀ q, C(Dl q, X) → Ω) (p q : ℕ) : DA Ω X p q →ₗ[ℤ] DA Ω X (p+1) q :=
  Finsupp.linearCombination ℤ (fun x => iL x.2 (cn (c q x.2) (Finsupp.single x.1 1)))

def FF (f : C(X, Y)) (p q : ℕ) : DA Ω X p q →ₗ[ℤ] DA Ω Y p q :=
  Finsupp.lmapDomain ℤ ℤ (fun x => (x.1, f.comp x.2))

lemma dlt_iL (p : ℕ) {q : ℕ} (τ : C(Dl q, X)) (c : TC Ω (p+1)) :
    dlt p q (iL τ c) = iL τ (tb p c) := by
  have : (dlt p q ∘ₗ iL τ : TC Ω (p+1) →ₗ[ℤ] DA Ω X p q) = iL τ ∘ₗ tb p := by
    ext s : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iL_single, dlt,
      Finsupp.linearCombination_single, one_smul]
  exact LinearMap.congr_fun this c

lemma hh_iL (cc : ∀ q, C(Dl q, X) → Ω) (p : ℕ) {q : ℕ} (τ : C(Dl q, X)) (c : TC Ω p) :
    hh cc p q (iL τ c) = iL τ (cn (cc q τ) c) := by
  have : (hh cc p q ∘ₗ iL τ : TC Ω p →ₗ[ℤ] DA Ω X (p+1) q) = iL τ ∘ₗ cn (cc q τ) := by
    ext s : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iL_single, hh,
      Finsupp.linearCombination_single, one_smul]
  exact LinearMap.congr_fun this c

lemma ddl_iR {p : ℕ} (s : Fin p → Ω) (q : ℕ) (c : Ch (q+1) X) :
    ddl p q (iR s c) = iR s (bd q c) := by
  have : (ddl p q ∘ₗ iR s : Ch (q+1) X →ₗ[ℤ] DA Ω X p q) = iR s ∘ₗ bd q := by
    ext τ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iR_single, ddl,
      Finsupp.linearCombination_single, one_smul]
  exact LinearMap.congr_fun this c

lemma FF_single (f : C(X, Y)) {p q : ℕ} (s : Fin p → Ω) (τ : C(Dl q, X)) (m : ℤ) :
    FF f p q (Finsupp.single (s, τ) m) = Finsupp.single (s, f.comp τ) m := by simp [FF]

lemma FF_iL (f : C(X, Y)) {p q : ℕ} (τ : C(Dl q, X)) (c : TC Ω p) :
    FF f p q (iL τ c) = iL (f.comp τ) c := by
  have : (FF f p q ∘ₗ iL τ : TC Ω p →ₗ[ℤ] DA Ω Y p q) = iL (f.comp τ) := by
    ext s : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iL_single, FF_single]
  exact LinearMap.congr_fun this c

lemma FF_iR (f : C(X, Y)) {p q : ℕ} (s : Fin p → Ω) (c : Ch q X) :
    FF f p q (iR s c) = iR s (cm f c) := by
  have : (FF f p q ∘ₗ iR s : Ch q X →ₗ[ℤ] DA Ω Y p q) = iR s ∘ₗ cm f := by
    ext s : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iR_single, FF_single, cm_single]
  exact LinearMap.congr_fun this c

lemma da_ext {p q : ℕ} {M : Type} [AddCommGroup M] {F G : DA Ω X p q →ₗ[ℤ] M}
    (h : ∀ s τ, F (Finsupp.single (s, τ) 1) = G (Finsupp.single (s, τ) 1)) (c : DA Ω X p q) :
    F c = G c := by
  have : F = G := by
    ext x : 2
    exact h x.1 x.2
  rw [this]

lemma ddl_ddl (p q : ℕ) (c : DA Ω X p (q+2)) : ddl p q (ddl p (q+1) c) = 0 :=
  da_ext (F := ddl p q ∘ₗ ddl p (q+1)) (G := 0) (fun s τ => by
    rw [LinearMap.comp_apply, ← iR_single, ddl_iR, ddl_iR, bd_bd]; simp) c

lemma dlt_dlt (p q : ℕ) (c : DA Ω X (p+2) q) : dlt p q (dlt (p+1) q c) = 0 :=
  da_ext (F := dlt p q ∘ₗ dlt (p+1) q) (G := 0) (fun s τ => by
    rw [LinearMap.comp_apply, ← iL_single, dlt_iL, dlt_iL, tb_tb]; simp) c

lemma ddl_dlt (p q : ℕ) (c : DA Ω X (p+1) (q+1)) :
    ddl p q (dlt p (q+1) c) = dlt p q (ddl (p+1) q c) :=
  da_ext (F := ddl p q ∘ₗ dlt p (q+1)) (G := dlt p q ∘ₗ ddl (p+1) q) (fun s τ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← iL_single, dlt_iL, iL_single, ← iR_single,
      ddl_iR, tb_single, bd_single]
    simp only [map_sum, map_zsmul, iL_single, iR_single]
    simp only [← iL_single (Ω := Ω) (X := X) (p := p+1), dlt_iL]
    simp only [iL_single, ← iR_single (Ω := Ω) (X := X) (q := q+1), ddl_iR, tb_single, bd_single]
    simp only [map_sum, map_zsmul, iL_single, iR_single, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]) c

lemma dlt_hh (cc : ∀ q, C(Dl q, X) → Ω) (p q : ℕ) (c : DA Ω X (p+1) q) :
    dlt (p+1) q (hh cc (p+1) q c) = c - hh cc p q (dlt p q c) :=
  da_ext (F := dlt (p+1) q ∘ₗ hh cc (p+1) q) (G := LinearMap.id - hh cc p q ∘ₗ dlt p q)
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        ← iL_single, hh_iL, dlt_iL, dlt_iL, hh_iL, tb_cn, map_sub]) c

lemma dlt_hh_zero (cc : ∀ q, C(Dl q, X) → Ω) (q : ℕ) (c : DA Ω X 0 q) :
    dlt 0 q (hh cc 0 q c) = c :=
  da_ext (F := dlt 0 q ∘ₗ hh cc 0 q) (G := LinearMap.id)
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        ← iL_single, hh_iL, dlt_iL, tb_cn_zero]) c

lemma FF_dlt (f : C(X, Y)) (p q : ℕ) (c : DA Ω X (p+1) q) :
    FF f p q (dlt p q c) = dlt p q (FF f (p+1) q c) :=
  da_ext (F := FF f p q ∘ₗ dlt p q) (G := dlt p q ∘ₗ FF f (p+1) q)
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← iL_single, dlt_iL, FF_iL, FF_iL,
        dlt_iL]) c

lemma FF_ddl (f : C(X, Y)) (p q : ℕ) (c : DA Ω X p (q+1)) :
    FF f p q (ddl p q c) = ddl p q (FF f p (q+1) c) :=
  da_ext (F := FF f p q ∘ₗ ddl p q) (G := ddl p q ∘ₗ FF f p (q+1))
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← iR_single, ddl_iR, FF_iR, FF_iR,
        ddl_iR, bd_cm]) c

/-! ### good chains -/

def GS (U : Ω → Set X) (p q : ℕ) : Set ((Fin p → Ω) × C(Dl q, X)) :=
  {x | (∀ i t, x.2 t ∈ U (x.1 i)) ∧ ∃ c, ∀ t, x.2 t ∈ U c}

abbrev GG (U : Ω → Set X) (p q : ℕ) : Submodule ℤ (DA Ω X p q) := Finsupp.supported ℤ ℤ (GS U p q)

lemma single_GG {U : Ω → Set X} {p q : ℕ} {s : Fin p → Ω} {τ : C(Dl q, X)}
    (h : ∀ i t, τ t ∈ U (s i)) (h' : ∃ c, ∀ t, τ t ∈ U c) (m : ℤ) :
    Finsupp.single (s, τ) m ∈ GG U p q := Finsupp.single_mem_supported ℤ m ⟨h, h'⟩

lemma GG_dlt (U : Ω → Set X) (p q : ℕ) : ∀ c ∈ GG U (p+1) q, dlt p q c ∈ GG U p q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [← iL_single, dlt_iL, tb_single, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul, iL_single]
  refine Submodule.smul_mem _ _ (single_GG ?_ ?_ _)
  · exact fun j t => hx.1 _ t
  · exact hx.2

lemma GG_ddl (U : Ω → Set X) (p q : ℕ) : ∀ c ∈ GG U p (q+1), ddl p q c ∈ GG U p q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [← iR_single, ddl_iR, bd_single, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul, iR_single]
  refine Submodule.smul_mem _ _ (single_GG ?_ ?_ _)
  · exact fun j t => hx.1 _ _
  · exact hx.2.imp fun c hc t => hc _

open Classical in
def ccU (U : Ω → Set X) [Nonempty Ω] (q : ℕ) (τ : C(Dl q, X)) : Ω :=
  if h : ∃ c, ∀ t, τ t ∈ U c then h.choose else Classical.arbitrary Ω

lemma ccU_spec (U : Ω → Set X) [Nonempty Ω] {q : ℕ} (τ : C(Dl q, X)) (h : ∃ c, ∀ t, τ t ∈ U c) :
    ∀ t, τ t ∈ U (ccU U q τ) := by
  unfold ccU; rw [dif_pos h]; exact h.choose_spec

lemma GG_hh (U : Ω → Set X) [Nonempty Ω] (p q : ℕ) :
    ∀ c ∈ GG U p q, hh (ccU U) p q c ∈ GG U (p+1) q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [← iL_single, hh_iL, cn_single, iL_single]
  refine single_GG (fun j t => ?_) hx.2 _
  refine Fin.cases ?_ (fun j => ?_) j
  · exact ccU_spec U τ hx.2 t
  · exact hx.1 j t

lemma GG_FF (U : Ω → Set X) (U' : Ω → Set Y) (f : C(X, Y)) (hf : ∀ x s, x ∈ U s → f x ∈ U' s)
    (p q : ℕ) : ∀ c ∈ GG U p q, FF f p q c ∈ GG U' p q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [FF_single]
  exact single_GG (fun j t => hf _ _ (hx.1 j t)) (hx.2.imp fun c hc t => hf _ _ (hc t)) _

/-! ### contraction of columns -/

structure IsCD (U : Ω → Set X) (Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X) : Prop where
  cont : ∀ p s, ContinuousOn (Θ p s) ({x | ∀ i, x ∈ U (s i)} ×ˢ Set.univ)
  zero : ∀ p s x, (∀ i, x ∈ U (s i)) → Θ p s (x, 0) = x
  mem : ∀ p s x, (∀ i, x ∈ U (s i)) → ∀ θ i, Θ p s (x, θ) ∈ U (s i)
  lc : ∀ p s x, (∀ i, x ∈ U (s i)) → ∀ᶠ y in nhds x, Θ p s (y, 1) = Θ p s (x, 1)

section Col
variable {U : Ω → Set X} {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} (hΘ : IsCD U Θ)
include hΘ

def GCD {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl q, X)) (h : ∀ i t, τ t ∈ U (s i)) :
    C(Dl q × I, X) where
  toFun x := Θ p s (τ x.1, x.2)
  continuous_toFun := by
    have h1 : Continuous fun x : Dl q × I => (τ x.1, x.2) := by fun_prop
    exact (hΘ.cont p s).comp_continuous h1 fun x => ⟨fun i => h i _, Set.mem_univ _⟩

lemma GCD_const {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl q, X)) (h : ∀ i t, τ t ∈ U (s i))
    (t t' : Dl q) : GCD hΘ s τ h (t, 1) = GCD hΘ s τ h (t', 1) := by
  change Θ p s (τ t, 1) = Θ p s (τ t', 1)
  have : IsLocallyConstant fun t => Θ p s (τ t, 1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact τ.continuous.continuousAt.eventually (hΘ.lc p s (τ t) fun i => h i t)
  exact this.apply_eq_of_preconnectedSpace t t'

open Classical in
def HS {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl (q+1), X)) : C(Dl (q+2), X) :=
  if h : ∀ i t, τ t ∈ U (s i) then coneS (GCD hΘ s τ h) (GCD_const hΘ s τ h)
  else ContinuousMap.const _ (τ (idt _ 0))

def KK (p q : ℕ) : DA Ω X (p+1) (q+1) →ₗ[ℤ] DA Ω X (p+1) (q+2) :=
  Finsupp.lmapDomain ℤ ℤ (fun x => (x.1, HS hΘ x.1 x.2))

lemma KK_single {p q : ℕ} (s : Fin (p+1) → Ω) (τ : C(Dl (q+1), X)) (m : ℤ) :
    KK hΘ p q (Finsupp.single (s, τ) m) = Finsupp.single (s, HS hΘ s τ) m := by simp [KK]

lemma HS_mem {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl (q+1), X)) (h : ∀ i t, τ t ∈ U (s i))
    (i : Fin (p+1)) (u : Dl (q+2)) : HS hΘ s τ u ∈ U (s i) := by
  unfold HS; rw [dif_pos h]
  obtain ⟨⟨t, θ⟩, rfl⟩ := conePt_surj q u
  rw [coneS_pt]
  exact hΘ.mem p s _ (fun i => h i t) θ i

lemma KK_mem (p q : ℕ) : ∀ c ∈ GG U (p+1) (q+1), KK hΘ p q c ∈ GG U (p+1) (q+2) := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [KK_single]
  exact single_GG (HS_mem hΘ s τ hx.1) ⟨s 0, HS_mem hΘ s τ hx.1 0⟩ _

lemma HS_fc_zero {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl (q+1), X))
    (h : ∀ i t, τ t ∈ U (s i)) : (HS hΘ s τ).comp (fc 0) = τ := by
  ext t
  rw [ContinuousMap.comp_apply]
  unfold HS; rw [dif_pos h, coneS_fc_zero]
  exact hΘ.zero p s _ fun i => h i t

lemma HS_fc_succ {p : ℕ} (s : Fin (p+1) → Ω) {q : ℕ} (τ : C(Dl (q+2), X))
    (h : ∀ i t, τ t ∈ U (s i)) (i : Fin (q+2)) :
    (HS hΘ s τ).comp (fc i.succ) = HS hΘ s (τ.comp (fc i)) := by
  ext t
  rw [ContinuousMap.comp_apply]
  have h' : ∀ j t, (τ.comp (fc i)) t ∈ U (s j) := fun j t => h j _
  unfold HS; rw [dif_pos h, dif_pos h']
  exact coneS_fc_succ _ _ _ _ i (fun t θ => rfl) t

lemma ddl_KK (p q : ℕ) (c : DA Ω X (p+1) (q+2)) (hc : c ∈ GG U (p+1) (q+2)) :
    ddl (p+1) (q+2) (KK hΘ p (q+1) c) = c - KK hΘ p q (ddl (p+1) (q+1) c) := by
  have := map_mem_supported (GS U (p+1) (q+2)) ⊥ (ddl (p+1) (q+2) ∘ₗ KK hΘ p (q+1) -
    (LinearMap.id - KK hΘ p q ∘ₗ ddl (p+1) (q+1))) (fun x hx => ?_) c hc
  · rw [Submodule.mem_bot] at this
    exact sub_eq_zero.1 this
  · obtain ⟨s, τ⟩ := x
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [KK_single, ← iR_single, ddl_iR, ← iR_single, ddl_iR, bd_single, bd_single,
      Fin.sum_univ_succ, HS_fc_zero hΘ s τ hx.1, map_add, map_zsmul, sub_eq_add_neg]
    simp only [map_sum, map_zsmul, iR_single, KK_single, HS_fc_succ hΘ s τ hx.1]
    rw [← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]

lemma col_exact (p q : ℕ) : ∀ y ∈ GG U (p+1) (q+2), ddl (p+1) (q+1) y = 0 →
    ∃ u ∈ GG U (p+1) (q+3), ddl (p+1) (q+2) u = y := fun y hy h =>
  ⟨KK hΘ p (q+1) y, KK_mem hΘ p (q+1) y hy, by rw [ddl_KK hΘ p q y hy, h, map_zero, sub_zero]⟩

end Col

/-- constant simplex -/
def pt1 (x : X) : C(Dl 1, X) := ContinuousMap.const _ x

lemma eq_pt1 (τ : C(Dl 1, X)) : τ = pt1 (τ (idt 1 0)) := by
  ext t; exact congrArg τ (dl_one_eq _ _)

def RR (Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X) (p : ℕ) : DA Ω X (p+1) 1 →ₗ[ℤ] DA Ω X (p+1) 1 :=
  Finsupp.lmapDomain ℤ ℤ (fun x => (x.1, pt1 (Θ p x.1 (x.2 (idt 1 0), 1))))

lemma RR_single (Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X) {p : ℕ} (s : Fin (p+1) → Ω) (τ : C(Dl 1, X))
    (m : ℤ) : RR Θ p (Finsupp.single (s, τ) m) =
      Finsupp.single (s, pt1 (Θ p s (τ (idt 1 0), 1))) m := by simp [RR]

lemma ddl_KK_zero {U : Ω → Set X} {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} (hΘ : IsCD U Θ)
    (p : ℕ) (c : DA Ω X (p+1) 1) (hc : c ∈ GG U (p+1) 1) :
    ddl (p+1) 1 (KK hΘ p 0 c) = c - RR Θ p c := by
  have := map_mem_supported (GS U (p+1) 1) ⊥ (ddl (p+1) 1 ∘ₗ KK hΘ p 0 -
    (LinearMap.id - RR Θ p)) (fun x hx => ?_) c hc
  · rw [Submodule.mem_bot] at this
    exact sub_eq_zero.1 this
  · obtain ⟨s, τ⟩ := x
    have hx1 : ∀ i t, τ t ∈ U (s i) := hx.1
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have h1 : (HS hΘ s τ).comp (fc 1) = pt1 (Θ p s (τ (idt 1 0), 1)) := by
      ext t
      rw [ContinuousMap.comp_apply]
      unfold HS; rw [dif_pos hx1, coneS_fc_one _ _ t (idt 1 0)]; rfl
    rw [KK_single, ← iR_single, ddl_iR, bd_single, Fin.sum_univ_two, HS_fc_zero hΘ s τ hx.1, h1,
      RR_single]
    simp [iR_single, sub_eq_add_neg]

/-! ### linear retraction on points -/

section Ret
variable (rh : Y → (X →₀ ℤ))

def rP {p : ℕ} (s : Fin p → Ω) : (X →₀ ℤ) →ₗ[ℤ] DA Ω X p 1 :=
  Finsupp.lmapDomain ℤ ℤ (fun x => (s, pt1 x))

lemma rP_single {p : ℕ} (s : Fin p → Ω) (x : X) (m : ℤ) :
    rP s (Finsupp.single x m) = Finsupp.single (s, pt1 x) m := by simp [rP]

def RH (p : ℕ) : DA Ω Y p 1 →ₗ[ℤ] DA Ω X p 1 :=
  Finsupp.linearCombination ℤ (fun x => rP x.1 (rh (x.2 (idt 1 0))))

lemma RH_single {p : ℕ} (s : Fin p → Ω) (τ : C(Dl 1, Y)) :
    RH rh p (Finsupp.single (s, τ) 1) = rP s (rh (τ (idt 1 0))) := by simp [RH]

lemma dlt_rP {p : ℕ} (s : Fin (p+1) → Ω) (c : X →₀ ℤ) :
    dlt p 1 (rP s c) = ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • rP (s ∘ i.succAbove) c := by
  have : (dlt p 1 ∘ₗ rP s : (X →₀ ℤ) →ₗ[ℤ] DA Ω X p 1) =
      ∑ i : Fin (p+1), (-1:ℤ)^(i:ℕ) • rP (s ∘ i.succAbove) := by
    ext x : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rP_single, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rw [← iL_single, dlt_iL, tb_single]
    simp only [map_sum, map_zsmul, iL_single]
  have h := LinearMap.congr_fun this c
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using h

lemma RH_dlt (p : ℕ) (c : DA Ω Y (p+1) 1) : dlt p 1 (RH rh (p+1) c) = RH rh p (dlt p 1 c) :=
  da_ext (F := dlt p 1 ∘ₗ RH rh (p+1)) (G := RH rh p ∘ₗ dlt p 1)
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, RH_single, dlt_rP, ← iL_single, dlt_iL,
        tb_single]
      simp only [map_sum, map_zsmul, iL_single, RH_single]) c

lemma RH_FF (f : C(X, Y)) (hrf : ∀ x, rh (f x) = Finsupp.single x 1) (p : ℕ) (c : DA Ω X p 1) :
    RH rh p (FF f p 1 c) = c :=
  da_ext (F := RH rh p ∘ₗ FF f p 1) (G := LinearMap.id)
    (fun s τ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, FF_single, RH_single, ContinuousMap.comp_apply,
        hrf, rP_single, ← eq_pt1]) c

lemma RH_mem {U : Ω → Set X} {U' : Ω → Set Y}
    (hrm : ∀ y s, y ∈ U' s → ∀ x ∈ (rh y).support, x ∈ U s) (p : ℕ) :
    ∀ c ∈ GG U' (p+1) 1, RH rh (p+1) c ∈ GG U (p+1) 1 := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [RH_single]
  refine map_mem_supported {x | x ∈ (rh (τ (idt 1 0))).support} _ _ (fun x hx' => ?_) _ ?_
  · rw [rP_single]
    exact single_GG (fun i t => hrm _ _ (hx.1 i _) x hx') ⟨s 0, fun t => hrm _ _ (hx.1 0 _) x hx'⟩ _
  · rw [Finsupp.mem_supported]; exact fun x hx => hx

lemma RR_rP {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} {p : ℕ} (s : Fin (p+1) → Ω) (c : X →₀ ℤ) :
    RR Θ p (rP s c) = rP s (Finsupp.lmapDomain ℤ ℤ (fun x => Θ p s (x, 1)) c) := by
  have : (RR Θ p ∘ₗ rP s : (X →₀ ℤ) →ₗ[ℤ] DA Ω X (p+1) 1) =
      rP s ∘ₗ Finsupp.lmapDomain ℤ ℤ (fun x => Θ p s (x, 1)) := by
    ext x : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rP_single, RR_single,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact LinearMap.congr_fun this c

lemma RR_RH_ddl {U' : Ω → Set Y}
    {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} 
    {Θ' : ∀ p, (Fin (p+1) → Ω) → Y × I → Y} (hΘ' : IsCD U' Θ')
    (hrΘ : ∀ p s y, (∀ i, y ∈ U' (s i)) →
      Finsupp.lmapDomain ℤ ℤ (fun x => Θ p s (x, 1)) (rh y) = rh (Θ' p s (y, 1)))
    (p : ℕ) (w : DA Ω Y (p+1) 2) (hw : w ∈ GG U' (p+1) 2) :
    RR Θ p (RH rh (p+1) (ddl (p+1) 1 w)) = 0 := by
  have := map_mem_supported (GS U' (p+1) 2) ⊥ (RR Θ p ∘ₗ RH rh (p+1) ∘ₗ ddl (p+1) 1)
    (fun x hx => ?_) w hw
  · rwa [Submodule.mem_bot] at this
  · obtain ⟨s, τ⟩ := x
    have hx1 : ∀ i t, τ t ∈ U' (s i) := hx.1
    rw [Submodule.mem_bot]
    simp only [LinearMap.comp_apply]
    rw [← iR_single, ddl_iR, bd_single, Fin.sum_univ_two]
    simp only [map_add, map_zsmul, iR_single, RH_single, RR_rP]
    have e : Θ' p s (τ (fc 0 (idt 1 0)), 1) = Θ' p s (τ (fc 1 (idt 1 0)), 1) :=
      GCD_const hΘ' s τ hx1 (fc 0 (idt 1 0)) (fc 1 (idt 1 0))
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hrΘ p s _ (fun i => hx1 i _),
      hrΘ p s _ (fun i => hx1 i _), e]
    simp

end Ret

lemma small_inj [Nonempty Ω] {U : Ω → Set X} {U' : Ω → Set Y} (f : C(X, Y))
    (hf : ∀ x s, x ∈ U s → f x ∈ U' s)
    {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} (hΘ : IsCD U Θ)
    {Θ' : ∀ p, (Fin (p+1) → Ω) → Y × I → Y} (hΘ' : IsCD U' Θ')
    (rh : Y → (X →₀ ℤ)) (hrf : ∀ x, rh (f x) = Finsupp.single x 1)
    (hrm : ∀ y s, y ∈ U' s → ∀ x ∈ (rh y).support, x ∈ U s)
    (hrΘ : ∀ p s y, (∀ i, y ∈ U' (s i)) →
      Finsupp.lmapDomain ℤ ℤ (fun x => Θ p s (x, 1)) (rh y) = rh (Θ' p s (y, 1)))
    (q : ℕ) (z : Ch (q+1) X) (hz : z ∈ Sp (Sm U) (q+1)) (h0 : bd q z = 0)
    (w : Ch (q+2) Y) (hw : w ∈ Sp (Sm U') (q+2)) (h : cm f z = bd (q+1) w) :
    ∃ u, z = bd (q+1) u := by
  have key := chase_final (A := DA Ω X) (B := DA Ω Y) dlt ddl (hh (ccU U)) dlt ddl (hh (ccU U'))
    (FF f) (GG U) (GG U') ddl_ddl ddl_dlt dlt_dlt (dlt_hh _) (dlt_hh_zero _) ddl_ddl ddl_dlt
    (dlt_hh _) (dlt_hh_zero _) (FF_dlt f) (FF_ddl f) (GG_dlt U) (GG_ddl U) (GG_hh U) (GG_ddl U')
    (GG_hh U') (GG_FF U U' f hf) (col_exact hΘ) ?_ q (iR (Fin.elim0) z) ?_ ?_ (iR (Fin.elim0) w)
    ?_ ?_
  · obtain ⟨u, hu⟩ := key
    refine ⟨Finsupp.lmapDomain ℤ ℤ Prod.snd u, ?_⟩
    have e1 : ∀ c : Ch (q+1) X, Finsupp.lmapDomain ℤ ℤ Prod.snd (iR (Fin.elim0 : Fin 0 → Ω) c) = c := by
      intro c
      simp only [iR, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
    have e2 : ∀ u : DA Ω X 0 (q+2), Finsupp.lmapDomain ℤ ℤ Prod.snd (ddl 0 (q+1) u) =
        bd (q+1) (Finsupp.lmapDomain ℤ ℤ Prod.snd u) := by
      refine da_ext (F := Finsupp.lmapDomain ℤ ℤ Prod.snd ∘ₗ ddl 0 (q+1))
        (G := bd (q+1) ∘ₗ Finsupp.lmapDomain ℤ ℤ Prod.snd) (fun s τ => ?_)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← iR_single, ddl_iR, bd_single, iR_single,
        Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, bd_single]
      simp only [map_sum, map_zsmul, iR_single]
      simp only [← Finsupp.lmapDomain_apply ℤ ℤ, map_sum, map_zsmul]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [← e2, ← hu, e1]
  · intro p y hy w hw w' hw' e
    refine ⟨KK hΘ p 0 (RH rh (p+1) (ddl (p+1) 1 w)), KK_mem hΘ p 0 _
      (RH_mem rh hrm p _ (GG_ddl U' _ _ _ hw)), RH rh (p+2) w', RH_mem rh hrm (p+1) _ hw', ?_⟩
    rw [ddl_KK_zero hΘ p _ (RH_mem rh hrm p _ (GG_ddl U' _ _ _ hw)),
      RR_RH_ddl rh hΘ' hrΘ p w hw, RH_dlt, e, map_sub, RH_FF rh f hrf]
    abel
  · refine map_mem_supported _ _ _ (fun τ hτ => ?_) z hz
    rw [iR_single]
    exact single_GG (fun i => i.elim0) hτ _
  · rw [ddl_iR, h0, map_zero]
  · refine map_mem_supported _ _ _ (fun τ hτ => ?_) w hw
    rw [iR_single]
    exact single_GG (fun i => i.elim0) hτ _
  · rw [FF_iR, h, ddl_iR]

end

end OMAx

namespace OMAx

open unitInterval

noncomputable section

variable {Ω : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma sp_inP_empty {p : ℕ} (c : Ch (p+1) X) (h : c ∈ Sp (InP (∅ : Set X)) (p+1)) : c = 0 := by
  have h2 : InP (∅ : Set X) (p+1) = ∅ := by
    ext τ
    simp only [InP, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_false_eq_true]
    exact ⟨idt _ 0, trivial⟩
  have h3 : c ∈ Finsupp.supported ℤ ℤ (∅ : Set C(Dl (p+1), X)) := h2 ▸ h
  simpa using h3

lemma full_inj [Nonempty Ω] {U : Ω → Set X} {U' : Ω → Set Y} (hU : ∀ s, IsOpen (U s))
    (hU' : ∀ s, IsOpen (U' s)) (hc : ∀ x, ∃ s, x ∈ U s) (hc' : ∀ x, ∃ s, x ∈ U' s)
    (f : C(X, Y))
    (hf : ∀ x s, x ∈ U s → f x ∈ U' s)
    {Θ : ∀ p, (Fin (p+1) → Ω) → X × I → X} (hΘ : IsCD U Θ)
    {Θ' : ∀ p, (Fin (p+1) → Ω) → Y × I → Y} (hΘ' : IsCD U' Θ')
    (rh : Y → (X →₀ ℤ)) (hrf : ∀ x, rh (f x) = Finsupp.single x 1)
    (hrm : ∀ y s, y ∈ U' s → ∀ x ∈ (rh y).support, x ∈ U s)
    (hrΘ : ∀ p s y, (∀ i, y ∈ U' (s i)) →
      Finsupp.lmapDomain ℤ ℤ (fun x => Θ p s (x, 1)) (rh y) = rh (Θ' p s (y, 1)))
    (q : ℕ) (z : Ch (q+1) X) (h0 : bd q z = 0)
    (w : Ch (q+2) Y) (h : cm f z = bd (q+1) w) :
    ∃ u, z = bd (q+1) u := by
  obtain ⟨z', hz', hz0, t, rfl⟩ := small_cycle U hU hc z h0
  have e : cm f z' = bd (q+1) (w - cm f t) := by
    rw [map_sub, ← h, map_add, bd_cm]; abel
  have hs : cm f z' ∈ Sp (Sm U') (q+1) := by
    refine map_mem_supported _ _ _ (fun τ hτ => ?_) z' hz'
    rw [cm_single]
    refine Finsupp.single_mem_supported ℤ 1 ?_
    obtain ⟨s, hs⟩ := hτ
    exact ⟨s, fun t => hf _ _ (hs t)⟩
  obtain ⟨w', hw', hw2⟩ := small_bd U' hU' hc' ∅ (w - cm f t) (cm f z') hs
    (by rw [e, sub_self]; exact Submodule.zero_mem _)
    (by rw [bd_cm, hz0, map_zero]; exact Submodule.zero_mem _)
  have h3 := sub_eq_zero.1 (sp_inP_empty _ hw2)
  obtain ⟨u, hu⟩ := small_inj f hf hΘ hΘ' rh hrf hrm hrΘ q z' hz' hz0 w' hw' h3.symm
  exact ⟨u + t, by rw [map_add, hu]⟩

/-! ### translation to singular homology -/

open CategoryTheory AlgebraicTopology Simplicial

abbrev SC (X : Type) [TopologicalSpace X] : ChainComplex AddCommGrpCat.{0} ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (AddCommGrpCat.of ℤ)

abbrev eqv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ C(Dl (n+1), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)

abbrev iot (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    AddCommGrpCat.of ℤ ⟶ (SC X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x

def toF (n : ℕ) : (SC X).X n ⟶ AddCommGrpCat.of (Ch (n+1) X) :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).desc
    (Limits.Cofan.mk _ fun x => AddCommGrpCat.ofHom (Finsupp.singleAddHom (eqv X n x)))

lemma iot_toF (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    iot n x ≫ toF n = AddCommGrpCat.ofHom (Finsupp.singleAddHom (eqv X n x)) :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).fac
    _ ⟨x⟩

def ofF (n : ℕ) : AddCommGrpCat.of (Ch (n+1) X) ⟶ (SC X).X n :=
  AddCommGrpCat.ofHom (Finsupp.liftAddHom fun τ => (iot n ((eqv X n).symm τ)).hom)

lemma toF_iot (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (m : ℤ) :
    (toF n).hom ((iot n x).hom m) = Finsupp.single (eqv X n x) m :=
  congrArg (fun g => g.hom m) (iot_toF (X := X) n x)

lemma sc_ext {n : ℕ} {T : AddCommGrpCat.{0}} {f g : (SC X).X n ⟶ T}
    (h : ∀ x, f.hom ((iot n x).hom (1:ℤ)) = g.hom ((iot n x).hom (1:ℤ))) : f = g := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  ext
  exact h x

lemma ofF_single (n : ℕ) (τ : C(Dl (n+1), X)) (m : ℤ) :
    (ofF n).hom (Finsupp.single τ m) = (iot n ((eqv X n).symm τ)).hom m := by
  change Finsupp.liftAddHom (fun τ => (iot n ((eqv X n).symm τ)).hom) (Finsupp.single τ m) = _
  rw [Finsupp.liftAddHom_apply_single]

lemma toF_ofF (n : ℕ) : toF (X := X) n ≫ ofF n = 𝟙 _ := by
  refine sc_ext fun x => ?_
  change (ofF n).hom ((toF n).hom ((iot n x).hom (1:ℤ))) = (iot n x).hom (1:ℤ)
  rw [toF_iot, ofF_single, Equiv.symm_apply_apply]

lemma ofF_toF (n : ℕ) (c : Ch (n+1) X) : (toF n).hom ((ofF n).hom c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single τ m => rw [ofF_single, toF_iot, Equiv.apply_symm_apply]

lemma toF_inj (n : ℕ) : Function.Injective (toF (X := X) n).hom := by
  intro a b h
  have e := fun a => congrArg (fun g => g.hom a) (toF_ofF (X := X) n)
  exact (e a).symm.trans ((congrArg (ofF n).hom h).trans (e b))

lemma toF_surj (n : ℕ) : Function.Surjective (toF (X := X) n).hom := fun c =>
  ⟨(ofF n).hom c, ofF_toF n c⟩

lemma toF_d (n : ℕ) (c : (SC X).X (n+1)) :
    (toF n).hom (((SC X).d (n+1) n).hom c) = bd (n+1) ((toF (n+1)).hom c) := by
  have : (SC X).d (n+1) n ≫ toF n = toF (n+1) ≫ AddCommGrpCat.ofHom (bd (n+1)).toAddMonoidHom := by
    refine sc_ext fun x => ?_
    change (toF n).hom (((SC X).d (n+1) n).hom ((iot (n+1) x).hom (1:ℤ))) =
      bd (n+1) ((toF (n+1)).hom ((iot (n+1) x).hom (1:ℤ)))
    have h1 : ((SC X).d (n+1) n).hom ((iot (n+1) x).hom (1:ℤ)) =
        ∑ i : Fin (n+2), (-1:ℤ)^(i:ℕ) •
          (iot n ((TopCat.toSSet.obj (TopCat.of X)).δ i x)).hom (1:ℤ) := by
      have := congrArg (fun g => g.hom (1:ℤ))
        (SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of X)) (AddCommGrpCat.of ℤ) x)
      refine this.trans ?_
      let ev : (AddCommGrpCat.of ℤ ⟶ (SC X).X n) →+ (SC X).X n :=
        { toFun := fun g => g.hom (1:ℤ), map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((-1) ^ (i:ℕ) • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ i x) : AddCommGrpCat.of ℤ ⟶ (SC X).X n) =
        (-1:ℤ) ^ (i:ℕ) • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ i x) from rfl, map_zsmul]
      rfl
    rw [h1, toF_iot, bd_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, toF_iot]
    rfl
  exact congrArg (fun g => g.hom c) this

abbrev SM (f : C(X, Y)) : SC X ⟶ SC Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ)

lemma toF_map (f : C(X, Y)) (n : ℕ) (c : (SC X).X n) :
    (toF n).hom (((SM f).f n).hom c) = cm f ((toF n).hom c) := by
  have : (SM f).f n ≫ toF n = toF n ≫ AddCommGrpCat.ofHom (cm f).toAddMonoidHom := by
    refine sc_ext fun x => ?_
    change (toF n).hom (((SM f).f n).hom ((iot n x).hom (1:ℤ))) =
      cm f ((toF n).hom ((iot n x).hom (1:ℤ)))
    have h1 : ((SM f).f n).hom ((iot n x).hom (1:ℤ)) =
          (iot n ((TopCat.toSSet.map (TopCat.ofHom f)).app _ x)).hom (1:ℤ) :=
      congrArg (fun g => g.hom (1:ℤ))
        (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSet.obj (TopCat.of Y))
          (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ) x)
    rw [h1, toF_iot, toF_iot, cm_single]
    rfl
  exact congrArg (fun g => g.hom c) this

lemma homology_inj {K L : ChainComplex AddCommGrpCat.{0} ℕ} (φ : K ⟶ L) (n : ℕ)
    (h : ∀ z : K.X n, (K.d n ((ComplexShape.down ℕ).next n)).hom z = 0 →
      ∀ w : L.X (n+1), (φ.f n).hom z = (L.d (n+1) n).hom w → ∃ u : K.X (n+1), z = (K.d (n+1) n).hom u) :
    Function.Injective (HomologicalComplex.homologyMap φ n).hom := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance a
  have hp : (ComplexShape.down ℕ).prev n = n+1 := by simp
  have e1 : (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom c) = 0 := by
    rw [← ha]
    exact (congrArg (fun g => g.hom c) (HomologicalComplex.homologyπ_naturality φ n)).symm
  have ex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (L.toCycles_comp_homologyπ (n+1) n))
    (L.homologyIsCokernel (n+1) n hp)
  rw [ShortComplex.ab_exact_iff] at ex
  obtain ⟨w, hw⟩ := ex _ e1
  have h5 : (K.d n ((ComplexShape.down ℕ).next n)).hom ((K.iCycles n).hom c) = 0 :=
    congrArg (fun g : K.cycles n ⟶ K.X ((ComplexShape.down ℕ).next n) => g.hom c) (K.iCycles_d n _)
  obtain ⟨u, hu⟩ := h ((K.iCycles n).hom c) h5 w (by
      have h1 := congrArg (fun g => g.hom c) (HomologicalComplex.cyclesMap_i φ n)
      have h2 := congrArg (fun g => g.hom w) (L.toCycles_i (n+1) n)
      refine Eq.trans h1.symm (Eq.trans ?_ h2)
      exact congrArg (L.iCycles n).hom hw.symm)
  have h3 : c = (K.toCycles (n+1) n).hom u := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles n)).1 inferInstance
    exact hu.trans (congrArg (fun g => g.hom u) (K.toCycles_i (n+1) n)).symm
  rw [h3]
  exact congrArg (fun g => g.hom u) (K.toCycles_comp_homologyπ (n+1) n)

lemma cm_inj_zero (f : C(X, Y)) : Function.Injective (cm f : Ch 0 X →ₗ[ℤ] Ch 0 Y) := by
  have : IsEmpty (Dl 0) := ⟨fun t => by have := stdSimplex.sum_eq_one t; simp at this⟩
  refine Finsupp.mapDomain_injective fun a b _ => ?_
  ext t; exact isEmptyElim t

lemma sing_inj (f : C(X, Y))
    (H : ∀ (q : ℕ) (z : Ch (q+1) X), bd q z = 0 → ∀ (w : Ch (q+2) Y), cm f z = bd (q+1) w →
      ∃ u, z = bd (q+1) u) (n : ℕ) :
    Function.Injective (((singularHomologyFunctor (AddCommGrpCat.{0}) n).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom f)).hom := by
  refine homology_inj (SM f) n fun z hz w hw => ?_
  have hb : bd n ((toF n).hom z) = 0 := by
    cases n with
    | zero =>
      apply cm_inj_zero f
      rw [← bd_cm, ← toF_map, hw, toF_d, bd_bd, map_zero]
    | succ n =>
      rw [← toF_d]
      have : (ComplexShape.down ℕ).next (n+1) = n := by simp
      rw [this] at hz
      rw [hz, map_zero]
  obtain ⟨u, hu⟩ := H n ((toF n).hom z) hb ((toF (n+1)).hom w) (by rw [← toF_map, hw, toF_d])
  obtain ⟨u', rfl⟩ := toF_surj (n+1) u
  exact ⟨u', toF_inj n (by rw [hu, toF_d])⟩

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory
open scoped ENNReal

noncomputable section

/-- contravariant functor on types -/
structure PF where
  obj : Type → Type
  map : ∀ {S T : Type}, (S → T) → obj T → obj S
  map_id : ∀ {S : Type} (k : obj S), map id k = k
  map_comp : ∀ {S T V : Type} (f : T → V) (g : S → T) (k : obj V), map (f ∘ g) k = map g (map f k)

structure MF extends PF where
  one : ∀ S, obj S
  mul : ∀ {S}, obj S → obj S → obj S
  one_mul : ∀ {S} (k : obj S), mul (one S) k = k
  mul_one : ∀ {S} (k : obj S), mul k (one S) = k
  map_one : ∀ {S T : Type} (f : S → T), map f (one T) = one S
  map_mul : ∀ {S T : Type} (f : S → T) (k k' : obj T), map f (mul k k') = mul (map f k) (map f k')

structure Xs (K : PF) where
  n : I → ℕ
  k : K.obj I
  mono : Monotone n
  fac : ∃ k' : K.obj ℕ, k = K.map n k'

theorem Xs.ext {K : PF} : ∀ {x y : Xs K}, x.n = y.n → x.k = y.k → x = y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl => rfl

/-! outer measure on subsets of I -/
def mE (E : Set I) : ℝ≥0∞ := volume (Subtype.val '' E : Set ℝ)

lemma mE_empty : mE ∅ = 0 := by simp [mE]
lemma mE_mono {E F : Set I} (h : E ⊆ F) : mE E ≤ mE F := measure_mono (Set.image_mono h)
lemma mE_union (E F : Set I) : mE (E ∪ F) ≤ mE E + mE F := by
  unfold mE; rw [Set.image_union]; exact measure_union_le _ _
lemma mE_iUnion {ι : Type} [Fintype ι] (E : ι → Set I) : mE (⋃ i, E i) ≤ ∑ i, mE (E i) := by
  unfold mE; rw [Set.image_iUnion]; exact measure_iUnion_fintype_le _ _
lemma mE_le {E : Set I} {a b : ℝ} (h : ∀ v ∈ E, a ≤ v ∧ (v:ℝ) ≤ b) : mE E ≤ ENNReal.ofReal (b - a) := by
  rw [← Real.volume_Icc]
  refine measure_mono ?_
  rintro _ ⟨v, hv, rfl⟩; exact h v hv

lemma mE_exists {E : Set I} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) 
    (h : mE E < ENNReal.ofReal (b - a)) : ∃ v ∉ E, a < (v:ℝ) ∧ (v:ℝ) < b := by
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 ?_)
  rw [← Real.volume_Ioo]
  refine measure_mono fun v hv => ?_
  have hv' : v ∈ I := ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩
  refine ⟨⟨v, hv'⟩, ?_, rfl⟩
  by_contra hE
  exact absurd hv.2 (not_lt.2 (hc ⟨v, hv'⟩ hE hv.1))

variable {K : PF}

/-- agreement off E -/
def agr (E : Set I) (x y : Xs K) : Prop :=
  (∀ v ∉ E, x.n v = y.n v) ∧
    K.map (Subtype.val : ↥(Eᶜ) → I) x.k = K.map (Subtype.val : ↥(Eᶜ) → I) y.k

lemma agr_refl (E : Set I) (x : Xs K) : agr E x x := ⟨fun _ _ => rfl, rfl⟩
lemma agr_symm {E : Set I} {x y : Xs K} (h : agr E x y) : agr E y x :=
  ⟨fun v hv => (h.1 v hv).symm, h.2.symm⟩
lemma agr_map {E : Set I} {x y : Xs K} (h : agr E x y) {S : Type} (g : S → I) (hg : ∀ s, g s ∉ E) :
    K.map g x.k = K.map g y.k := by
  have : g = (Subtype.val : ↥(Eᶜ) → I) ∘ (fun s => ⟨g s, hg s⟩) := rfl
  rw [this, K.map_comp, K.map_comp, h.2]
lemma agr_mono {E F : Set I} (hEF : E ⊆ F) {x y : Xs K} (h : agr E x y) : agr F x y :=
  ⟨fun v hv => h.1 v fun hE => hv (hEF hE), agr_map h _ fun s hE => s.2 (hEF hE)⟩
lemma agr_trans {E F : Set I} {x y z : Xs K} (h : agr E x y) (h' : agr F y z) : agr (E ∪ F) x z :=
  ⟨fun v hv => ((agr_mono Set.subset_union_left h).1 v hv).trans
    ((agr_mono Set.subset_union_right h').1 v hv),
    (agr_mono Set.subset_union_left h).2.trans (agr_mono Set.subset_union_right h').2⟩

instance : PseudoEMetricSpace (Xs K) where
  edist x y := ⨅ (E : Set I) (_ : agr E x y), mE E
  edist_self x := le_antisymm (iInf₂_le_of_le ∅ (agr_refl _ _) mE_empty.le) zero_le
  edist_comm x y := by
    refine le_antisymm ?_ ?_ <;>
    exact le_iInf₂ fun E hE => iInf₂_le_of_le E (agr_symm hE) le_rfl
  edist_triangle x y z := by
    simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
    intro F hF E hE
    exact iInf₂_le_of_le (E ∪ F) (agr_trans hE hF) (mE_union E F)

lemma edist_le {E : Set I} {x y : Xs K} (h : agr E x y) : edist x y ≤ mE E := iInf₂_le E h

lemma edist_lt {x y : Xs K} {ε : ℝ≥0∞} (h : edist x y < ε) : ∃ E, agr E x y ∧ mE E < ε := by
  obtain ⟨E, hE⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h2⟩ := iInf_lt_iff.1 hE
  exact ⟨E, h1, h2⟩

/-- pullback along a monotone map -/
def pull (φ : I → I) (hφ : Monotone φ) (x : Xs K) : Xs K where
  n := x.n ∘ φ
  k := K.map φ x.k
  mono := x.mono.comp hφ
  fac := by
    obtain ⟨k', hk⟩ := x.fac
    exact ⟨k', by rw [hk, ← K.map_comp]⟩

lemma pull_id (x : Xs K) (φ : I → I) (hφ : Monotone φ) (h : φ = id) : pull φ hφ x = x := by
  subst h; exact Xs.ext rfl (K.map_id _)

lemma map_eq_of_n {x : Xs K} {S : Type} {f g : S → I} (h : x.n ∘ f = x.n ∘ g) :
    K.map f x.k = K.map g x.k := by
  obtain ⟨k', hk⟩ := x.fac
  rw [hk, ← K.map_comp, ← K.map_comp, h]

lemma pull_congr {x : Xs K} {φ ψ : I → I} {hφ : Monotone φ} {hψ : Monotone ψ}
    (h : x.n ∘ φ = x.n ∘ ψ) : pull φ hφ x = pull ψ hψ x := Xs.ext h (map_eq_of_n h)

lemma agr_pull {E : Set I} {x y : Xs K} (h : agr E x y) (φ : I → I) (hφ : Monotone φ) :
    agr (φ ⁻¹' E) (pull φ hφ x) (pull φ hφ y) := by
  refine ⟨fun v hv => h.1 _ hv, ?_⟩
  change K.map _ (K.map φ x.k) = K.map _ (K.map φ y.k)
  rw [← K.map_comp, ← K.map_comp]
  exact agr_map h _ fun s => s.2

lemma agr_pull2 (x : Xs K) (φ ψ : I → I) (hφ : Monotone φ) (hψ : Monotone ψ) :
    agr {w | x.n (φ w) ≠ x.n (ψ w)} (pull φ hφ x) (pull ψ hψ x) := by
  refine ⟨fun v hv => not_not.1 hv, ?_⟩
  change K.map _ (K.map φ x.k) = K.map _ (K.map ψ x.k)
  rw [← K.map_comp, ← K.map_comp]
  exact map_eq_of_n (funext fun s => not_not.1 s.2)

/-! good points -/
def Ug (s : I) : Set (Xs K) := {x | ∃ a b : I, a < s ∧ s < b ∧ x.n a = x.n b}

lemma n_const (x : Xs K) {a b v : I} (h : x.n a = x.n b) (hv : a ≤ v) (hv' : v ≤ b) :
    x.n v = x.n a := le_antisymm ((x.mono hv').trans h.ge) (x.mono hv)

lemma Ug_iff (x : Xs K) (s : I) : x ∈ Ug s ↔ ∃ δ : ℝ, 0 < δ ∧ δ ≤ s ∧ (s:ℝ) ≤ 1 - δ ∧
    ∀ v : I, |(v:ℝ) - s| ≤ δ → x.n v = x.n s := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have ha' : (a:ℝ) < s := ha
    have hb' : (s:ℝ) < b := hb
    have h0 := a.2.1
    have h1 := b.2.2
    refine ⟨min ((s:ℝ) - a) (b - s), lt_min (by linarith) (by linarith), ?_, ?_, fun v hv => ?_⟩
    · exact (min_le_left _ _).trans (by linarith)
    · have := min_le_right ((s:ℝ) - a) (b - s)
      linarith
    · have h2 := (abs_le.1 (hv.trans (min_le_left _ _))).1
      have h3 := (abs_le.1 (hv.trans (min_le_right _ _))).2
      rw [n_const x h ha.le hb.le]
      exact n_const x h (show (a:ℝ) ≤ v by linarith) (show (v:ℝ) ≤ b by linarith)
  · rintro ⟨δ, h0, h1, h2, h⟩
    have hs := s.2.1
    have hs' := s.2.2
    refine ⟨⟨s - δ, by linarith, by linarith⟩, ⟨s + δ, by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · exact show (s:ℝ) - δ < s by linarith
    · exact show (s:ℝ) < s + δ by linarith
    · refine (h _ ?_).trans (h _ ?_).symm
      · change |((s:ℝ) - δ) - s| ≤ δ
        rw [show ((s:ℝ) - δ) - s = -δ by ring, abs_neg, abs_of_pos h0]
      · change |((s:ℝ) + δ) - s| ≤ δ
        rw [show ((s:ℝ) + δ) - s = δ by ring, abs_of_pos h0]

/-- local constancy near good points -/
lemma LC {J : Type} [Finite J] (s : J → I) (x : Xs K) (hx : ∀ j, x ∈ Ug (s j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, edist x y < ε →
      (∀ j (v : I), |(v:ℝ) - s j| ≤ δ → y.n v = x.n (s j)) ∧ (∀ j, y ∈ Ug (s j)) ∧
      K.map s y.k = K.map s x.k := by
  have h1 : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ s j ∧ (s j:ℝ) ≤ 1 - δ ∧
      ∀ v : I, |(v:ℝ) - s j| ≤ δ → x.n v = x.n (s j) := by
    cases nonempty_fintype J
    choose d hd using fun j => (Ug_iff x (s j)).1 (hx j)
    by_cases hJ : Nonempty J
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty d, ?_, fun j => ?_⟩
      · rw [Finset.lt_inf'_iff]; exact fun j _ => (hd j).1
      · have := Finset.inf'_le d (Finset.mem_univ j)
        refine ⟨this.trans (hd j).2.1, ?_, fun v hv => (hd j).2.2.2 v (hv.trans this)⟩
        have := (hd j).2.2.1
        linarith
    · exact ⟨1, one_pos, fun j => absurd ⟨j⟩ hJ⟩
  obtain ⟨δ, h0, h⟩ := h1
  refine ⟨δ/2, by linarith, ENNReal.ofReal (δ/2), by simpa using h0, fun y hy => ?_⟩
  obtain ⟨E, hE, hE'⟩ := edist_lt hy
  have ha : ∀ j, ∃ a ∉ E, (s j:ℝ) - δ < a ∧ (a:ℝ) < s j - δ/2 := fun j =>
    mE_exists (by have := (h j).1; linarith) (by have := (s j).2.2; linarith)
      (by convert hE' using 2; ring)
  have hb : ∀ j, ∃ b ∉ E, (s j:ℝ) + δ/2 < b ∧ (b:ℝ) < s j + δ := fun j =>
    mE_exists (by have := (s j).2.1; linarith) (by have := (h j).2.1; linarith)
      (by convert hE' using 2; ring)
  choose a haE ha1 ha2 using ha
  choose b hbE hb1 hb2 using hb
  have na : ∀ j, y.n (a j) = x.n (s j) := fun j => by
    rw [← hE.1 _ (haE j)]
    exact (h j).2.2 _ (abs_le.2 ⟨by have := ha1 j; linarith, by have := ha2 j; linarith⟩)
  have nb : ∀ j, y.n (b j) = x.n (s j) := fun j => by
    rw [← hE.1 _ (hbE j)]
    exact (h j).2.2 _ (abs_le.2 ⟨by have := hb1 j; linarith, by have := hb2 j; linarith⟩)
  have key : ∀ j (v : I), |(v:ℝ) - s j| ≤ δ/2 → y.n v = x.n (s j) := fun j v hv => by
    rw [← na j]
    refine n_const y ((na j).trans (nb j).symm) ?_ ?_
    · have := (abs_le.1 hv).1; have := ha2 j
      exact show (a j:ℝ) ≤ v by linarith
    · have := (abs_le.1 hv).2; have := hb1 j
      exact show (v:ℝ) ≤ b j by linarith
  refine ⟨key, fun j => ⟨a j, b j, ?_, ?_, (na j).trans (nb j).symm⟩, ?_⟩
  · have := ha2 j; exact show (a j:ℝ) < s j by linarith
  · have := hb1 j; exact show (s j:ℝ) < b j by linarith
  · have e1 : K.map s y.k = K.map a y.k := map_eq_of_n (funext fun j => by
      change y.n (s j) = y.n (a j)
      rw [na, key j (s j) (by simp; linarith)])
    have e2 : K.map s x.k = K.map a x.k := map_eq_of_n (funext fun j => by
      change x.n (s j) = x.n (a j)
      rw [hE.1 _ (haE j), na])
    rw [e1, e2, agr_map hE a haE]

lemma Ug_open (s : I) : IsOpen (Ug s : Set (Xs K)) := by
  rw [EMetric.isOpen_iff]
  intro x hx
  obtain ⟨_, _, ε, hε, h⟩ := LC (fun _ : Unit => s) x (fun _ => hx)
  refine ⟨ε, hε, fun y hy => (h y ?_).2.1 ()⟩
  rw [edist_comm]; exact hy

lemma Ug_cover (x : Xs K) : ∃ s, x ∈ Ug s := by
  have hN : ∀ v, x.n v < x.n 1 + 1 := fun v => Nat.lt_succ_of_le (x.mono v.2.2)
  let g : Fin (x.n 1 + 2) → I := fun i => ⟨(i:ℝ) / (x.n 1 + 2), by positivity, by
    rw [div_le_one (by positivity)]
    have := i.2
    have h : ((i:ℕ):ℝ) ≤ ((x.n 1 + 2 : ℕ):ℝ) := by exact_mod_cast this.le
    simpa using h⟩
  have hg : ∀ i j, i < j → (g i:ℝ) < g j := fun i j hij => by
    change ((i:ℕ):ℝ) / (x.n 1 + 2) < ((j:ℕ):ℝ) / (x.n 1 + 2)
    have : ((i:ℕ):ℝ) < ((j:ℕ):ℝ) := by exact_mod_cast hij
    gcongr
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨x.n (g i), hN _⟩ : Fin (x.n 1 + 1))) (by simp)
  have h' : x.n (g i) = x.n (g j) := congrArg Fin.val h
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm h'.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have h1 := hg i j hlt
  have h2 := (g i).2.1
  have h3 := (g j).2.2
  refine ⟨⟨((g i:ℝ) + g j)/2, by linarith [(g j).2.1], by linarith [(g i).2.2]⟩, g i, g j, ?_, ?_, h'⟩
  · exact show (g i:ℝ) < ((g i:ℝ) + g j)/2 by linarith
  · exact show ((g i:ℝ) + g j)/2 < g j by linarith

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

section rho
variable {p : ℕ} (s : Fin (p+1) → I)

def rhoA (i : Fin (p+1)) (w : I) : Prop := ∀ j, s j < s i → (s j:ℝ) + s i ≤ 2 * w

def mn : I := Finset.univ.inf' Finset.univ_nonempty s

lemma mn_le (i : Fin (p+1)) : mn s ≤ s i := Finset.inf'_le s (Finset.mem_univ i)

open Classical in
def rho (w : I) : I :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => if rhoA s i w then s i else mn s)

lemma rho_mem (w : I) : ∃ i, rho s w = s i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty)
    (fun i => if rhoA s i w then s i else mn s)
  unfold rho
  rw [hi]
  split_ifs
  · exact ⟨i, rfl⟩
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty) s
    exact ⟨j, hj⟩

lemma rho_mono : Monotone (rho s) := by
  classical
  intro w w' h
  refine Finset.sup'_le _ _ fun i _ => ?_
  refine le_trans ?_ (Finset.le_sup' (fun i => if rhoA s i w' then s i else mn s) (Finset.mem_univ i))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (fun j hj => (h1 j hj).trans ?_) h2
    have : (w:ℝ) ≤ w' := h
    linarith
  · exact mn_le s i
  · exact le_rfl

lemma gap : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, s i < s j → (s i:ℝ) + 2 * δ ≤ s j := by
  have h : ∀ x : Fin (p+1) × Fin (p+1), ∃ δ : ℝ, 0 < δ ∧ (s x.1 < s x.2 → (s x.1:ℝ) + 2 * δ ≤ s x.2) := by
    intro x
    by_cases hx : s x.1 < s x.2
    · have : (s x.1:ℝ) < s x.2 := hx
      exact ⟨((s x.2:ℝ) - s x.1)/2, by linarith, fun _ => by linarith⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose d hd hd' using h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d, ?_, fun i j hij => ?_⟩
  · rw [Finset.lt_inf'_iff]; exact fun j _ => hd j
  · have := Finset.inf'_le d (Finset.mem_univ (i,j))
    have := hd' (i,j) hij
    dsimp only at this
    linarith

lemma rho_near : ∃ δ : ℝ, 0 < δ ∧ ∀ k (w : I), |(w:ℝ) - s k| < δ → rho s w = s k := by
  classical
  obtain ⟨δ, h0, h⟩ := gap s
  refine ⟨δ, h0, fun k w hw => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hw
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · split_ifs with hi
    · by_contra hc
      have h3 := hi k (not_le.1 hc)
      have h4 := h k i (not_le.1 hc)
      linarith
    · exact mn_le s k
  · refine le_trans ?_ (Finset.le_sup' (fun i => if rhoA s i w then s i else mn s) (Finset.mem_univ k))
    rw [if_pos]
    intro j hj
    have := h j k hj
    linarith

lemma rho_self (k : Fin (p+1)) : rho s (s k) = s k := by
  obtain ⟨δ, h0, h⟩ := rho_near s
  exact h k _ (by simpa using h0)

def phi (θ : I) (w : I) : I :=
  ⟨(1 - θ) * w + θ * rho s w, by
    have h1 := θ.2.1; have h2 := θ.2.2; have h3 := w.2.1; have h4 := w.2.2
    have h5 := (rho s w).2.1; have h6 := (rho s w).2.2
    constructor
    · have := mul_nonneg (sub_nonneg.2 h2) h3
      have := mul_nonneg h1 h5
      linarith
    · nlinarith⟩

lemma phi_val (θ w : I) : (phi s θ w : ℝ) = (1 - θ) * w + θ * rho s w := rfl

lemma phi_mono (θ : I) : Monotone (phi s θ) := by
  intro w w' h
  change (phi s θ w : ℝ) ≤ phi s θ w'
  rw [phi_val, phi_val]
  have h1 : (w:ℝ) ≤ w' := h
  have h2 : (rho s w:ℝ) ≤ rho s w' := rho_mono s h
  have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 θ.2.2)
  have := mul_le_mul_of_nonneg_left h2 θ.2.1
  linarith

lemma phi_zero : phi s 0 = id := by
  funext w; apply Subtype.ext; rw [phi_val]; simp

lemma phi_one : phi s 1 = rho s := by
  funext w; apply Subtype.ext; rw [phi_val]; simp

lemma abs_sub_I (a b : I) : |(a:ℝ) - b| ≤ 1 := by
  have h1 := a.2.1; have h2 := a.2.2; have h3 := b.2.1; have h4 := b.2.2
  rw [abs_le]; constructor <;> linarith

lemma phi_close (θ w : I) : |(phi s θ w : ℝ) - rho s w| ≤ 1 - θ := by
  rw [phi_val, show (1 - (θ:ℝ)) * w + θ * rho s w - rho s w = (1 - θ) * (w - rho s w) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.2 θ.2.2)]
  exact mul_le_of_le_one_right (sub_nonneg.2 θ.2.2) (abs_sub_I _ _)

lemma phi_lip (θ θ' w : I) : |(phi s θ w : ℝ) - phi s θ' w| ≤ |(θ:ℝ) - θ'| := by
  rw [phi_val, phi_val, show (1 - (θ:ℝ)) * w + θ * rho s w - ((1 - θ') * w + θ' * rho s w) =
    (θ - θ') * (rho s w - w) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_I _ _)

lemma phi_near : ∃ δ : ℝ, 0 < δ ∧ ∀ k (w : I), |(w:ℝ) - s k| < δ → ∀ θ,
    |(phi s θ w : ℝ) - s k| ≤ |(w:ℝ) - s k| := by
  obtain ⟨δ, h0, h⟩ := rho_near s
  refine ⟨δ, h0, fun k w hw θ => ?_⟩
  rw [phi_val, h k w hw, show (1 - (θ:ℝ)) * w + θ * s k - s k = (1 - θ) * (w - s k) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.2 θ.2.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [θ.2.1])

lemma phi_vol (θ : I) (hθ : (θ:ℝ) < 1) (E : Set I) :
    mE (phi s θ ⁻¹' E) ≤ (p+1:ℕ) * (ENNReal.ofReal ((1 - (θ:ℝ))⁻¹) * mE E) := by
  have h1 : (Subtype.val '' (phi s θ ⁻¹' E) : Set ℝ) ⊆
      ⋃ i : Fin (p+1), (fun w => (1 - (θ:ℝ)) * w) ⁻¹' ((fun v => v + θ * s i) ⁻¹' (Subtype.val '' E)) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := rho_mem s w
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    refine ⟨phi s θ w, hw, ?_⟩
    rw [phi_val, hi]
  refine (measure_mono h1).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have h2 : ∀ i : Fin (p+1), volume ((fun w => (1 - (θ:ℝ)) * w) ⁻¹'
      ((fun v => v + θ * s i) ⁻¹' (Subtype.val '' E))) = ENNReal.ofReal ((1 - (θ:ℝ))⁻¹) * mE E := by
    intro i
    have h3 : (0:ℝ) < 1 - θ := by linarith
    rw [Real.volume_preimage_mul_left h3.ne', measure_preimage_add_right, abs_of_pos (inv_pos.2 h3)]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end rho

/-- a monotone function changes on a small set -/
lemma tv (n : I → ℕ) (hn : Monotone n) (η : ℝ) :
    mE {v : I | ∃ v' : I, |(v:ℝ) - v'| ≤ η ∧ n v ≠ n v'} ≤ (n 1 : ℕ) * ENNReal.ofReal (2 * η) := by
  let c : Fin (n 1) → ℝ := fun j => sSup (Subtype.val '' {v | n v ≤ j})
  have key : ∀ v v' : I, (h : n v < n v') → ∃ j, (v:ℝ) ≤ c j ∧ c j ≤ v' := by
    intro v v' h
    refine ⟨⟨n v, h.trans_le (hn v'.2.2)⟩, ?_, ?_⟩
    · refine le_csSup ⟨1, ?_⟩ ⟨v, le_refl (n v), rfl⟩
      rintro _ ⟨u, _, rfl⟩; exact u.2.2
    · refine csSup_le ⟨_, v, le_refl (n v), rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      by_contra hc
      exact absurd (hn (show v' ≤ u from (not_le.1 hc).le)) (not_le.2 (lt_of_le_of_lt hu h))
  have h1 : {v : I | ∃ v' : I, |(v:ℝ) - v'| ≤ η ∧ n v ≠ n v'} ⊆
      ⋃ j : Fin (n 1), {v : I | c j - η ≤ v ∧ (v:ℝ) ≤ c j + η} := by
    rintro v ⟨v', hv, hne⟩
    obtain ⟨h2, h3⟩ := abs_le.1 hv
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨j, h4, h5⟩ := key v v' h
      exact Set.mem_iUnion.2 ⟨j, by constructor <;> linarith⟩
    · obtain ⟨j, h4, h5⟩ := key v' v h
      exact Set.mem_iUnion.2 ⟨j, by constructor <;> linarith⟩
  refine (mE_mono h1).trans ((mE_iUnion _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => mE_le (E := {v : I | c j - η ≤ v ∧ (v:ℝ) ≤ c j + η})
    (a := c j - η) (b := c j + η) fun v hv => hv).trans ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [show c j + η - (c j - η) = 2 * η by ring],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {K : PF}

def Tht (p : ℕ) (s : Fin (p+1) → I) (x : Xs K × I) : Xs K := pull (phi s x.2) (phi_mono s x.2) x.1

lemma Tht_one {p : ℕ} (s : Fin (p+1) → I) (x : Xs K) (hx : ∀ j, x ∈ Ug (s j)) :
    ∀ᶠ y in 𝓝 (x, (1:I)), Tht p s y = Tht p s (x, 1) := by
  obtain ⟨δ, h0, ε, hε, h⟩ := LC s x hx
  have h1 : ∀ᶠ y in 𝓝 (x, (1:I)), edist x y.1 < ε := by
    have : Tendsto (fun y : Xs K × I => edist x y.1) (𝓝 (x, 1)) (𝓝 (edist x x)) :=
      (continuous_const.edist continuous_fst).tendsto (x, (1:I))
    rw [edist_self] at this
    exact this.eventually_lt_const hε
  have h2 : ∀ᶠ y : Xs K × I in 𝓝 (x, (1:I)), 1 - (y.2:ℝ) < δ := by
    have : Tendsto (fun y : Xs K × I => 1 - (y.2:ℝ)) (𝓝 (x, 1)) (𝓝 (1 - ((1:I):ℝ))) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).tendsto (x, (1:I))
    rw [show 1 - ((1:I):ℝ) = 0 by simp] at this
    exact this.eventually_lt_const h0
  filter_upwards [h1, h2] with y hy1 hy2
  obtain ⟨y, θ⟩ := y
  obtain ⟨a1, _, a3⟩ := h y hy1
  choose i hi using rho_mem s
  have hr : rho s = s ∘ i := funext hi
  have e1 : y.n ∘ phi s θ = y.n ∘ (s ∘ i) := by
    funext w
    change y.n (phi s θ w) = y.n (s (i w))
    rw [a1 (i w) _ (by rw [← hi]; exact (phi_close s θ w).trans hy2.le),
      a1 (i w) _ (by simpa using h0.le)]
  have e2 : x.n ∘ phi s 1 = x.n ∘ (s ∘ i) := by rw [phi_one, hr]
  refine Xs.ext ?_ ?_
  · change y.n ∘ phi s θ = x.n ∘ phi s 1
    rw [e1, e2]
    funext w
    exact a1 (i w) _ (by simpa using h0.le)
  · change K.map (phi s θ) y.k = K.map (phi s 1) x.k
    rw [map_eq_of_n e1, map_eq_of_n e2, K.map_comp, K.map_comp, a3]

lemma edist_pull {x y : Xs K} {φ : I → I} {hφ : Monotone φ} {M : ℝ≥0∞} (h0 : M ≠ 0) (hM' : M ≠ ⊤)
    (hM : ∀ E, mE (φ ⁻¹' E) ≤ M * mE E) : edist (pull φ hφ x) (pull φ hφ y) ≤ M * edist x y := by
  rw [mul_comm, ← ENNReal.div_le_iff h0 hM']
  refine le_iInf₂ fun E hE => ?_
  rw [ENNReal.div_le_iff h0 hM', mul_comm]
  exact (edist_le (agr_pull hE φ hφ)).trans (hM E)

lemma phi_vol' {p : ℕ} (s : Fin (p+1) → I) (θ θ' : I) (hθ : (θ:ℝ) < 1) (h : (θ':ℝ) ≤ (1+θ)/2)
    (E : Set I) : mE (phi s θ' ⁻¹' E) ≤ ((p+1:ℕ) * ENNReal.ofReal (2 / (1 - (θ:ℝ)))) * mE E := by
  refine (phi_vol s θ' (by linarith) E).trans ?_
  rw [mul_assoc]
  gcongr
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma Tht_lt {p : ℕ} (s : Fin (p+1) → I) (x : Xs K) (θ : I) (hθ : (θ:ℝ) < 1) :
    ContinuousAt (Tht p s) (x, θ) := by
  set M : ℝ≥0∞ := (p+1:ℕ) * ENNReal.ofReal (2 / (1 - (θ:ℝ))) with hMdef
  have hM0 : M ≠ 0 := by
    refine mul_ne_zero (by simp) ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos two_pos (by linarith)
  have hM1 : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hg : Tendsto (fun y : Xs K × I => M * edist y.1 x +
      M * ((x.n 1 : ℕ) * ENNReal.ofReal (2 * |(y.2:ℝ) - θ|))) (𝓝 (x, θ)) (𝓝 0) := by
    have h1 : Tendsto (fun y : Xs K × I => edist y.1 x) (𝓝 (x, θ)) (𝓝 0) := by
      have := (continuous_fst.edist continuous_const : Continuous fun y : Xs K × I =>
        edist y.1 x).tendsto (x, θ)
      rwa [edist_self] at this
    have h2 : Tendsto (fun y : Xs K × I => ENNReal.ofReal (2 * |(y.2:ℝ) - θ|)) (𝓝 (x, θ)) (𝓝 0) := by
      have : Continuous fun y : Xs K × I => ENNReal.ofReal (2 * |(y.2:ℝ) - θ|) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs)
      have := this.tendsto (x, θ)
      simpa using this
    have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr hM1)
    have h4 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h2
      (Or.inr (ENNReal.natCast_ne_top (x.n 1)))) (Or.inr hM1)
    have h5 := h3.add h4
    simpa using h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  have h2 : ∀ᶠ y : Xs K × I in 𝓝 (x, θ), (y.2:ℝ) < (1 + θ)/2 := by
    have : Tendsto (fun y : Xs K × I => (y.2:ℝ)) (𝓝 (x, θ)) (𝓝 (θ:ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).tendsto (x, θ)
    exact this.eventually_lt_const (by linarith)
  filter_upwards [h2] with y hy
  obtain ⟨y, θ'⟩ := y
  refine (edist_triangle _ (Tht p s (x, θ')) _).trans (add_le_add ?_ ?_)
  · exact edist_pull hM0 hM1 (phi_vol' s θ θ' hθ hy.le)
  · refine (edist_le (agr_pull2 x (phi s θ') (phi s θ) (phi_mono s θ') (phi_mono s θ))).trans ?_
    refine le_trans (mE_mono (F := phi s θ ⁻¹'
      {v : I | ∃ v' : I, |(v:ℝ) - v'| ≤ |(θ':ℝ) - θ| ∧ x.n v ≠ x.n v'}) ?_) ?_
    · intro w hw
      exact ⟨phi s θ' w, by rw [abs_sub_comm (θ':ℝ)]; exact phi_lip s θ θ' w, fun h => hw h.symm⟩
    · refine (phi_vol' s θ θ hθ (by linarith) _).trans ?_
      gcongr
      exact tv x.n x.mono _

lemma IsCD_Xs : IsCD (X := Xs K) Ug Tht where
  cont := by
    rintro p s ⟨x, θ⟩ ⟨hx, _⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hθ : θ = 1
    · subst hθ
      exact tendsto_nhds_of_eventually_eq (Tht_one s x hx)
    · refine Tht_lt s x θ (lt_of_le_of_ne θ.2.2 fun h => hθ (Subtype.ext h))
  zero p s x _ := pull_id x _ _ (phi_zero s)
  mem p s x hx θ i := by
    obtain ⟨d, h0, h1, h2, h⟩ := (Ug_iff x (s i)).1 (hx i)
    obtain ⟨δ, h3, h4⟩ := phi_near s
    refine (Ug_iff _ _).2 ⟨min d (δ/2), lt_min h0 (by linarith), (min_le_left _ _).trans h1, ?_, ?_⟩
    · have := min_le_left d (δ/2); linarith
    · intro v hv
      have e : ∀ v : I, |(v:ℝ) - s i| ≤ min d (δ/2) → x.n (phi s θ v) = x.n (s i) := fun v hv =>
        h _ ((h4 i v (by have := hv.trans (min_le_right _ _); linarith) θ).trans
          (hv.trans (min_le_left _ _)))
      change x.n (phi s θ v) = x.n (phi s θ (s i))
      rw [e v hv, e (s i) (by simp; exact ⟨h0.le, by linarith⟩)]
  lc p s x hx := by
    have h := Tht_one s x hx
    exact (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually h

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

instance mfInst (K : MF) (S : Type) : MulOneClass (K.toPF.obj S) where
  one := K.one S
  mul := K.mul
  one_mul := K.one_mul
  mul_one := K.mul_one

lemma mf_map_mul (K : MF) {S T : Type} (f : S → T) (k k' : K.toPF.obj T) :
    K.map f (k * k') = K.map f k * K.map f k' := K.map_mul f k k'
lemma mf_map_one (K : MF) {S T : Type} (f : S → T) :
    K.map f (1 : K.toPF.obj T) = 1 := K.map_one f

instance xsOne (K : MF) : One (Xs K.toPF) where
  one := ⟨fun _ => 0, 1, fun _ _ _ => le_rfl, ⟨1, (mf_map_one K _).symm⟩⟩

lemma fac_mul (K : MF) (x y : Xs K.toPF) : ∃ k', x.k * y.k = K.map (fun v => x.n v + y.n v) k' := by
  have h : ∀ v w, x.n v + y.n v = x.n w + y.n w → x.n v = x.n w ∧ y.n v = y.n w := by
    intro v w h
    rcases le_total v w with h' | h' <;>
    · have := x.mono h'; have := y.mono h'; omega
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff (f := fun v => x.n v + y.n v) x.n).1
    (fun v w e => (h v w e).1)
  obtain ⟨g', hg'⟩ := (Function.factorsThrough_iff (f := fun v => x.n v + y.n v) y.n).1
    (fun v w e => (h v w e).2)
  obtain ⟨a, ha⟩ := x.fac
  obtain ⟨b, hb⟩ := y.fac
  refine ⟨K.map g a * K.map g' b, ?_⟩
  rw [mf_map_mul, ← K.map_comp, ← K.map_comp, ← hg, ← hg', ha, hb]

instance xsMul (K : MF) : Mul (Xs K.toPF) where
  mul x y := ⟨fun v => x.n v + y.n v, x.k * y.k, fun _ _ h => add_le_add (x.mono h) (y.mono h),
    fac_mul K x y⟩

instance xsMOC (K : MF) : MulOneClass (Xs K.toPF) where
  one_mul x := Xs.ext (funext fun _ => zero_add _) (one_mul x.k)
  mul_one x := Xs.ext (funext fun _ => add_zero _) (mul_one x.k)

lemma agr_mul {K : MF} {E F : Set I} {x y x' y' : Xs K.toPF} (h : agr E x y) (h' : agr F x' y') :
    agr (E ∪ F) (x * x') (y * y') := by
  have h1 := agr_mono (Set.subset_union_left (t := F)) h
  have h2 := agr_mono (Set.subset_union_right (s := E)) h'
  refine ⟨fun v hv => congrArg₂ (· + ·) (h1.1 v hv) (h2.1 v hv), ?_⟩
  change K.map _ (x.k * x'.k) = K.map _ (y.k * y'.k)
  rw [mf_map_mul, mf_map_mul, h1.2, h2.2]

lemma edist_mul {K : MF} (x y x' y' : Xs K.toPF) :
    edist (x * x') (y * y') ≤ edist x y + edist x' y' := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hε' : (0:ℝ≥0∞) < (ε/2 : NNReal) := by
    have := half_pos hε; exact_mod_cast this
  obtain ⟨E, hE, hE'⟩ := edist_lt (ENNReal.lt_add_right (ne_top_of_le_ne_top htop.ne le_self_add) hε'.ne')
  obtain ⟨F, hF, hF'⟩ := edist_lt (ENNReal.lt_add_right (ne_top_of_le_ne_top htop.ne le_add_self) hε'.ne')
  refine (edist_le (agr_mul hE hF)).trans ((mE_union E F).trans ((add_le_add hE'.le hF'.le).trans ?_))
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

instance xsCM (K : MF) : ContinuousMul (Xs K.toPF) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, x'⟩
    rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
    have h1 : Tendsto (fun y : Xs K.toPF × Xs K.toPF => edist y.1 x + edist y.2 x') (𝓝 (x, x'))
        (𝓝 0) := by
      have := ((continuous_fst.edist continuous_const).add (continuous_snd.edist continuous_const) :
        Continuous fun y : Xs K.toPF × Xs K.toPF => edist y.1 x + edist y.2 x').tendsto (x, x')
      have e : edist x x + edist x' x' = 0 := by simp
      rwa [← e]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) (fun y => edist_mul y.1 x y.2 x')

/-- free abelian version -/
def LF (K : MF) : MF where
  obj S := MonoidAlgebra ℤ (K.toPF.obj S)
  map f x := MonoidAlgebra.mapDomain (K.map f) x
  map_id {S} k := by
    have : (K.map id : K.toPF.obj S → K.toPF.obj S) = id := funext K.map_id
    rw [this]; ext; simp [MonoidAlgebra.mapDomain]
  map_comp {S T V} f g k := by
    have : (K.map (f ∘ g) : K.toPF.obj V → K.toPF.obj S) = K.map g ∘ K.map f := funext (K.map_comp f g)
    rw [this]; simp [MonoidAlgebra.mapDomain, Finsupp.mapDomain_comp]
  one S := 1
  mul x y := x * y
  one_mul := one_mul
  mul_one := mul_one
  map_one {S T} f := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, mf_map_one]; rfl
  map_mul {S T} f k k' := MonoidAlgebra.mapDomain_mul
    (⟨⟨K.map f, mf_map_one K f⟩, mf_map_mul K f⟩ : K.toPF.obj T →* K.toPF.obj S) k k'

/-- the counterexample map -/
def fL (K : MF) : C(Xs K.toPF, Xs (LF K).toPF) where
  toFun x := ⟨x.n, (MonoidAlgebra.single x.k 1 : MonoidAlgebra ℤ (K.toPF.obj I)), x.mono, by
    obtain ⟨k', hk⟩ := x.fac
    refine ⟨(MonoidAlgebra.single k' 1 : MonoidAlgebra ℤ (K.toPF.obj ℕ)), ?_⟩
    refine Eq.trans ?_ (MonoidAlgebra.mapDomain_single).symm
    rw [hk]⟩
  continuous_toFun := by
    refine LipschitzWith.continuous (K := 1) fun x y => ?_
    rw [ENNReal.coe_one, one_mul]
    refine le_iInf₂ fun E hE => edist_le ⟨hE.1, ?_⟩
    refine Eq.trans (MonoidAlgebra.mapDomain_single) (Eq.trans ?_ (MonoidAlgebra.mapDomain_single).symm)
    rw [hE.2]

lemma fL_mul (K : MF) (x y : Xs K.toPF) : fL K (x * y) = fL K x * fL K y := by
  refine Xs.ext rfl ?_
  refine Eq.symm (Eq.trans (MonoidAlgebra.single_mul_single (R := ℤ) x.k y.k 1 1) ?_)
  rw [one_mul]; rfl

lemma fL_one (K : MF) : fL K 1 = 1 := Xs.ext rfl rfl

open Classical in
def Rn {K : PF} (n : I → ℕ) (hn : Monotone n) : (K.obj I →₀ ℤ) →ₗ[ℤ] (Xs K →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun k => if h : ∃ k' : K.obj ℕ, k = K.map n k' then
    Finsupp.single ⟨n, k, hn, h⟩ 1 else 0)

lemma Rn_single {K : PF} (x : Xs K) : Rn x.n x.mono (Finsupp.single x.k 1) = Finsupp.single x 1 := by
  unfold Rn
  rw [Finsupp.linearCombination_single, one_smul, dif_pos x.fac]

lemma Rn_supp {K : PF} (n : I → ℕ) (hn : Monotone n) (c : K.obj I →₀ ℤ) :
    ∀ x ∈ (Rn n hn c).support, x.n = n := by
  have h : Rn n hn c ∈ Finsupp.supported ℤ ℤ {x : Xs K | x.n = n} := by
    refine map_mem_supported Set.univ _ _ (fun k _ => ?_) c (by simp [Finsupp.mem_supported])
    unfold Rn
    rw [Finsupp.linearCombination_single, one_smul]
    split_ifs with hk
    · exact Finsupp.single_mem_supported ℤ 1 rfl
    · exact Submodule.zero_mem _
  exact fun x hx => (Finsupp.mem_supported ℤ _).1 h hx

lemma Rn_pull {K : PF} (n : I → ℕ) (hn : Monotone n) (φ : I → I) (hφ : Monotone φ) (c : K.obj ℕ →₀ ℤ) :
    Finsupp.lmapDomain ℤ ℤ (pull φ hφ) (Rn n hn (Finsupp.lmapDomain ℤ ℤ (K.map n) c)) =
      Rn (n ∘ φ) (hn.comp hφ)
        (Finsupp.lmapDomain ℤ ℤ (K.map φ) (Finsupp.lmapDomain ℤ ℤ (K.map n) c)) := by
  have : Finsupp.lmapDomain ℤ ℤ (pull φ hφ) ∘ₗ Rn n hn ∘ₗ Finsupp.lmapDomain ℤ ℤ (K.map n) =
      Rn (n ∘ φ) (hn.comp hφ) ∘ₗ
        Finsupp.lmapDomain ℤ ℤ (K.map φ) ∘ₗ Finsupp.lmapDomain ℤ ℤ (K.map n) := by
    ext k : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    let x : Xs K := ⟨n, K.map n k, hn, k, rfl⟩
    have h1 : Rn n hn (Finsupp.single (K.map n k) 1) = Finsupp.single x 1 := Rn_single x
    have h2 : Rn (n ∘ φ) (hn.comp hφ) (Finsupp.single (K.map φ (K.map n k)) 1) =
      Finsupp.single (pull φ hφ x) 1 := Rn_single (pull φ hφ x)
    rw [h1, h2, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun this c

theorem fL_inj (K : MF) (q : ℕ) (z : Ch (q+1) (Xs K.toPF)) (h0 : bd q z = 0)
    (w : Ch (q+2) (Xs (LF K).toPF)) (h : cm (fL K) z = bd (q+1) w) : ∃ u, z = bd (q+1) u := by
  refine full_inj (Ω := I) (U := Ug) (U' := Ug) Ug_open Ug_open Ug_cover Ug_cover (fL K)
    (fun x s h => h) IsCD_Xs IsCD_Xs
    (fun y => Rn y.n y.mono (MonoidAlgebra.coeff (y.k : MonoidAlgebra ℤ (K.toPF.obj I))))
    (fun x => Rn_single x) ?_ ?_ q z h0 w h
  · rintro y s ⟨a, b, ha, hb, hab⟩ x hx
    have := Rn_supp _ _ _ x hx
    exact ⟨a, b, ha, hb, by rw [this, hab]⟩
  · rintro p s y -
    obtain ⟨c, hc⟩ := y.fac
    have h1 : MonoidAlgebra.coeff (y.k : MonoidAlgebra ℤ (K.toPF.obj I)) =
      Finsupp.lmapDomain ℤ ℤ (K.map y.n) (MonoidAlgebra.coeff (c : MonoidAlgebra ℤ (K.toPF.obj ℕ))) := by
      rw [hc]; rfl
    refine Eq.trans ?_ (Eq.trans (Rn_pull y.n y.mono (phi s 1) (phi_mono s 1) (MonoidAlgebra.coeff c)) ?_)
    · rw [h1]; rfl
    · rw [← h1]; rfl

open OMA.S_mo_435612 in
theorem fL_kernel (K : MF) : FiniteTotalKernel (fL K) := by
  unfold FiniteTotalKernel
  have h : AddMonoidHom.ker (DirectSum.map
      (fun k : ℕ => ((IntegralHomology k).map (TopCat.ofHom (fL K))).hom)) = ⊥ := by
    rw [AddMonoidHom.ker_eq_bot_iff]
    intro a b hab
    refine DFinsupp.ext fun n => ?_
    refine sing_inj (fL K) (fL_inj K) n ?_
    have := DFunLike.congr_fun hab n
    exact this
  rw [h]
  exact ⟨∅, by simp⟩

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

structure NT (K K' : PF) where
  app : ∀ {S : Type}, K.obj S → K'.obj S
  nat : ∀ {S T : Type} (f : S → T) (k : K.obj T), K'.map f (app k) = app (K.map f k)

def NT.push {K K' : PF} (η : NT K K') : C(Xs K, Xs K') where
  toFun x := ⟨x.n, η.app x.k, x.mono, by
    obtain ⟨k', hk⟩ := x.fac
    exact ⟨η.app k', by rw [hk, η.nat]⟩⟩
  continuous_toFun := by
    refine LipschitzWith.continuous (K := 1) fun x y => ?_
    rw [ENNReal.coe_one, one_mul]
    refine le_iInf₂ fun E hE => edist_le ⟨hE.1, ?_⟩
    change K'.map _ (η.app x.k) = K'.map _ (η.app y.k)
    rw [η.nat, η.nat, hE.2]

variable {J : Type} [Fintype J]

def bt (P : J → ℝ) (w : I) : J → Bool := fun j => decide (P j ≤ w)

def ns (Q : J → ℝ) (w : I) : ℕ := ∑ j, if Q j ≤ w then 1 else 0

lemma ns_mono (Q : J → ℝ) : Monotone (ns Q) := by
  intro w w' h
  refine Finset.sum_le_sum fun j _ => ?_
  have h' : (w:ℝ) ≤ w' := h
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h') h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma ns_bt (Q : J → ℝ) (w w' : I) (h : ns Q w = ns Q w') : bt Q w = bt Q w' := by
  wlog hw : w ≤ w' generalizing w w'
  · exact (this w' w h.symm (le_of_not_ge hw)).symm
  have hw' : (w:ℝ) ≤ w' := hw
  have h1 : ∀ j ∈ Finset.univ, (if Q j ≤ w then 1 else 0) ≤ if Q j ≤ w' then 1 else 0 := by
    intro j _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hw') h2
    · exact Nat.zero_le _
    · exact le_rfl
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 h
  funext j
  have h3 := h2 j (Finset.mem_univ j)
  unfold bt
  rw [decide_eq_decide]
  by_cases h4 : Q j ≤ w
  · exact ⟨fun _ => h4.trans hw', fun _ => h4⟩
  · rw [if_neg h4] at h3
    refine ⟨fun h => absurd h h4, fun h => ?_⟩
    rw [if_pos h] at h3
    exact absurd h3 zero_ne_one

variable {K : PF}

def IsCst (K : PF) (k : K.obj I) : Prop := ∃ c : K.obj Unit, k = K.map (fun _ => ()) c

lemma stp_fac (κ : K.obj (J → Bool)) (P Q : J → ℝ) (h : Q = P ∨ IsCst K (K.map (bt P) κ)) :
    ∃ k', K.map (bt P) κ = K.map (ns Q) k' := by
  rcases h with rfl | ⟨c, hc⟩
  · obtain ⟨g, hg⟩ := (Function.factorsThrough_iff (f := ns Q) (bt Q)).1 (fun v w e => ns_bt Q v w e)
    exact ⟨K.map g κ, by rw [← K.map_comp, ← hg]⟩
  · exact ⟨K.map (fun _ => ()) c, by rw [hc, ← K.map_comp]⟩

def stp (κ : K.obj (J → Bool)) (P Q : J → ℝ) (h : Q = P ∨ IsCst K (K.map (bt P) κ)) : Xs K :=
  ⟨ns Q, K.map (bt P) κ, ns_mono Q, stp_fac κ P Q h⟩

def btw (a b : ℝ) : Set I := {v | min a b ≤ v ∧ (v:ℝ) ≤ max a b}

lemma btw_le (a b : ℝ) : mE (btw a b) ≤ ENNReal.ofReal |a - b| := by
  refine (mE_le (fun v hv => hv)).trans ?_
  rw [max_sub_min_eq_abs]
  rw [abs_sub_comm]

lemma btw_iff {a b : ℝ} {v : I} (h : v ∉ btw a b) : a ≤ v ↔ b ≤ v := by
  unfold btw at h
  simp only [Set.mem_ofPred_eq, not_and_or, not_le, lt_min_iff, max_lt_iff] at h
  rcases h with h | h
  · exact ⟨fun h' => absurd h.1 (not_lt.2 h'), fun h' => absurd h.2 (not_lt.2 h')⟩
  · exact ⟨fun _ => h.2.le, fun _ => h.1.le⟩

lemma stp_edist (κ : K.obj (J → Bool)) (P Q P' Q' : J → ℝ) (h) (h') :
    edist (stp κ P Q h) (stp κ P' Q' h') ≤
      ∑ j, ENNReal.ofReal |P j - P' j| + ∑ j, ENNReal.ofReal |Q j - Q' j| := by
  have hE : agr ((⋃ j, btw (P j) (P' j)) ∪ ⋃ j, btw (Q j) (Q' j)) (stp κ P Q h) (stp κ P' Q' h') := by
    constructor
    · intro v hv
      refine Finset.sum_congr rfl fun j _ => ?_
      have : v ∉ btw (Q j) (Q' j) := fun hj => hv (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
      simp only [btw_iff this]
    · change K.map _ (K.map _ κ) = K.map _ (K.map _ κ)
      rw [← K.map_comp, ← K.map_comp]
      congr 1
      funext ⟨v, hv⟩ j
      have : v ∉ btw (P j) (P' j) := fun hj => hv (Or.inl (Set.mem_iUnion.2 ⟨j, hj⟩))
      simp only [Function.comp, bt, btw_iff this]
  refine (edist_le hE).trans ((mE_union _ _).trans (add_le_add ?_ ?_))
  · exact (mE_iUnion _).trans (Finset.sum_le_sum fun j _ => btw_le _ _)
  · exact (mE_iUnion _).trans (Finset.sum_le_sum fun j _ => btw_le _ _)

lemma stp_cont {T : Type} [TopologicalSpace T] (κ : K.obj (J → Bool)) (P Q : T → J → ℝ)
    (hP : ∀ j, Continuous fun t => P t j) (hQ : ∀ j, Continuous fun t => Q t j)
    (h : ∀ t, Q t = P t ∨ IsCst K (K.map (bt (P t)) κ)) :
    Continuous fun t => stp κ (P t) (Q t) (h t) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hg : Continuous fun t' => ∑ j, ENNReal.ofReal |P t' j - P t j| +
      ∑ j, ENNReal.ofReal |Q t' j - Q t j| := by
    refine Continuous.add ?_ ?_ <;> refine continuous_finsetSum _ fun j _ => ?_
    · exact ENNReal.continuous_ofReal.comp ((hP j).sub continuous_const).abs
    · exact ENNReal.continuous_ofReal.comp ((hQ j).sub continuous_const).abs
  have hg' := hg.tendsto t
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero, Finset.sum_const_zero, add_zero] at hg'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg'
    (fun _ => zero_le) (fun t' => stp_edist κ _ _ _ _ _ _)

lemma ns_zero {Q : J → ℝ} (h : ∀ j, 1 < Q j) : ns Q = fun _ => 0 := by
  funext w
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  have := h j; have := w.2.2; linarith

lemma stp_good (κ : K.obj (J → Bool)) (P Q : J → ℝ) (h) (s : I) (h0 : (0:ℝ) < s) (h1 : (s:ℝ) < 1)
    (hs : ∀ j, Q j ≠ s) : stp κ P Q h ∈ Ug s := by
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ < |Q j - s| := by
    by_cases hJ : Nonempty J
    · refine ⟨(Finset.univ.inf' Finset.univ_nonempty fun j => |Q j - s|)/2, ?_, fun j => ?_⟩
      · refine half_pos ?_
        rw [Finset.lt_inf'_iff]
        exact fun j _ => abs_pos.2 (sub_ne_zero.2 (hs j))
      · have h2 := Finset.inf'_le (fun j => |Q j - s|) (Finset.mem_univ j)
        have h3 : 0 < |Q j - s| := abs_pos.2 (sub_ne_zero.2 (hs j))
        linarith
    · exact ⟨1, one_pos, fun j => absurd ⟨j⟩ hJ⟩
  obtain ⟨δ, hδ, hd⟩ := hd
  have hm : 0 < min δ (min s (1 - s)) := lt_min hδ (lt_min h0 (by linarith))
  have hm1 := min_le_left δ (min (s:ℝ) (1 - s))
  have hm2 := (min_le_right δ (min (s:ℝ) (1 - s))).trans (min_le_left _ _)
  have hm3 := (min_le_right δ (min (s:ℝ) (1 - s))).trans (min_le_right _ _)
  set m := min δ (min (s:ℝ) (1 - s))
  refine (Ug_iff _ _).2 ⟨m, hm, hm2, by linarith, fun v hv => ?_⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := hd j
  have h3 := abs_le.1 (hv.trans hm1)
  have : Q j ≤ v ↔ Q j ≤ s := by
    rcases lt_abs.1 h2 with h4 | h4
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
  simp only [this]

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

def l4 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 1
def Mm (x y x' y' : ZMod 2) : ZMod 4 := l4 x * l4 y' + 2 * (l4 x * l4 x' * l4 y + l4 x' * l4 y * l4 y')
def c2 (b : Bool) : ZMod 2 := if b then 1 else 0
def c4 (b : Bool) : ZMod 4 := if b then 1 else 0

structure KO (S : Type) where
  g : S → S → ZMod 2
  y : S → S → S → ZMod 4
  hg : ∀ a b c, g a c = g a b + g b c
  hy : ∀ a b c d, y b c d - y a c d + y a b d - y a b c = 2 * l4 (g a b) * l4 (g b c) * l4 (g c d)

theorem KO.ext {S : Type} : ∀ {x y : KO S}, x.g = y.g → x.y = y.y → x = y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl => rfl

lemma Mm_key : ∀ x y z x' y' z' : ZMod 2,
    Mm y z y' z' - Mm (x+y) z (x'+y') z' + Mm x (y+z) x' (y'+z') - Mm x y x' y' +
      2 * l4 x * l4 y * l4 z + 2 * l4 x' * l4 y' * l4 z' = 2 * l4 (x+x') * l4 (y+y') * l4 (z+z') := by
  decide

lemma Mm_left : ∀ x y : ZMod 2, Mm 0 0 x y = 0 := by decide
lemma Mm_right : ∀ x y : ZMod 2, Mm x y 0 0 = 0 := by decide

def KE : MF where
  obj S := KO S
  map f k := ⟨fun a b => k.g (f a) (f b), fun a b c => k.y (f a) (f b) (f c),
    fun _ _ _ => k.hg _ _ _, fun _ _ _ _ => k.hy _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl
  one S := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  mul k k' := ⟨fun a b => k.g a b + k'.g a b,
    fun a b c => k.y a b c + k'.y a b c + Mm (k.g a b) (k.g b c) (k'.g a b) (k'.g b c),
    fun a b c => by rw [k.hg a b c, k'.hg a b c]; ring,
    fun a b c d => by
      have h := Mm_key (k.g a b) (k.g b c) (k.g c d) (k'.g a b) (k'.g b c) (k'.g c d)
      rw [← k.hg a b c, ← k'.hg a b c, ← k.hg b c d, ← k'.hg b c d] at h
      linear_combination h + k.hy a b c d + k'.hy a b c d⟩
  one_mul k := by
    refine KO.ext (funext₂ fun a b => zero_add _) (funext fun a => funext₂ fun b c => ?_)
    change 0 + k.y a b c + Mm 0 0 _ _ = _
    rw [Mm_left]; ring
  mul_one k := by
    refine KO.ext (funext₂ fun a b => add_zero _) (funext fun a => funext₂ fun b c => ?_)
    change k.y a b c + 0 + Mm _ _ 0 0 = _
    rw [Mm_right]; ring
  map_one _ := rfl
  map_mul _ _ _ := rfl

variable {S T : Type}

def uu (b : S → Bool) : KE.toPF.obj S :=
  (⟨fun s t => c2 (b s) + c2 (b t),
    fun s t v => 2 * c4 (b s) * l4 (c2 (b s) + c2 (b t)) * l4 (c2 (b t) + c2 (b v)),
    fun s t v => (by decide : ∀ x y z : Bool, c2 x + c2 z = c2 x + c2 y + (c2 y + c2 z)) _ _ _,
    fun s t v w => (by decide : ∀ x y z t : Bool,
      2 * c4 y * l4 (c2 y + c2 z) * l4 (c2 z + c2 t) - 2 * c4 x * l4 (c2 x + c2 z) * l4 (c2 z + c2 t)
      + 2 * c4 x * l4 (c2 x + c2 y) * l4 (c2 y + c2 t) - 2 * c4 x * l4 (c2 x + c2 y) * l4 (c2 y + c2 z)
      = 2 * l4 (c2 x + c2 y) * l4 (c2 y + c2 z) * l4 (c2 z + c2 t)) _ _ _ _⟩ : KO S)

def ee (b b' : S → Bool) : KE.toPF.obj S :=
  (⟨fun _ _ => 0,
    fun s t v => - ((c4 (b t) - c4 (b s)) * (c4 (b' v) - c4 (b' t))),
    fun _ _ _ => rfl,
    fun s t v w => by
      change _ = 2 * 0 * 0 * 0
      ring⟩ : KO S)

def ddy (x y z x' y' z' : Bool) : ZMod 4 :=
  Mm (c2 x' + c2 y') (c2 y' + c2 z') (c2 x + c2 y) (c2 y + c2 z) -
    Mm (c2 x + c2 y) (c2 y + c2 z) (c2 x' + c2 y') (c2 y' + c2 z')

lemma ddy_cocycle : ∀ x y z t x' y' z' t' : Bool,
    ddy y z t y' z' t' - ddy x z t x' z' t' + ddy x y t x' y' t' - ddy x y z x' y' z' = 0 := by
  decide

def dd (b b' : S → Bool) : KE.toPF.obj S :=
  (⟨fun _ _ => 0,
    fun s t v => ddy (b s) (b t) (b v) (b' s) (b' t) (b' v),
    fun _ _ _ => rfl,
    fun s t v w => (ddy_cocycle _ _ _ _ _ _ _ _).trans (by change _ = 2 * 0 * 0 * 0; ring)⟩ : KO S)

lemma uu_map (f : S → T) (b : T → Bool) : KE.map f (uu b) = uu (b ∘ f) := rfl
lemma ee_map (f : S → T) (b b' : T → Bool) : KE.map f (ee b b') = ee (b ∘ f) (b' ∘ f) := rfl
lemma dd_map (f : S → T) (b b' : T → Bool) : KE.map f (dd b b') = dd (b ∘ f) (b' ∘ f) := rfl

lemma uu_cst (e : Bool) : uu (fun _ : S => e) = 1 := by
  refine KO.ext (funext₂ fun a b => ?_) (funext fun a => funext₂ fun b c => ?_)
  · exact (by decide : ∀ e, c2 e + c2 e = 0) e
  · exact (by decide : ∀ e, 2 * c4 e * l4 (c2 e + c2 e) * l4 (c2 e + c2 e) = 0) e

lemma ee_cst (b : S → Bool) (e : Bool) : ee (fun _ => e) b = 1 := by
  refine KO.ext rfl (funext fun a => funext₂ fun b c => ?_)
  change -((c4 e - c4 e) * _) = 0
  ring

lemma ee_cst' (b : S → Bool) (e : Bool) : ee b (fun _ => e) = 1 := by
  refine KO.ext rfl (funext fun a => funext₂ fun b c => ?_)
  change -(_ * (c4 e - c4 e)) = 0
  ring

lemma dd_cst (b : S → Bool) (e : Bool) : dd (fun _ => e) b = 1 := by
  refine KO.ext rfl (funext fun a => funext₂ fun b c => ?_)
  exact (by decide : ∀ e x y z, ddy e e e x y z = 0) e _ _ _

lemma dd_cst' (b : S → Bool) (e : Bool) : dd b (fun _ => e) = 1 := by
  refine KO.ext rfl (funext fun a => funext₂ fun b c => ?_)
  exact (by decide : ∀ e x y z, ddy x y z e e e = 0) e _ _ _

lemma uu_sq (b : S → Bool) : uu b * uu b = ee b b := by
  refine KO.ext (funext₂ fun s t => ?_) (funext fun s => funext₂ fun t v => ?_)
  · exact (by decide : ∀ x y : Bool, c2 x + c2 y + (c2 x + c2 y) = 0) _ _
  · exact (by decide : ∀ x y z : Bool, 2 * c4 x * l4 (c2 x + c2 y) * l4 (c2 y + c2 z) +
      2 * c4 x * l4 (c2 x + c2 y) * l4 (c2 y + c2 z) + Mm (c2 x + c2 y) (c2 y + c2 z) (c2 x + c2 y) (c2 y + c2 z)
      = - ((c4 y - c4 x) * (c4 z - c4 y))) _ _ _

lemma uu_comm (b b' : S → Bool) : (uu b * uu b') * dd b b' = uu b' * uu b := by
  refine KO.ext (funext₂ fun s t => ?_) (funext fun s => funext₂ fun t v => ?_)
  · change (c2 (b s) + c2 (b t)) + (c2 (b' s) + c2 (b' t)) + 0 = (c2 (b' s) + c2 (b' t)) + (c2 (b s) + c2 (b t))
    ring
  · change (uu b).y s t v + (uu b').y s t v + Mm (c2 (b s) + c2 (b t)) (c2 (b t) + c2 (b v)) 
      (c2 (b' s) + c2 (b' t)) (c2 (b' t) + c2 (b' v)) + ddy (b s) (b t) (b v) (b' s) (b' t) (b' v) + Mm _ _ 0 0 =
      (uu b').y s t v + (uu b).y s t v + Mm (c2 (b' s) + c2 (b' t)) (c2 (b' t) + c2 (b' v)) 
      (c2 (b s) + c2 (b t)) (c2 (b t) + c2 (b v))
    rw [Mm_right]; unfold ddy; ring

/-- group ring element -/
def gr (k : KE.toPF.obj S) : MonoidAlgebra ℤ (KE.toPF.obj S) := MonoidAlgebra.single k 1

lemma gr_mul (k k' : KE.toPF.obj S) : gr k * gr k' = gr (k * k') := by
  unfold gr; rw [MonoidAlgebra.single_mul_single, one_mul]
lemma gr_one : gr (1 : KE.toPF.obj S) = 1 := rfl

def UU (b : S → Bool) : MonoidAlgebra ℤ (KE.toPF.obj S) := gr (uu b) - 1
def NN (b b' : S → Bool) : MonoidAlgebra ℤ (KE.toPF.obj S) := gr (ee b b') - 1 - UU b * UU b'
def bor (b b' : S → Bool) : S → Bool := fun s => b s || b' s
def band (b b' : S → Bool) : S → Bool := fun s => b s && b' s
def WW (b1 b2 b3 b4 : S → Bool) : MonoidAlgebra ℤ (KE.toPF.obj S) :=
  NN b1 b3 * UU b2 - UU (bor b1 b2) * UU (band b3 b4) - UU (band b3 b4) * UU (bor b1 b2)
def ll (b1 b2 b3 b4 : S → Bool) : MonoidAlgebra ℤ (KE.toPF.obj S) :=
  1 - WW b1 b2 b3 b4 - (gr (uu b3 * uu b4) - 1) * (gr (dd b1 b2) - 1)

lemma UU_cst (e : Bool) : UU (fun _ : S => e) = 0 := by unfold UU; rw [uu_cst, gr_one, sub_self]
lemma NN_cst (b : S → Bool) (e : Bool) : NN (fun _ => e) b = 0 := by
  unfold NN; rw [ee_cst, UU_cst, gr_one, sub_self, zero_mul, sub_zero]
lemma NN_cst' (b : S → Bool) (e : Bool) : NN b (fun _ => e) = 0 := by
  unfold NN; rw [ee_cst', UU_cst, gr_one, sub_self, mul_zero, sub_zero]

lemma ll_1 (b2 b3 b4 : S → Bool) : ll (fun _ => true) b2 b3 b4 = 1 := by
  have h : bor (fun _ => true) b2 = fun _ => true := rfl
  unfold ll WW
  rw [NN_cst, dd_cst, h, UU_cst, gr_one]; simp
lemma ll_2 (b1 b3 b4 : S → Bool) : ll b1 (fun _ => true) b3 b4 = 1 := by
  have h : bor b1 (fun _ => true) = fun _ => true := funext fun s => Bool.or_true _
  unfold ll WW
  rw [dd_cst', h, UU_cst, gr_one]; simp
lemma ll_3 (b2 b4 : S → Bool) : ll (fun _ => false) b2 (fun _ => false) b4 = 1 := by
  have h : band (fun _ => false) b4 = fun _ => false := rfl
  unfold ll WW
  rw [NN_cst, dd_cst, h, UU_cst, gr_one]; simp
lemma ll_4 (b1 b3 : S → Bool) : ll b1 (fun _ => false) b3 (fun _ => false) = 1 := by
  have h : band b3 (fun _ => false) = fun _ => false := funext fun s => Bool.and_false _
  unfold ll WW
  rw [dd_cst', h, UU_cst, gr_one]; simp
lemma ll_5 (b1 b2 : S → Bool) : ll b1 b2 (fun _ => false) (fun _ => false) = 1 := by
  have h : band (fun _ : S => false) (fun _ => false) = fun _ => false := rfl
  unfold ll WW
  rw [NN_cst', h, UU_cst, uu_cst, one_mul, gr_one]; simp

lemma UU_mul (b b' : S → Bool) : UU b * UU b' = gr (uu b * uu b') - gr (uu b) - gr (uu b') + 1 := by
  unfold UU
  simp only [mul_sub, sub_mul, mul_one, one_mul, gr_mul]
  abel

lemma ll_0 (b1 b2 : S → Bool) (h : (∀ s, b1 s = true → b2 s = true) ∨ (∀ s, b2 s = true → b1 s = true)) :
    ll b1 b2 b1 b2 = gr (dd b1 b2) := by
  have hN : NN b1 b1 = UU b1 + UU b1 := by
    unfold NN
    rw [UU_mul, uu_sq]; unfold UU; abel
  have hW : UU (bor b1 b2) * UU (band b1 b2) + UU (band b1 b2) * UU (bor b1 b2) =
      UU b1 * UU b2 + UU b2 * UU b1 := by
    rcases h with h | h
    · have h1 : bor b1 b2 = b2 := by
        funext s; unfold bor; specialize h s; cases h1 : b1 s <;> cases h2 : b2 s <;> simp_all
      have h2 : band b1 b2 = b1 := by
        funext s; unfold band; specialize h s; cases h1 : b1 s <;> cases h2 : b2 s <;> simp_all
      rw [h1, h2, add_comm]
    · have h1 : bor b1 b2 = b1 := by
        funext s; unfold bor; specialize h s; cases h1 : b1 s <;> cases h2 : b2 s <;> simp_all
      have h2 : band b1 b2 = b2 := by
        funext s; unfold band; specialize h s; cases h1 : b1 s <;> cases h2 : b2 s <;> simp_all
      rw [h1, h2]
  unfold ll WW
  rw [sub_sub (NN b1 b1 * UU b2), hW, hN, add_mul, UU_mul, UU_mul]
  simp only [mul_sub, sub_mul, mul_one, one_mul, gr_mul, uu_comm]
  abel

/-- naturality -/
def mpp (f : S → T) : MonoidAlgebra ℤ (KE.toPF.obj T) →ₙ+* MonoidAlgebra ℤ (KE.toPF.obj S) where
  toFun x := MonoidAlgebra.mapDomain (KE.map f) x
  map_mul' x y := (LF KE).map_mul f x y
  map_zero' := MonoidAlgebra.mapDomain_zero _
  map_add' x y := MonoidAlgebra.mapDomain_add _ x y

lemma mpp_one (f : S → T) : mpp f 1 = 1 := (LF KE).map_one f
lemma mpp_gr (f : S → T) (k : KE.toPF.obj T) : mpp f (gr k) = gr (KE.map f k) :=
  MonoidAlgebra.mapDomain_single

lemma ll_map (f : S → T) (b1 b2 b3 b4 : T → Bool) :
    mpp f (ll b1 b2 b3 b4) = ll (b1 ∘ f) (b2 ∘ f) (b3 ∘ f) (b4 ∘ f) := by
  unfold ll WW NN UU
  simp only [map_sub, map_mul, mpp_one, mpp_gr, uu_map, ee_map, dd_map, mf_map_mul]
  rfl

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

def PP (p q t : ℝ) : Fin 4 → ℝ := ![p, q, p+t, q+t]
def sg (p q t : ℝ) : ℝ := max 0 (max (max (-1-p) (p-2)) (max (max (-1-q) (q-2)) (t-2)))
def QQ (p q t : ℝ) (j : Fin 4) : ℝ := PP p q t j + 4 * sg p q t

lemma sg_nonneg (p q t : ℝ) : 0 ≤ sg p q t := le_max_left _ _

lemma sg_pos {p q t : ℝ} (h : 0 < sg p q t) : p < -1 ∨ 2 < p ∨ q < -1 ∨ 2 < q ∨ 2 < t := by
  unfold sg at h
  simp only [lt_max_iff] at h
  rcases h with h | (h | h) | (h | h) | h
  · exact absurd h (lt_irrefl _)
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

lemma sg_ge {p q t : ℝ} (h : p ≤ -2 ∨ 3 ≤ p ∨ q ≤ -2 ∨ 3 ≤ q ∨ 3 ≤ t) : 1 ≤ sg p q t := by
  unfold sg
  simp only [le_max_iff]
  rcases h with h | h | h | h | h
  · right; left; left; linarith
  · right; left; right; linarith
  · right; right; left; left; linarith
  · right; right; left; right; linarith
  · right; right; right; linarith

lemma bt_true {J : Type} {P : J → ℝ} {j : J} (h : P j ≤ 0) : (fun w : I => bt P w j) = fun _ => true := by
  funext w; exact decide_eq_true (h.trans w.2.1)
lemma bt_false {J : Type} {P : J → ℝ} {j : J} (h : 1 < P j) : (fun w : I => bt P w j) = fun _ => false := by
  funext w; exact decide_eq_false (not_le.2 (lt_of_le_of_lt w.2.2 h))

/-- the commutator class -/
def kka : KE.toPF.obj (Fin 4 → Bool) := dd (fun b => b 0) (fun b => b 1)
def kkl : (LF KE).toPF.obj (Fin 4 → Bool) := ll (fun b => b 0) (fun b => b 1) (fun b => b 2) (fun b => b 3)

lemma kka_bt (P : Fin 4 → ℝ) : KE.map (bt P) kka = dd (fun w => bt P w 0) (fun w => bt P w 1) := rfl
lemma kkl_bt (P : Fin 4 → ℝ) : (LF KE).map (bt P) kkl = 
    ll (fun w => bt P w 0) (fun w => bt P w 1) (fun w => bt P w 2) (fun w => bt P w 3) := 
  ll_map (bt P) _ _ _ _

lemma kka_triv {P : Fin 4 → ℝ} (h : P 0 ≤ 0 ∨ 1 < P 0 ∨ P 1 ≤ 0 ∨ 1 < P 1) : KE.map (bt P) kka = 1 := by
  rw [kka_bt]
  rcases h with h | h | h | h
  · rw [bt_true h, dd_cst]
  · rw [bt_false h, dd_cst]
  · rw [bt_true h, dd_cst']
  · rw [bt_false h, dd_cst']

lemma kkl_triv {P : Fin 4 → ℝ} (h : P 0 ≤ 0 ∨ P 1 ≤ 0 ∨ (1 < P 0 ∧ 1 < P 2) ∨ (1 < P 1 ∧ 1 < P 3) ∨
    (1 < P 2 ∧ 1 < P 3)) : (LF KE).map (bt P) kkl = 1 := by
  rw [kkl_bt]
  rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [bt_true h]; exact ll_1 _ _ _
  · rw [bt_true h]; exact ll_2 _ _ _
  · rw [bt_false h, bt_false h']; exact ll_3 _ _
  · rw [bt_false h, bt_false h']; exact ll_4 _ _
  · rw [bt_false h, bt_false h']; exact ll_5 _ _

lemma cst_one (K : MF) : IsCst K.toPF 1 := ⟨1, (mf_map_one K _).symm⟩

lemma kka_sg {p q : ℝ} (h : 0 < sg p q 0) : KE.map (bt (PP p q 0)) kka = 1 := by
  refine kka_triv ?_
  change p ≤ 0 ∨ 1 < p ∨ q ≤ 0 ∨ 1 < q
  rcases sg_pos h with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith
  · linarith

lemma kkl_sg {p q t : ℝ} (ht : 0 ≤ t) (h : 0 < sg p q t) : (LF KE).map (bt (PP p q t)) kkl = 1 := by
  refine kkl_triv ?_
  change p ≤ 0 ∨ q ≤ 0 ∨ (1 < p ∧ 1 < p + t) ∨ (1 < q ∧ 1 < q + t) ∨ (1 < p + t ∧ 1 < q + t)
  rcases sg_pos h with h | h | h | h | h
  · left; linarith
  · right; right; left; constructor <;> linarith
  · right; left; linarith
  · right; right; right; left; constructor <;> linarith
  · by_cases hp : p ≤ 0
    · exact Or.inl hp
    · by_cases hq : q ≤ 0
      · exact Or.inr (Or.inl hq)
      · right; right; right; right; constructor <;> linarith

lemma QQ_eq {p q t : ℝ} (h : ¬ 0 < sg p q t) : QQ p q t = PP p q t := by
  funext j
  unfold QQ
  rw [le_antisymm (not_lt.1 h) (sg_nonneg p q t)]; ring

lemma kka_h (p q : ℝ) : QQ p q 0 = PP p q 0 ∨ IsCst KE.toPF (KE.map (bt (PP p q 0)) kka) := by
  by_cases h : 0 < sg p q 0
  · right; rw [kka_sg h]; exact cst_one KE
  · left; exact QQ_eq h

lemma kkl_h (p q t : ℝ) (ht : 0 ≤ t) :
    QQ p q t = PP p q t ∨ IsCst (LF KE).toPF ((LF KE).map (bt (PP p q t)) kkl) := by
  by_cases h : 0 < sg p q t
  · right; rw [kkl_sg ht h]; exact cst_one (LF KE)
  · left; exact QQ_eq h

lemma PP_cont {T : Type} [TopologicalSpace T] {p q t : T → ℝ} (hp : Continuous p) (hq : Continuous q)
    (ht : Continuous t) (j : Fin 4) : Continuous fun x => PP (p x) (q x) (t x) j := by
  unfold PP
  fin_cases j
  · exact hp
  · exact hq
  · exact hp.add ht
  · exact hq.add ht

lemma QQ_cont {T : Type} [TopologicalSpace T] {p q t : T → ℝ} (hp : Continuous p) (hq : Continuous q)
    (ht : Continuous t) (j : Fin 4) : Continuous fun x => QQ (p x) (q x) (t x) j := by
  unfold QQ sg
  exact (PP_cont hp hq ht j).add (by fun_prop)

/-- the two-parameter family -/
def aL2 : C(ℝ × ℝ, Xs KE.toPF) where
  toFun x := stp kka (PP x.1 x.2 0) (QQ x.1 x.2 0) (kka_h x.1 x.2)
  continuous_toFun := stp_cont kka _ _ (PP_cont continuous_fst continuous_snd continuous_const)
    (QQ_cont continuous_fst continuous_snd continuous_const) _

lemma t3 (θ : I) : (0:ℝ) ≤ 3 * θ := mul_nonneg (by norm_num) θ.2.1

def hL2 : C(I × (ℝ × ℝ), Xs (LF KE).toPF) where
  toFun x := stp (K := (LF KE).toPF) kkl (PP x.2.1 x.2.2 (3 * x.1)) (QQ x.2.1 x.2.2 (3 * x.1))
    (kkl_h x.2.1 x.2.2 _ (t3 x.1))
  continuous_toFun := stp_cont (K := (LF KE).toPF) kkl _ _ 
    (PP_cont (by fun_prop) (by fun_prop) (by fun_prop))
    (QQ_cont (by fun_prop) (by fun_prop) (by fun_prop)) _

lemma QQ_big {p q t : ℝ} (hp : -2 ≤ p) (hq : -2 ≤ q) (ht : 0 ≤ t) (h : 1 ≤ sg p q t) (j : Fin 4) :
    1 < QQ p q t j := by
  have : -2 ≤ PP p q t j := by
    unfold PP
    fin_cases j
    · exact hp
    · exact hq
    · change -2 ≤ p + t; linarith
    · change -2 ≤ q + t; linarith
  unfold QQ; linarith

lemma aL2_one {p q : ℝ} (hp : -2 ≤ p) (hq : -2 ≤ q) (h : p ≤ -2 ∨ 3 ≤ p ∨ q ≤ -2 ∨ 3 ≤ q) :
    aL2 (p, q) = 1 := by
  have h1 : 1 ≤ sg p q 0 := sg_ge (by tauto)
  exact Xs.ext (ns_zero (QQ_big hp hq le_rfl h1)) (kka_sg (by linarith))

lemma hL2_one {p q : ℝ} {θ : I} (hp : -2 ≤ p) (hq : -2 ≤ q) (h : p ≤ -2 ∨ 3 ≤ p ∨ q ≤ -2 ∨ 3 ≤ q ∨ θ = 1) :
    hL2 (θ, (p, q)) = 1 := by
  have h1 : 1 ≤ sg p q (3 * θ) := by
    refine sg_ge ?_
    rcases h with h | h | h | h | h
    · tauto
    · tauto
    · tauto
    · tauto
    · right; right; right; right; rw [h]; simp
  exact Xs.ext (ns_zero (QQ_big hp hq (t3 θ) h1)) (kkl_sg (t3 θ) (by linarith))

lemma hL2_zero (x : ℝ × ℝ) : hL2 (0, x) = fL KE (aL2 x) := by
  have h0 : (3 * ((0 : I) : ℝ)) = 0 := by simp
  have h1 : hL2 (0, x) = stp (K := (LF KE).toPF) kkl (PP x.1 x.2 0) (QQ x.1 x.2 0) (kkl_h x.1 x.2 0 le_rfl) := by
    unfold hL2
    simp only [ContinuousMap.coe_mk, h0]
  rw [h1]
  refine Xs.ext rfl ?_
  refine (kkl_bt _).trans ?_
  have h2 : (fun w : I => bt (PP x.1 x.2 0) w 2) = fun w => bt (PP x.1 x.2 0) w 0 := by
    funext w
    change decide (x.1 + 0 ≤ (w:ℝ)) = decide (x.1 ≤ (w:ℝ))
    rw [add_zero]
  have h3 : (fun w : I => bt (PP x.1 x.2 0) w 3) = fun w => bt (PP x.1 x.2 0) w 1 := by
    funext w
    change decide (x.2 + 0 ≤ (w:ℝ)) = decide (x.2 ≤ (w:ℝ))
    rw [add_zero]
  rw [h2, h3]
  refine ll_0 _ _ ?_
  rcases le_total x.1 x.2 with h | h
  · right; intro w hw
    exact decide_eq_true (h.trans (of_decide_eq_true hw))
  · left; intro w hw
    exact decide_eq_true (h.trans (of_decide_eq_true hw))

/-- cube to plane -/
def cp : C(Fin 2 → I, ℝ × ℝ) := ⟨fun s => (5 * (s 0 : ℝ) - 2, 5 * (s 1 : ℝ) - 2), by fun_prop⟩

lemma cp_ge (s : Fin 2 → I) : -2 ≤ (cp s).1 ∧ -2 ≤ (cp s).2 := by
  have h0 := (s 0).2.1; have h1 := (s 1).2.1
  constructor
  · change -2 ≤ 5 * (s 0 : ℝ) - 2; linarith
  · change -2 ≤ 5 * (s 1 : ℝ) - 2; linarith

lemma cp_bd {s : Fin 2 → I} (h : s ∈ Cube.boundary (Fin 2)) :
    (cp s).1 ≤ -2 ∨ 3 ≤ (cp s).1 ∨ (cp s).2 ≤ -2 ∨ 3 ≤ (cp s).2 := by
  obtain ⟨i, hi⟩ := h
  change 5 * (s 0 : ℝ) - 2 ≤ -2 ∨ 3 ≤ 5 * (s 0 : ℝ) - 2 ∨ 5 * (s 1 : ℝ) - 2 ≤ -2 ∨ 3 ≤ 5 * (s 1 : ℝ) - 2
  fin_cases i <;> rcases hi with hi | hi <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> rw [hi]
  · left; simp
  · right; left; norm_num
  · right; right; left; simp
  · right; right; right; norm_num

/-- the loop -/
def aLoop : GenLoop (Fin 2) (Xs KE.toPF) 1 :=
  ⟨aL2.comp cp, fun s hs => aL2_one (cp_ge s).1 (cp_ge s).2 (cp_bd hs)⟩

theorem aLoop_null : ((fL KE).comp aLoop.val).HomotopicRel (ContinuousMap.const _ 1) (Cube.boundary (Fin 2)) := by
  refine ⟨⟨⟨⟨fun x => hL2 (x.1, cp x.2), by fun_prop⟩, fun x => hL2_zero _, fun x => ?_⟩, ?_⟩⟩
  · exact hL2_one (cp_ge x).1 (cp_ge x).2 (by tauto)
  · intro t x hx
    have h := cp_bd hx
    refine Eq.trans (hL2_one (cp_ge x).1 (cp_ge x).2 (by tauto)) ?_
    refine Eq.trans ?_ (hL2_zero _)
    exact (hL2_one (cp_ge x).1 (cp_ge x).2 (by tauto)).symm

/-- reduction to non-triviality of the loop -/
theorem disproof_of (h : ¬ GenLoop.Homotopic aLoop GenLoop.const) :
    ¬ (type_of% @OMA.S_mo_435612.main) := by
  intro H
  letI : HSpace (Xs KE.toPF) := IsTopologicalGroup.toHSpace _
  letI : HSpace (Xs (LF KE).toPF) := IsTopologicalGroup.toHSpace _
  refine h (H (Xs KE.toPF) (Xs (LF KE).toPF) (fL KE) ⟨fL_one KE, ?_⟩ (fL_kernel KE) aLoop aLoop_null)
  have : (fL KE).comp HSpace.hmul = HSpace.hmul.comp ((fL KE).prodMap (fL KE)) :=
    ContinuousMap.ext fun x => fL_mul KE x.1 x.2
  rw [this]
  exact ContinuousMap.HomotopicRel.refl _

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

structure ZO (S : Type) where
  w : S → S → S → ZMod 4
  hw : ∀ a b c d, w b c d - w a c d + w a b d - w a b c = 0

theorem ZO.ext {S : Type} : ∀ {x y : ZO S}, x.w = y.w → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

structure KtO (S : Type) where
  b : S → ZMod 2
  w : S → S → S → ZMod 4
  hw : ∀ a b c d, w b c d - w a c d + w a b d - w a b c = 0

theorem KtO.ext {S : Type} : ∀ {x y : KtO S}, x.b = y.b → x.w = y.w → x = y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

def ZZ2 : PF where
  obj S := ZO S
  map f k := ⟨fun a b c => k.w (f a) (f b) (f c), fun _ _ _ _ => k.hw _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

def Kt : PF where
  obj S := KtO S
  map f k := ⟨fun a => k.b (f a), fun a b c => k.w (f a) (f b) (f c), fun _ _ _ _ => k.hw _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

def prZ : NT Kt ZZ2 where
  app k := ⟨k.w, k.hw⟩
  nat _ _ := rfl

lemma co_key : ∀ a b c d : ZMod 2,
    2 * l4 b * l4 (b + c) * l4 (c + d) - 2 * l4 a * l4 (a + c) * l4 (c + d)
      + 2 * l4 a * l4 (a + b) * l4 (b + d) - 2 * l4 a * l4 (a + b) * l4 (b + c)
      = 2 * l4 (a + b) * l4 (b + c) * l4 (c + d) := by decide

def piO {S : Type} (k : KtO S) : KO S where
  g s t := k.b s + k.b t
  y s t v := k.w s t v + 2 * l4 (k.b s) * l4 (k.b s + k.b t) * l4 (k.b t + k.b v)
  hg s t v := (by decide : ∀ x y z : ZMod 2, x + z = x + y + (y + z)) _ _ _
  hy s t v u := by
    linear_combination k.hw s t v u + co_key (k.b s) (k.b t) (k.b v) (k.b u)

def piK : NT Kt KE.toPF where
  app k := piO k
  nat _ _ := rfl

lemma g_self {S : Type} (k : KO S) (s : S) : k.g s s = 0 := by
  have := k.hg s s s
  exact (left_eq_add.1 this)

lemma g_symm {S : Type} (k : KO S) (s t : S) : k.g s t = k.g t s := by
  have h := k.hg s t s
  rw [g_self] at h
  exact (by decide : ∀ x y : ZMod 2, 0 = x + y → x = y) _ _ h

/-- local section -/
def secO {S : Type} (s : S) (e : ZMod 2) (k : KO S) : KtO S where
  b v := e + k.g s v
  w a b c := k.y a b c - 2 * l4 (e + k.g s a) * l4 (k.g a b) * l4 (k.g b c)
  hw a b c d := by
    have h := co_key (e + k.g s a) (e + k.g s b) (e + k.g s c) (e + k.g s d)
    have h1 : ∀ u v, (e + k.g s u) + (e + k.g s v) = k.g u v := by
      intro u v
      have := k.hg u s v
      rw [this, g_symm k u s]
      exact (by decide : ∀ x y z : ZMod 2, x + y + (x + z) = y + z) _ _ _
    simp only [h1] at h
    linear_combination k.hy a b c d - h

lemma pi_sec {S : Type} (s : S) (e : ZMod 2) (k : KO S) : piO (secO s e k) = k := by
  have h1 : ∀ u v, (e + k.g s u) + (e + k.g s v) = k.g u v := by
    intro u v
    have := k.hg u s v
    rw [this, g_symm k u s]
    exact (by decide : ∀ x y z : ZMod 2, x + y + (x + z) = y + z) _ _ _
  refine KO.ext (funext₂ fun a b => h1 a b) (funext fun a => funext₂ fun b c => ?_)
  change k.y a b c - 2 * l4 (e + k.g s a) * l4 (k.g a b) * l4 (k.g b c) +
    2 * l4 (e + k.g s a) * l4 ((e + k.g s a) + (e + k.g s b)) * l4 ((e + k.g s b) + (e + k.g s c)) = _
  rw [h1, h1]; ring

lemma sec_pi {S : Type} (s : S) (k : KtO S) : secO s (k.b s) (piO k) = k := by
  have h1 : ∀ v, k.b s + (k.b s + k.b v) = k.b v := fun v =>
    (by decide : ∀ x y : ZMod 2, x + (x + y) = y) _ _
  refine KtO.ext (funext fun v => h1 v) (funext fun a => funext₂ fun b c => ?_)
  change k.w a b c + 2 * l4 (k.b a) * l4 (k.b a + k.b b) * l4 (k.b b + k.b c) -
    2 * l4 (k.b s + (k.b s + k.b a)) * l4 (k.b a + k.b b) * l4 (k.b b + k.b c) = _
  rw [h1]; ring

def secX (s : I) (e : ZMod 2) (x : Xs KE.toPF) : Xs Kt :=
  ⟨x.n, secO s e x.k, x.mono, by
    obtain ⟨k', hk⟩ := x.fac
    exact ⟨secO (x.n s) e k', by rw [hk]; rfl⟩⟩

lemma g_n (x : Xs KE.toPF) {s a : I} (h : x.n s = x.n a) : KO.g x.k s a = 0 := by
  obtain ⟨k', hk⟩ := x.fac
  rw [hk]
  change KO.g k' (x.n s) (x.n a) = 0
  rw [h]; exact g_self _ _

lemma secX_agr {s : I} {e : ZMod 2} {x y : Xs KE.toPF} {E : Set I} (h : agr E x y) {a : I} (ha : a ∉ E)
    (hx : x.n s = x.n a) (hy : y.n s = y.n a) : agr E (secX s e x) (secX s e y) := by
  refine ⟨h.1, ?_⟩
  have hg : ∀ u ∉ E, ∀ v ∉ E, KO.g x.k u v = KO.g y.k u v := fun u hu v hv =>
    congrArg (fun k : KO ↥(Eᶜ) => k.g ⟨u, hu⟩ ⟨v, hv⟩) h.2
  have hyy : ∀ u ∉ E, ∀ v ∉ E, ∀ t ∉ E, KO.y x.k u v t = KO.y y.k u v t := fun u hu v hv t ht =>
    congrArg (fun k : KO ↥(Eᶜ) => k.y ⟨u, hu⟩ ⟨v, hv⟩ ⟨t, ht⟩) h.2
  have hs : ∀ v ∉ E, KO.g x.k s v = KO.g y.k s v := by
    intro v hv
    rw [KO.hg x.k s a v, KO.hg y.k s a v, g_n x hx, g_n y hy, hg a ha v hv]
  refine KtO.ext (funext fun v => ?_) (funext fun u => funext₂ fun v t => ?_)
  · change e + KO.g x.k s v = e + KO.g y.k s v
    rw [hs v v.2]
  · change KO.y x.k u v t - 2 * l4 (e + KO.g x.k s u) * l4 (KO.g x.k u v) * l4 (KO.g x.k v t) =
      KO.y y.k u v t - 2 * l4 (e + KO.g y.k s u) * l4 (KO.g y.k u v) * l4 (KO.g y.k v t)
    rw [hs u u.2, hg u u.2 v v.2, hg v v.2 t t.2, hyy u u.2 v v.2 t t.2]

lemma secX_cont (s : I) (e : ZMod 2) {x : Xs KE.toPF} (hx : x ∈ Ug s) : ContinuousAt (secX s e) x := by
  obtain ⟨δ, hδ, ε, hε, hL⟩ := LC (J := Unit) (fun _ => s) x (fun _ => hx)
  obtain ⟨δ1, hδ1, h1, h2, h3⟩ := (Ug_iff x s).1 hx
  rw [EMetric.continuousAt_iff]
  intro η hη
  set m := min δ δ1 with hm
  have hm0 : 0 < m := lt_min hδ hδ1
  refine ⟨min η (min ε (ENNReal.ofReal m)), lt_min hη (lt_min hε (ENNReal.ofReal_pos.2 hm0)), fun {y} hy => ?_⟩
  rw [edist_comm] at hy ⊢
  obtain ⟨E, hE, hE'⟩ := edist_lt hy
  have hyε : edist x y < ε := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨a, ha, ha1, ha2⟩ := mE_exists (E := E) (a := s) (b := s + m) s.2.1
    (by have := min_le_right δ δ1; linarith)
    (by rw [add_sub_cancel_left]; exact hE'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hab : |(a:ℝ) - s| ≤ m := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hL1, -, -⟩ := hL y hyε
  have e1 : y.n a = x.n s := hL1 () a (hab.trans (min_le_left _ _))
  have e2 : y.n s = x.n s := hL1 () s (by simpa using hδ.le)
  exact (edist_le (secX_agr hE ha (h3 a (hab.trans (min_le_right _ _))).symm (e2.trans e1.symm))).trans_lt
    (hE'.trans_le (min_le_left _ _))

lemma piX_sec (s : I) (e : ZMod 2) (x : Xs KE.toPF) : piK.push (secX s e x) = x :=
  Xs.ext rfl (pi_sec s e x.k)

lemma secX_pi (s : I) (x : Xs Kt) : secX s (KtO.b x.k s) (piK.push x) = x :=
  Xs.ext rfl (sec_pi s x.k)

lemma b_lc (s : I) : Continuous fun x : (piK.push ⁻¹' (Ug s : Set (Xs KE.toPF))) => KtO.b x.1.k s := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, hx⟩
  have hx' : x ∈ (Ug s : Set (Xs Kt)) := hx
  obtain ⟨δ, hδ, ε, hε, hL⟩ := LC (J := Unit) (fun _ => s) x (fun _ => hx')
  refine ContinuousAt.congr (f := fun _ => KtO.b x.k s) continuousAt_const ?_
  have : ∀ᶠ y in 𝓝 x, edist x y < ε := by
    have := EMetric.ball_mem_nhds x hε
    filter_upwards [this] with y hy
    rw [edist_comm]; exact hy
  have h2 := (continuous_subtype_val.tendsto (⟨x, hx⟩ : (piK.push ⁻¹' (Ug s : Set (Xs KE.toPF))))).eventually this
  filter_upwards [h2] with y hy
  exact (congrArg (fun k : KtO Unit => k.b ()) (hL y.1 hy).2.2).symm

theorem pi_cov : IsCoveringMap (piK.push : Xs Kt → Xs KE.toPF) := by
  intro x
  obtain ⟨s, hs⟩ := Ug_cover x
  suffices h : IsEvenlyCovered (piK.push : Xs Kt → Xs KE.toPF) x (ZMod 2) from h.to_isEvenlyCovered_preimage
  refine ⟨inferInstance, Ug s, hs, Ug_open s, (Ug_open s).preimage piK.push.continuous, ?_⟩
  refine ⟨⟨⟨fun y => (⟨piK.push y.1, y.2⟩, KtO.b y.1.k s), fun z => ⟨secX s z.2 z.1.1, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change piK.push (secX s z.2 z.1.1) ∈ (Ug s : Set (Xs KE.toPF))
    rw [piX_sec]; exact z.1.2
  · intro y; exact Subtype.ext (secX_pi s y.1)
  · rintro ⟨⟨z, hz⟩, e⟩
    refine Prod.ext (Subtype.ext (piX_sec s e z)) ?_
    exact (congrArg (e + ·) (g_self (z.k : KO I) s)).trans (add_zero e)
  · exact (Continuous.subtype_mk (piK.push.continuous.comp continuous_subtype_val) _).prodMk (b_lc s)
  · refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨z, hz⟩, e⟩
    have h1 : ContinuousAt (fun w : ↥(Ug s : Set (Xs KE.toPF)) × ZMod 2 => secX s e w.1.1) (⟨z, hz⟩, e) :=
      ContinuousAt.comp (f := fun w : ↥(Ug s : Set (Xs KE.toPF)) × ZMod 2 => w.1.1) (g := secX s e)
        (secX_cont s e hz) (continuous_subtype_val.comp continuous_fst).continuousAt
    refine h1.congr ?_
    have h2 : ∀ᶠ w : ↥(Ug s : Set (Xs KE.toPF)) × ZMod 2 in 𝓝 (⟨z, hz⟩, e), w.2 = e :=
      (continuous_snd.tendsto ((⟨z, hz⟩ : ↥(Ug s : Set (Xs KE.toPF))), e)).eventually
        ((isOpen_discrete ({e} : Set (ZMod 2))).mem_nhds (Set.mem_singleton e) :
          ∀ᶠ u in 𝓝 e, u ∈ ({e} : Set (ZMod 2)))
    filter_upwards [h2] with w hw
    change _ = secX s w.2 w.1.1
    rw [hw]
  · intro y; rfl

/-- the lifted loop and its image -/
def kkt : Kt.obj (Fin 4 → Bool) := 
  (⟨fun _ => 0, fun s t v => ddy (s 0) (t 0) (v 0) (s 1) (t 1) (v 1), fun s t v w => ddy_cocycle _ _ _ _ _ _ _ _⟩ :
    KtO (Fin 4 → Bool))
def kkz : ZZ2.obj (Fin 4 → Bool) := 
  (⟨fun s t v => ddy (s 0) (t 0) (v 0) (s 1) (t 1) (v 1), fun s t v w => ddy_cocycle _ _ _ _ _ _ _ _⟩ :
    ZO (Fin 4 → Bool))

lemma pi_kkt : piK.app kkt = kka := by
  refine KO.ext (funext₂ fun s t => add_zero _) (funext fun s => funext₂ fun t v => ?_)
  change ddy (s 0) (t 0) (v 0) (s 1) (t 1) (v 1) + 2 * l4 0 * l4 (0 + 0) * l4 (0 + 0) = _
  have : l4 0 = 0 := rfl
  rw [this, mul_zero, zero_mul, zero_mul, add_zero]; rfl

lemma bt_cases (P : Fin 4 → ℝ) (h : P 0 ≤ 0 ∨ 1 < P 0 ∨ P 1 ≤ 0 ∨ 1 < P 1) : 
    (∃ e, (fun w : I => bt P w 0) = fun _ => e) ∨ (∃ e, (fun w : I => bt P w 1) = fun _ => e) := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨_, bt_true h⟩
  · exact Or.inl ⟨_, bt_false h⟩
  · exact Or.inr ⟨_, bt_true h⟩
  · exact Or.inr ⟨_, bt_false h⟩

lemma ddy_bt (P : Fin 4 → ℝ) (h : P 0 ≤ 0 ∨ 1 < P 0 ∨ P 1 ≤ 0 ∨ 1 < P 1) (s t v : I) :
    ddy (bt P s 0) (bt P t 0) (bt P v 0) (bt P s 1) (bt P t 1) (bt P v 1) = 0 := by
  rcases bt_cases P h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [show bt P s 0 = e from congrFun h s, show bt P t 0 = e from congrFun h t,
      show bt P v 0 = e from congrFun h v]
    exact (by decide : ∀ e x y z, ddy e e e x y z = 0) e _ _ _
  · rw [show bt P s 1 = e from congrFun h s, show bt P t 1 = e from congrFun h t,
      show bt P v 1 = e from congrFun h v]
    exact (by decide : ∀ e x y z, ddy x y z e e e = 0) e _ _ _

lemma sg_PP {p q : ℝ} (h : 0 < sg p q 0) : PP p q 0 0 ≤ 0 ∨ 1 < PP p q 0 0 ∨ PP p q 0 1 ≤ 0 ∨ 1 < PP p q 0 1 := by
  change p ≤ 0 ∨ 1 < p ∨ q ≤ 0 ∨ 1 < q
  rcases sg_pos h with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith
  · linarith

lemma kkt_h (p q : ℝ) : QQ p q 0 = PP p q 0 ∨ IsCst Kt (Kt.map (bt (PP p q 0)) kkt) := by
  by_cases h : 0 < sg p q 0
  · right
    refine ⟨(⟨fun _ => 0, fun _ _ _ => 0, fun _ _ _ _ => rfl⟩ : KtO Unit), ?_⟩
    exact KtO.ext rfl (funext fun s => funext₂ fun t v => ddy_bt _ (sg_PP h) s t v)
  · left; exact QQ_eq h

lemma kkz_h (p q : ℝ) : QQ p q 0 = PP p q 0 ∨ IsCst ZZ2 (ZZ2.map (bt (PP p q 0)) kkz) := by
  by_cases h : 0 < sg p q 0
  · right
    refine ⟨(⟨fun _ _ _ => 0, fun _ _ _ _ => rfl⟩ : ZO Unit), ?_⟩
    exact ZO.ext (funext fun s => funext₂ fun t v => ddy_bt _ (sg_PP h) s t v)
  · left; exact QQ_eq h

def tL2 : C(ℝ × ℝ, Xs Kt) where
  toFun x := stp kkt (PP x.1 x.2 0) (QQ x.1 x.2 0) (kkt_h x.1 x.2)
  continuous_toFun := stp_cont kkt _ _ (PP_cont continuous_fst continuous_snd continuous_const)
    (QQ_cont continuous_fst continuous_snd continuous_const) _

def zL2 : C(ℝ × ℝ, Xs ZZ2) where
  toFun x := stp kkz (PP x.1 x.2 0) (QQ x.1 x.2 0) (kkz_h x.1 x.2)
  continuous_toFun := stp_cont kkz _ _ (PP_cont continuous_fst continuous_snd continuous_const)
    (QQ_cont continuous_fst continuous_snd continuous_const) _

lemma tL2_pi (x : ℝ × ℝ) : aL2 x = piK.push (tL2 x) := by
  refine Xs.ext rfl ?_
  change KE.map _ kka = piK.app (Kt.map _ kkt)
  rw [← piK.nat, pi_kkt]

/-- the trivial locus -/
def PZ : Set (Xs ZZ2) := {x | ∀ s t v, ZO.w x.k s t v = 0}

lemma pr_PZ {x : Xs Kt} (h : piK.push x = 1) : prZ.push x ∈ PZ := by
  intro s t v
  have h1 : piO x.k = (1 : KE.toPF.obj I) := congrArg Xs.k h
  have h2 : ∀ s t, KtO.b x.k s + KtO.b x.k t = 0 := fun s t => congrArg (fun k : KO I => k.g s t) h1
  have h3 : KtO.w x.k s t v + 2 * l4 (KtO.b x.k s) * l4 (KtO.b x.k s + KtO.b x.k t) * 
    l4 (KtO.b x.k t + KtO.b x.k v) = 0 := congrArg (fun k : KO I => k.y s t v) h1
  rw [h2 s t] at h3
  have h0 : l4 0 = 0 := rfl
  rw [h0, mul_zero, zero_mul, add_zero] at h3
  exact h3

theorem lift_G (h : GenLoop.Homotopic aLoop GenLoop.const) :
    ∃ G : C(I × (Fin 2 → I), Xs ZZ2), (∀ s, G (0, s) = zL2 (cp s)) ∧
      (∀ t, ∀ s ∈ Cube.boundary (Fin 2), G (t, s) ∈ PZ) ∧ ∀ s, G (1, s) ∈ PZ := by
  obtain ⟨H⟩ := h
  have h0 : ∀ a, H.toContinuousMap (0, a) = piK.push ((tL2.comp cp) a) := fun a =>
    (H.map_zero_left a).trans (tL2_pi _)
  have hl := pi_cov.liftHomotopy_lifts H.toContinuousMap (tL2.comp cp) h0
  refine ⟨prZ.push.comp (pi_cov.liftHomotopy H.toContinuousMap (tL2.comp cp) h0), fun s => ?_, ?_, ?_⟩
  · refine (congrArg prZ.push (pi_cov.liftHomotopy_zero H.toContinuousMap (tL2.comp cp) h0 s)).trans ?_
    rfl
  · intro t s hs
    refine pr_PZ ((congrFun hl (t, s)).trans ?_)
    exact (H.prop' t s hs).trans (aLoop.2 s hs)
  · intro s
    refine pr_PZ ((congrFun hl (1, s)).trans ?_)
    exact H.map_one_left s

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

section chase
variable {Ω : Type} {X : Type} [TopologicalSpace X]

abbrev PD (Ω : Type) (P : Set X) (p q : ℕ) : Submodule ℤ (DA Ω X p q) :=
  Finsupp.supported ℤ ℤ {x : (Fin p → Ω) × C(Dl q, X) | ∀ t, x.2 t ∈ P}

lemma single_PD {P : Set X} {p q : ℕ} {s : Fin p → Ω} {τ : C(Dl q, X)}
    (h : ∀ t, τ t ∈ P) (m : ℤ) : Finsupp.single (s, τ) m ∈ PD Ω P p q :=
  Finsupp.single_mem_supported ℤ m h

lemma PD_ddl (P : Set X) (p q : ℕ) : ∀ c ∈ PD Ω P p (q+1), ddl p q c ∈ PD Ω P p q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [← iR_single, ddl_iR, bd_single, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul, iR_single]
  exact Submodule.smul_mem _ _ (single_PD (fun t => hx (fc i t)) _)

lemma PD_hh (P : Set X) (cc : ∀ q, C(Dl q, X) → Ω) (p q : ℕ) :
    ∀ c ∈ PD Ω P p q, hh cc p q c ∈ PD Ω P (p+1) q := by
  refine fun c hc => map_mem_supported _ _ _ (fun x hx => ?_) c hc
  obtain ⟨s, τ⟩ := x
  rw [← iL_single, hh_iL, cn_single, iL_single]
  exact single_PD hx _

theorem chase2 [Nonempty Ω] (U : Ω → Set X) (P : Set X) (W : DA Ω X 0 4) (hW : W ∈ GG U 0 4)
    (y1 : DA Ω X 1 3) (y2 : DA Ω X 2 2) (y3 : DA Ω X 3 1) (h1 : y1 ∈ GG U 1 3) (h2 : y2 ∈ GG U 2 2)
    (h3 : y3 ∈ GG U 3 1) (e0 : ddl 0 3 W - dlt 0 3 y1 ∈ PD Ω P 0 3)
    (e1 : dlt 1 2 y2 - ddl 1 2 y1 ∈ PD Ω P 1 2) (e2 : dlt 2 1 y3 - ddl 2 1 y2 ∈ PD Ω P 2 1) :
    ∃ w3 ∈ GG U 3 2, ∃ w4 ∈ GG U 4 1, y3 - ddl 3 1 w3 - dlt 3 1 w4 ∈ PD Ω P 3 1 := by
  set w1 := hh (ccU U) 0 4 W with hw1
  have g1 : w1 ∈ GG U 1 4 := GG_hh U _ _ _ hW
  have d1 : dlt 0 4 w1 = W := dlt_hh_zero _ _ _
  set a1 := y1 - ddl 1 3 w1 with ha1
  have ga1 : a1 ∈ GG U 1 3 := Submodule.sub_mem _ h1 (GG_ddl U _ _ _ g1)
  have p1 : dlt 0 3 a1 ∈ PD Ω P 0 3 := by
    rw [ha1, map_sub, ← ddl_dlt, d1, ← neg_sub]; exact Submodule.neg_mem _ e0
  set w2 := hh (ccU U) 1 3 a1 with hw2
  have g2 : w2 ∈ GG U 2 3 := GG_hh U _ _ _ ga1
  have d2 : dlt 1 3 w2 = a1 - hh (ccU U) 0 3 (dlt 0 3 a1) := dlt_hh _ _ _ _
  set a2 := y2 - ddl 2 2 w2 with ha2
  have ga2 : a2 ∈ GG U 2 2 := Submodule.sub_mem _ h2 (GG_ddl U _ _ _ g2)
  have p2 : dlt 1 2 a2 ∈ PD Ω P 1 2 := by
    have : dlt 1 2 a2 = (dlt 1 2 y2 - ddl 1 2 y1) + ddl 1 2 (hh (ccU U) 0 3 (dlt 0 3 a1)) := by
      rw [ha2, map_sub, ← ddl_dlt, d2, map_sub]
      conv_lhs => rw [ha1]
      rw [map_sub, ddl_ddl]; abel
    rw [this]
    exact Submodule.add_mem _ e1 (PD_ddl P _ _ _ (PD_hh P _ _ _ _ p1))
  set w3 := hh (ccU U) 2 2 a2 with hw3
  have g3 : w3 ∈ GG U 3 2 := GG_hh U _ _ _ ga2
  have d3 : dlt 2 2 w3 = a2 - hh (ccU U) 1 2 (dlt 1 2 a2) := dlt_hh _ _ _ _
  set a3 := y3 - ddl 3 1 w3 with ha3
  have ga3 : a3 ∈ GG U 3 1 := Submodule.sub_mem _ h3 (GG_ddl U _ _ _ g3)
  have p3 : dlt 2 1 a3 ∈ PD Ω P 2 1 := by
    have : dlt 2 1 a3 = (dlt 2 1 y3 - ddl 2 1 y2) + ddl 2 1 (hh (ccU U) 1 2 (dlt 1 2 a2)) := by
      rw [ha3, map_sub, ← ddl_dlt, d3, map_sub]
      conv_lhs => rw [ha2]
      rw [map_sub, ddl_ddl]; abel
    rw [this]
    exact Submodule.add_mem _ e2 (PD_ddl P _ _ _ (PD_hh P _ _ _ _ p2))
  refine ⟨w3, g3, hh (ccU U) 3 1 a3, GG_hh U _ _ _ ga3, ?_⟩
  have : dlt 3 1 (hh (ccU U) 3 1 a3) = a3 - hh (ccU U) 2 1 (dlt 2 1 a3) := dlt_hh _ _ _ _
  rw [this, sub_sub_cancel]
  exact PD_hh P _ _ _ _ p3

end chase

/-! ### the invariant -/

def Phi : DA I (Xs ZZ2) 3 1 →ₗ[ℤ] ZMod 4 :=
  Finsupp.linearCombination ℤ (fun x => ZO.w (x.2 (idt 1 0)).k (x.1 0) (x.1 1) (x.1 2))

lemma Phi_single (s : Fin 3 → I) (τ : C(Dl 1, Xs ZZ2)) :
    Phi (Finsupp.single (s, τ) 1) = ZO.w (τ (idt 1 0)).k (s 0) (s 1) (s 2) := by
  unfold Phi; rw [Finsupp.linearCombination_single, one_smul]

lemma Phi_PD (c) (hc : c ∈ PD I PZ 3 1) : Phi c = 0 := by
  refine (Submodule.mem_bot ℤ).1 (map_mem_supported _ ⊥ Phi (fun x hx => ?_) c hc)
  obtain ⟨s, τ⟩ := x
  rw [Phi_single]
  exact (Submodule.mem_bot ℤ).2 (hx _ _ _ _)

lemma Phi_dlt (c : DA I (Xs ZZ2) 4 1) : Phi (dlt 3 1 c) = 0 := by
  refine da_ext (F := Phi ∘ₗ dlt 3 1) (G := 0) (fun s τ => ?_) c
  rw [LinearMap.comp_apply, ← iL_single, dlt_iL, tb_single, map_sum, map_sum]
  simp only [map_zsmul, iL_single, Phi_single]
  have h := ZO.hw (τ (idt 1 0)).k (s 0) (s 1) (s 2) (s 3)
  refine (Fin.sum_univ_four _).trans (Eq.trans ?_ h)
  change (-1:ℤ)^0 • ZO.w _ (s 1) (s 2) (s 3) + (-1:ℤ)^1 • ZO.w _ (s 0) (s 2) (s 3) +
    (-1:ℤ)^2 • ZO.w _ (s 0) (s 1) (s 3) + (-1:ℤ)^3 • ZO.w _ (s 0) (s 1) (s 2) = _
  simp only [pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
  have : (-1:ℤ)^3 = -1 := by norm_num
  rw [this, neg_smul, one_smul]; ring

lemma map_const_on {p : ℕ} (s : Fin p → I) (τ : C(Dl 2, Xs ZZ2)) (h : ∀ i t, τ t ∈ Ug (s i)) (t t' : Dl 2) :
    ZZ2.map s (τ t).k = ZZ2.map s (τ t').k := by
  have hl : IsLocallyConstant fun t => ZZ2.map s (τ t).k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨δ, hδ, ε, hε, hL⟩ := LC s (τ t) (fun j => h j t)
    have : ∀ᶠ y in 𝓝 (τ t), edist (τ t) y < ε := by
      filter_upwards [EMetric.ball_mem_nhds (τ t) hε] with y hy
      rw [edist_comm]; exact hy
    filter_upwards [(τ.continuous.tendsto t).eventually this] with y hy
    exact (hL _ hy).2.2
  haveI := dl_preconn 2
  exact hl.apply_eq_of_preconnectedSpace t t'

lemma Phi_ddl (c) (hc : c ∈ GG (Ug (K := ZZ2)) 3 2) : Phi (ddl 3 1 c) = 0 := by
  refine (Submodule.mem_bot ℤ).1 (map_mem_supported _ ⊥ (Phi ∘ₗ ddl 3 1) (fun x hx => ?_) c hc)
  obtain ⟨s, τ⟩ := x
  rw [LinearMap.comp_apply, ← iR_single, ddl_iR, bd_single, map_sum, map_sum]
  simp only [map_zsmul, iR_single, Phi_single]
  refine (Submodule.mem_bot ℤ).2 ?_
  rw [Fin.sum_univ_two]
  have h := map_const_on s τ hx.1 (fc 0 (idt 1 0)) (fc 1 (idt 1 0))
  have h' : ZO.w (τ (fc 0 (idt 1 0))).k (s 0) (s 1) (s 2) = ZO.w (τ (fc 1 (idt 1 0))).k (s 0) (s 1) (s 2) :=
    congrArg (fun k : ZO (Fin 3) => k.w 0 1 2) h
  change (-1:ℤ)^0 • ZO.w (τ (fc 0 (idt 1 0))).k (s 0) (s 1) (s 2) + 
    (-1:ℤ)^1 • ZO.w (τ (fc 1 (idt 1 0))).k (s 0) (s 1) (s 2) = 0
  rw [h']; simp

theorem count (W : DA I (Xs ZZ2) 0 4) (hW : W ∈ GG Ug 0 4)
    (y1 : DA I (Xs ZZ2) 1 3) (y2 : DA I (Xs ZZ2) 2 2) (y3 : DA I (Xs ZZ2) 3 1) (h1 : y1 ∈ GG Ug 1 3)
    (h2 : y2 ∈ GG Ug 2 2) (h3 : y3 ∈ GG Ug 3 1) (e0 : ddl 0 3 W - dlt 0 3 y1 ∈ PD I PZ 0 3)
    (e1 : dlt 1 2 y2 - ddl 1 2 y1 ∈ PD I PZ 1 2) (e2 : dlt 2 1 y3 - ddl 2 1 y2 ∈ PD I PZ 2 1) :
    Phi y3 = 0 := by
  obtain ⟨w3, g3, w4, g4, h⟩ := chase2 Ug PZ W hW y1 y2 y3 h1 h2 h3 e0 e1 e2
  have := Phi_PD _ h
  rw [map_sub, map_sub, Phi_ddl w3 g3, Phi_dlt, sub_zero, sub_zero] at this
  exact this

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology AffSp
open scoped ENNReal

noncomputable section

/-! ### grid points -/
abbrev N31 := Fin 31

def NI (n : N31) : I := ⟨(n:ℕ)/30, by positivity, by
  have : ((n:ℕ):ℝ) ≤ 30 := by exact_mod_cast (Nat.lt_succ_iff.1 n.2)
  linarith⟩
def NV (v : N31 × N31) : I × I := (NI v.1, NI v.2)

lemma NI_val (n : N31) : ((NI n : I) : ℝ) = (n:ℕ)/30 := rfl

def pl : C(I × I, ℝ × ℝ) := ⟨fun x => (5 * (x.1:ℝ) - 2, 5 * (x.2:ℝ) - 2), by fun_prop⟩
def g0 : C(I × I, Xs ZZ2) := zL2.comp pl

lemma half {p : ℕ} (T : Fin p → N31 × N31) (a b c : ℝ)
    (h : ∀ i, a * ((T i).1:ℕ) + b * ((T i).2:ℕ) ≤ c) (t : Dl p) :
    a * (30 * ((aff (NV ∘ T) t).1:ℝ)) + b * (30 * ((aff (NV ∘ T) t).2:ℝ)) ≤ c := by
  have e1 : ((aff (NV ∘ T) t).1 : ℝ) = ∑ i, t i * (((T i).1:ℕ)/30) := by
    rw [aff_prod]; exact aff_I _ t
  have e2 : ((aff (NV ∘ T) t).2 : ℝ) = ∑ i, t i * (((T i).2:ℕ)/30) := by
    rw [aff_prod]; exact aff_I _ t
  have h1 : ∑ i, t i = 1 := t.2.2
  have h2 : ∀ i, 0 ≤ t i := t.2.1
  calc _ = ∑ i, t i * (a * ((T i).1:ℕ) + b * ((T i).2:ℕ)) := by
        rw [e1, e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ∑ i, t i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (h2 i)
    _ = c := by rw [← Finset.sum_mul, h1, one_mul]

lemma g0_PZ (x : I × I) (h : (30 * (x.1:ℝ) ≤ 12 ∨ 18 < 30 * (x.1:ℝ) ∨ 30 * (x.2:ℝ) ≤ 12 ∨ 18 < 30 * (x.2:ℝ))) :
    g0 x ∈ PZ := by
  intro s t v
  refine ddy_bt (PP (5 * (x.1:ℝ) - 2) (5 * (x.2:ℝ) - 2) 0) ?_ s t v
  change 5 * (x.1:ℝ) - 2 ≤ 0 ∨ 1 < 5 * (x.1:ℝ) - 2 ∨ 5 * (x.2:ℝ) - 2 ≤ 0 ∨ 1 < 5 * (x.2:ℝ) - 2
  rcases h with h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

def regN {p : ℕ} (T : Fin p → N31 × N31) : Prop :=
  (∀ i, ((T i).1:ℕ) ≤ 12) ∨ (∀ i, ((T i).2:ℕ) ≤ 12) ∨ (∀ i, 19 ≤ ((T i).1:ℕ)) ∨ (∀ i, 19 ≤ ((T i).2:ℕ)) ∨
  (∀ i, ((T i).1:ℕ) + ((T i).2:ℕ) ≤ 24) ∨ (∀ i, 37 ≤ ((T i).1:ℕ) + ((T i).2:ℕ)) ∨
  (∀ i, ((T i).2:ℕ) + 6 ≤ ((T i).1:ℕ)) ∨ (∀ i, ((T i).1:ℕ) + 6 ≤ ((T i).2:ℕ))

instance {p : ℕ} (T : Fin p → N31 × N31) : Decidable (regN T) := by unfold regN; infer_instance

lemma reg_PZ {p : ℕ} (T : Fin p → N31 × N31) (h : regN T) (t : Dl p) : g0 (aff (NV ∘ T) t) ∈ PZ := by
  refine g0_PZ _ ?_
  rcases h with h | h | h | h | h | h | h | h
  · have := half T 1 0 12 (fun i => by have : (((T i).1:ℕ):ℝ) ≤ 12 := by exact_mod_cast h i
                                       linarith) t
    left; linarith
  · have := half T 0 1 12 (fun i => by have : (((T i).2:ℕ):ℝ) ≤ 12 := by exact_mod_cast h i
                                       linarith) t
    right; right; left; linarith
  · have := half T (-1) 0 (-19) (fun i => by have : (19:ℝ) ≤ (((T i).1:ℕ):ℝ) := by exact_mod_cast h i
                                             linarith) t
    right; left; linarith
  · have := half T 0 (-1) (-19) (fun i => by have : (19:ℝ) ≤ (((T i).2:ℕ):ℝ) := by exact_mod_cast h i
                                             linarith) t
    right; right; right; linarith
  · have := half T 1 1 24 (fun i => by
      have : (((T i).1:ℕ):ℝ) + (((T i).2:ℕ):ℝ) ≤ 24 := by exact_mod_cast h i
      linarith) t
    by_cases h' : 30 * ((aff (NV ∘ T) t).1:ℝ) ≤ 12
    · left; exact h'
    · right; right; left; linarith
  · have := half T (-1) (-1) (-37) (fun i => by
      have : (37:ℝ) ≤ (((T i).1:ℕ):ℝ) + (((T i).2:ℕ):ℝ) := by exact_mod_cast h i
      linarith) t
    by_cases h' : 18 < 30 * ((aff (NV ∘ T) t).1:ℝ)
    · right; left; exact h'
    · right; right; right; linarith
  · have := half T (-1) 1 (-6) (fun i => by
      have : (((T i).2:ℕ):ℝ) + 6 ≤ (((T i).1:ℕ):ℝ) := by exact_mod_cast h i
      linarith) t
    by_cases h' : 30 * ((aff (NV ∘ T) t).2:ℝ) ≤ 12
    · right; right; left; exact h'
    · right; left; linarith
  · have := half T 1 (-1) (-6) (fun i => by
      have : (((T i).1:ℕ):ℝ) + 6 ≤ (((T i).2:ℕ):ℝ) := by exact_mod_cast h i
      linarith) t
    by_cases h' : 30 * ((aff (NV ∘ T) t).1:ℝ) ≤ 12
    · left; exact h'
    · right; right; right; linarith

lemma g0_Ug (x : I × I) (s : I) (h0 : (0:ℝ) < s) (h1 : (s:ℝ) < 1) 
    (b1 : 6 ≤ 30 * (x.1:ℝ)) (b2 : 30 * (x.1:ℝ) ≤ 24) (b3 : 6 ≤ 30 * (x.2:ℝ)) (b4 : 30 * (x.2:ℝ) ≤ 24)
    (hp : 5 * (x.1:ℝ) - 2 ≠ s) (hq : 5 * (x.2:ℝ) - 2 ≠ s) : g0 x ∈ Ug s := by
  refine stp_good kkz _ _ (kkz_h _ _) s h0 h1 ?_
  have : ¬ 0 < sg (5 * (x.1:ℝ) - 2) (5 * (x.2:ℝ) - 2) 0 := by
    intro h
    rcases sg_pos h with h | h | h | h | h <;> linarith
  change ∀ j, QQ (5 * (x.1:ℝ) - 2) (5 * (x.2:ℝ) - 2) 0 j ≠ s
  rw [QQ_eq this]
  intro j
  fin_cases j
  · exact hp
  · exact hq
  · change 5 * (x.1:ℝ) - 2 + 0 ≠ s; rwa [add_zero]
  · change 5 * (x.2:ℝ) - 2 + 0 ≠ s; rwa [add_zero]

def goodN {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) : Prop :=
  (∀ i, 6 ≤ ((T i).1:ℕ) ∧ ((T i).1:ℕ) ≤ 24 ∧ 6 ≤ ((T i).2:ℕ) ∧ ((T i).2:ℕ) ≤ 24) ∧
  ∀ j, 0 < (s j:ℕ) ∧ (s j:ℕ) < 30 ∧
    ((∀ i, 5 * ((T i).1:ℕ) + 1 ≤ (s j:ℕ) + 60) ∨ (∀ i, (s j:ℕ) + 61 ≤ 5 * ((T i).1:ℕ))) ∧
    ((∀ i, 5 * ((T i).2:ℕ) + 1 ≤ (s j:ℕ) + 60) ∨ (∀ i, (s j:ℕ) + 61 ≤ 5 * ((T i).2:ℕ)))

instance {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) : Decidable (goodN s T) := by
  unfold goodN; infer_instance

lemma good_Ug {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) (h : goodN s T) (j : Fin r) (t : Dl p) :
    g0 (aff (NV ∘ T) t) ∈ Ug (NI (s j)) := by
  obtain ⟨hb, hs⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hs j
  have k1 : (0:ℝ) < ((s j:ℕ):ℝ) := by exact_mod_cast h1
  have k2 : ((s j:ℕ):ℝ) < 30 := by exact_mod_cast h2
  have b1 := half T (-1) 0 (-6) (fun i => by 
    have : (6:ℝ) ≤ (((T i).1:ℕ):ℝ) := by exact_mod_cast (hb i).1
    linarith) t
  have b2 := half T 1 0 24 (fun i => by 
    have : (((T i).1:ℕ):ℝ) ≤ 24 := by exact_mod_cast (hb i).2.1
    linarith) t
  have b3 := half T 0 (-1) (-6) (fun i => by 
    have : (6:ℝ) ≤ (((T i).2:ℕ):ℝ) := by exact_mod_cast (hb i).2.2.1
    linarith) t
  have b4 := half T 0 1 24 (fun i => by 
    have : (((T i).2:ℕ):ℝ) ≤ 24 := by exact_mod_cast (hb i).2.2.2
    linarith) t
  refine g0_Ug _ _ (by rw [NI_val]; linarith) (by rw [NI_val]; linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ?_ ?_
  · rw [NI_val]
    rcases h3 with h | h
    · have := half T 5 0 ((s j:ℕ) + 59) (fun i => by
        have : 5 * (((T i).1:ℕ):ℝ) + 1 ≤ (s j:ℕ) + 60 := by exact_mod_cast h i
        linarith) t
      intro e; linarith
    · have := half T (-5) 0 (-((s j:ℕ) + 61)) (fun i => by
        have : ((s j:ℕ):ℝ) + 61 ≤ 5 * (((T i).1:ℕ):ℝ) := by exact_mod_cast h i
        linarith) t
      intro e; linarith
  · rw [NI_val]
    rcases h4 with h | h
    · have := half T 0 5 ((s j:ℕ) + 59) (fun i => by
        have : 5 * (((T i).2:ℕ):ℝ) + 1 ≤ (s j:ℕ) + 60 := by exact_mod_cast h i
        linarith) t
      intro e; linarith
    · have := half T 0 (-5) (-((s j:ℕ) + 61)) (fun i => by
        have : ((s j:ℕ):ℝ) + 61 ≤ 5 * (((T i).2:ℕ):ℝ) := by exact_mod_cast h i
        linarith) t
      intro e; linarith

/-! ### chains from grid data -/

def ST {p : ℕ} (T : Fin p → N31 × N31) : C(Dl p, Xs ZZ2) := g0.comp (aff (NV ∘ T))
def RN {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) : DA I (Xs ZZ2) r p :=
  Finsupp.single (NI ∘ s, ST T) 1
def EN {p r : ℕ} (s : Fin r → N31) : TC (N31 × N31) p →ₗ[ℤ] DA I (Xs ZZ2) r p :=
  iR (NI ∘ s) ∘ₗ push g0 ∘ₗ tm NV
def FN {p r : ℕ} (T : Fin p → N31 × N31) : TC N31 r →ₗ[ℤ] DA I (Xs ZZ2) r p :=
  iL (ST T) ∘ₗ tm NI

lemma EN_single {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) :
    EN s (Finsupp.single T 1) = RN s T := by
  unfold EN RN
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tm_single, push_single, iR_single]; rfl
lemma FN_single {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) :
    FN T (Finsupp.single s 1) = RN s T := by
  unfold FN RN
  rw [LinearMap.comp_apply, tm_single, iL_single]
lemma ddl_RN {p r : ℕ} (s : Fin r → N31) (T : Fin (p+1) → N31 × N31) :
    ddl r p (RN s T) = EN s (tb p (Finsupp.single T 1)) := by
  rw [← EN_single]
  unfold EN
  simp only [LinearMap.comp_apply]
  rw [ddl_iR, bd_push, tb_tm]
lemma dlt_RN {p r : ℕ} (s : Fin (r+1) → N31) (T : Fin p → N31 × N31) :
    dlt r p (RN s T) = FN T (tb r (Finsupp.single s 1)) := by
  rw [← FN_single]
  unfold FN
  simp only [LinearMap.comp_apply]
  rw [dlt_iL, tb_tm]

lemma tb1 {V : Type} (a : V) : tb 0 (Finsupp.single ![a] 1) = Finsupp.single ![] 1 := by
  rw [tb_single, Fin.sum_univ_one]
  have h0 : (![a] : Fin 1 → V) ∘ Fin.succAbove 0 = ![] := Subsingleton.elim _ _
  rw [h0]; simp
lemma tb2 {V : Type} (a b : V) : tb 1 (Finsupp.single ![a, b] 1) =
    Finsupp.single ![b] 1 - Finsupp.single ![a] 1 := by
  rw [tb_single, Fin.sum_univ_two]
  have h0 : (![a, b] : Fin 2 → V) ∘ Fin.succAbove 0 = ![b] := by funext i; fin_cases i; rfl
  have h1 : (![a, b] : Fin 2 → V) ∘ Fin.succAbove 1 = ![a] := by funext i; fin_cases i; rfl
  rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]
lemma tb3 {V : Type} (a b c : V) : tb 2 (Finsupp.single ![a, b, c] 1) =
    Finsupp.single ![b, c] 1 - Finsupp.single ![a, c] 1 + Finsupp.single ![a, b] 1 := by
  rw [tb_single, Fin.sum_univ_three]
  have h0 : (![a, b, c] : Fin 3 → V) ∘ Fin.succAbove 0 = ![b, c] := by funext i; fin_cases i <;> rfl
  have h1 : (![a, b, c] : Fin 3 → V) ∘ Fin.succAbove 1 = ![a, c] := by funext i; fin_cases i <;> rfl
  have h2 : (![a, b, c] : Fin 3 → V) ∘ Fin.succAbove 2 = ![a, b] := by funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, one_smul,
    sub_eq_add_neg]
  norm_num

lemma ddl_RN3 {r : ℕ} (s : Fin r → N31) (A B C : N31 × N31) :
    ddl r 2 (RN s ![A, B, C]) = RN s ![B, C] - RN s ![A, C] + RN s ![A, B] := by
  rw [ddl_RN, tb3, map_add, map_sub, EN_single, EN_single, EN_single]
lemma ddl_RN2 {r : ℕ} (s : Fin r → N31) (A B : N31 × N31) :
    ddl r 1 (RN s ![A, B]) = RN s ![B] - RN s ![A] := by
  rw [ddl_RN, tb2, map_sub, EN_single, EN_single]
lemma dlt_RN1 {p : ℕ} (a : N31) (T : Fin p → N31 × N31) : dlt 0 p (RN ![a] T) = RN ![] T := by
  rw [dlt_RN, tb1, FN_single]
lemma dlt_RN2 {p : ℕ} (a b : N31) (T : Fin p → N31 × N31) :
    dlt 1 p (RN ![a, b] T) = RN ![b] T - RN ![a] T := by
  rw [dlt_RN, tb2, map_sub, FN_single, FN_single]
lemma dlt_RN3 {p : ℕ} (a b c : N31) (T : Fin p → N31 × N31) :
    dlt 2 p (RN ![a, b, c] T) = RN ![b, c] T - RN ![a, c] T + RN ![a, b] T := by
  rw [dlt_RN, tb3, map_add, map_sub, FN_single, FN_single, FN_single]

lemma RN_GG {p r : ℕ} (s : Fin (r+1) → N31) (T : Fin p → N31 × N31) (h : goodN s T) :
    RN s T ∈ GG (Ug (K := ZZ2)) (r+1) p :=
  single_GG (fun j t => good_Ug s T h j t) ⟨NI (s 0), good_Ug s T h 0⟩ 1
lemma RN_PD {p r : ℕ} (s : Fin r → N31) (T : Fin p → N31 × N31) (h : regN T) :
    RN s T ∈ PD I PZ r p := single_PD (fun t => reg_PZ T h t) 1

def T1 : N31 × N31 := (14, 16)
def T2 : N31 × N31 := (16, 14)
def A1 : N31 × N31 := (6, 16)
def A2 : N31 × N31 := (16, 6)
def B1 : N31 × N31 := (14, 24)
def B2 : N31 × N31 := (24, 14)
def C1 : N31 × N31 := (0, 0)
def C2 : N31 × N31 := (30, 0)
def C3 : N31 × N31 := (30, 30)
def C4 : N31 × N31 := (0, 30)

abbrev sn {p : ℕ} (T : Fin p → N31 × N31) : TC (N31 × N31) p := Finsupp.single T 1

def hexN : TC (N31 × N31) 3 :=
  sn ![A1, A2, T2] - sn ![A1, T1, T2] + sn ![T1, T2, B2] - sn ![T1, B1, B2] + sn ![A1, T1, B1] - sn ![A2, T2, B2]
def outN : TC (N31 × N31) 3 :=
  - sn ![A1, A2, C1] + sn ![A2, C1, C2] - sn ![A2, B2, C2] + sn ![B2, C2, C3] + sn ![B1, B2, C3]
    + sn ![B1, C3, C4] + sn ![A1, B1, C4] - sn ![A1, C1, C4]

lemma tb_hexout : tb 2 (hexN + outN) = sn ![C1, C2] + sn ![C2, C3] + sn ![C3, C4] - sn ![C1, C4] := by
  unfold hexN outN sn
  simp only [map_add, map_sub, map_neg, tb3]
  abel

def y1 : DA I (Xs ZZ2) 1 3 :=
  RN ![25] ![A1, A2, T2] - RN ![25] ![A1, T1, T2] + RN ![5] ![T1, T2, B2] - RN ![5] ![T1, B1, B2]
    + RN ![15] ![A1, T1, B1] - RN ![15] ![A2, T2, B2]
def y2 : DA I (Xs ZZ2) 2 2 :=
  RN ![15, 25] ![A2, T2] - RN ![5, 25] ![T1, T2] - RN ![15, 25] ![A1, T1] - RN ![5, 15] ![T2, B2]
    + RN ![5, 15] ![T1, B1]
def y3 : DA I (Xs ZZ2) 3 1 := RN ![5, 15, 25] ![T2] - RN ![5, 15, 25] ![T1]

lemma y1_GG : y1 ∈ GG (Ug (K := ZZ2)) 1 3 := by
  unfold y1
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;> exact RN_GG _ _ (by decide)
lemma y2_GG : y2 ∈ GG (Ug (K := ZZ2)) 2 2 := by
  unfold y2
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    ?_ ?_) ?_) ?_) ?_ <;> exact RN_GG _ _ (by decide)
lemma y3_GG : y3 ∈ GG (Ug (K := ZZ2)) 3 1 := by
  unfold y3
  refine Submodule.sub_mem _ ?_ ?_ <;> exact RN_GG _ _ (by decide)

lemma dlt_y1 : dlt 0 3 y1 = EN ![] hexN := by
  unfold y1 hexN sn
  simp only [map_add, map_sub, dlt_RN1, EN_single]

lemma e1_mem : dlt 1 2 y2 - ddl 1 2 y1 ∈ PD I PZ 1 2 := by
  have : dlt 1 2 y2 - ddl 1 2 y1 = RN ![15] ![A1, B1] - RN ![15] ![A2, B2] - RN ![25] ![A1, A2]
      + RN ![5] ![B1, B2] := by
    unfold y1 y2
    simp only [map_add, map_sub, dlt_RN2, ddl_RN3]
    abel
  rw [this]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
    exact RN_PD _ _ (by decide)

lemma e2_mem : dlt 2 1 y3 - ddl 2 1 y2 ∈ PD I PZ 2 1 := by
  have : dlt 2 1 y3 - ddl 2 1 y2 = RN ![15, 25] ![A2] - RN ![15, 25] ![A1] + RN ![5, 15] ![B2]
      - RN ![5, 15] ![B1] := by
    unfold y3 y2
    simp only [map_add, map_sub, dlt_RN3, ddl_RN2]
    abel
  rw [this]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
    exact RN_PD _ _ (by decide)

lemma aff_one (l : Fin 1 → I × I) : aff l (idt 1 0) = l 0 := by
  have h : (idt 1 0 : Dl 1) 0 = 1 := by
    have := (idt 1 0 : Dl 1).2.2
    rw [Fin.sum_univ_one] at this; exact this
  rw [aff_prod]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((aff _ _ : I) : ℝ) = _
    rw [aff_I, Fin.sum_univ_one, h, one_mul]
  · change ((aff _ _ : I) : ℝ) = _
    rw [aff_I, Fin.sum_univ_one, h, one_mul]

lemma dc (n m : N31) : decide (5 * ((NI n : I) : ℝ) - 2 ≤ ((NI m : I) : ℝ)) = decide (5 * (n:ℕ) ≤ (m:ℕ) + 60) := by
  rw [decide_eq_decide, NI_val, NI_val]
  constructor
  · intro h
    have : 5 * ((n:ℕ):ℝ) ≤ (m:ℕ) + 60 := by linarith
    exact_mod_cast this
  · intro h
    have : 5 * ((n:ℕ):ℝ) ≤ (m:ℕ) + 60 := by exact_mod_cast h
    linarith

lemma Phi_RN (a b c : N31) (T : N31 × N31) : Phi (RN ![a, b, c] ![T]) =
    ddy (decide (5 * (T.1:ℕ) ≤ (a:ℕ) + 60)) (decide (5 * (T.1:ℕ) ≤ (b:ℕ) + 60)) (decide (5 * (T.1:ℕ) ≤ (c:ℕ) + 60))
      (decide (5 * (T.2:ℕ) ≤ (a:ℕ) + 60)) (decide (5 * (T.2:ℕ) ≤ (b:ℕ) + 60)) (decide (5 * (T.2:ℕ) ≤ (c:ℕ) + 60)) := by
  unfold RN
  rw [Phi_single]
  have : ST ![T] (idt 1 0) = g0 (NV T) := congrArg g0 (aff_one _)
  rw [this]
  simp only [← dc]
  rfl

lemma Phi_y3 : Phi y3 ≠ 0 := by
  unfold y3
  rw [map_sub, Phi_RN, Phi_RN]
  decide

end

end OMAx

namespace OMAx

open unitInterval MeasureTheory Filter Topology AffSp
open scoped ENNReal

noncomputable section

lemma push_P {V X : Type} [TopologicalSpace V] [TopologicalSpace X] [AffSp V] (g : C(V, X)) (P : Set X)
    (h : ∀ v, g v ∈ P) {p : ℕ} (c : TC V p) : push g c ∈ Sp (InP P) p := by
  refine map_mem_supported Set.univ _ (push g) (fun l _ => ?_) c (by simp [Finsupp.mem_supported])
  rw [push_single]
  exact Finsupp.single_mem_supported ℤ 1 (fun t => h _)

lemma aff_c {p : ℕ} (a : I) (l : Fin p → I) (t : Dl p) (h : ∀ i, l i = a) : aff l t = a := by
  have : l = fun _ => a := funext h
  rw [this]; exact aff_const_I a t

def vc (a : I) : C(I × I, (I × I) × I) := ⟨fun v => (v, a), by fun_prop⟩

lemma vc_aff (a : I) {p : ℕ} (l : Fin p → I × I) (t : Dl p) : vc a (aff l t) = aff (vc a ∘ l) t :=
  Prod.ext rfl (aff_const_I a t).symm

/-- a tube over a segment inside a side of the square -/
lemma tube (H : C((I × I) × I, Xs ZZ2)) (A : C(I, I × I))
    (hA : ∀ {p : ℕ} (l : Fin p → I) (t : Dl p), A (aff l t) = aff (A ∘ l) t)
    (hH : ∀ a t, H (A a, t) ∈ PZ) (x y : N31) (T : Fin 2 → N31 × N31) (hT : NV ∘ T = A ∘ ![NI x, NI y]) :
    push H (Pr 0 1 2 (tm NV (sn T))) ∈ Sp (InP PZ) 3 := by
  have e : tm NV (sn T) = tm A (Finsupp.single ![NI x, NI y] 1) := by
    unfold sn
    rw [tm_single, tm_single, hT]
  rw [e, ← tm_Pr]
  let A' : C(I × I, (I × I) × I) := ⟨fun x => (A x.1, x.2), by fun_prop⟩
  have := push_tm H A' (H.comp A') rfl (fun l t => Prod.ext (hA _ t) rfl)
    (Pr (0:I) 1 2 (Finsupp.single ![NI x, NI y] 1))
  refine (congrArg (· ∈ Sp (InP PZ) 3) this).mpr ?_
  exact push_P _ _ (fun v => hH _ _) _

lemma NI_zero : NI 0 = 0 := Subtype.ext (by rw [NI_val]; norm_num)
lemma NI_last : NI 30 = 1 := Subtype.ext (by
  rw [NI_val]
  have : ((30 : N31) : ℕ) = 30 := rfl
  rw [this]; norm_num)

def s1 (a : I) : C(I, I × I) := ⟨fun b => (a, b), by fun_prop⟩
def s2 (a : I) : C(I, I × I) := ⟨fun b => (b, a), by fun_prop⟩
lemma s1_aff (a : I) {p : ℕ} (l : Fin p → I) (t : Dl p) : s1 a (aff l t) = aff (s1 a ∘ l) t :=
  Prod.ext (aff_const_I a t).symm rfl
lemma s2_aff (a : I) {p : ℕ} (l : Fin p → I) (t : Dl p) : s2 a (aff l t) = aff (s2 a ∘ l) t :=
  Prod.ext rfl (aff_const_I a t).symm

lemma EN_mem {p : ℕ} (T : Fin p → N31 × N31) (Q : ∀ p, Set (C(Dl p, Xs ZZ2))) (h : ST T ∈ Q p) :
    push g0 (tm NV (sn T)) ∈ Sp Q p := by
  unfold sn
  rw [tm_single, push_single]
  exact Finsupp.single_mem_supported ℤ 1 h

lemma sm_of {p : ℕ} (s : N31) (T : Fin p → N31 × N31) (h : goodN ![s] T) :
    push g0 (tm NV (sn T)) ∈ Sp (Sm (Ug (K := ZZ2))) p :=
  EN_mem T _ ⟨NI s, fun t => good_Ug ![s] T h 0 t⟩

lemma hex_sm : push g0 (tm NV hexN) ∈ Sp (Sm (Ug (K := ZZ2))) 3 := by
  unfold hexN
  simp only [map_add, map_sub]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact sm_of 25 _ (by decide)
  · exact sm_of 25 _ (by decide)
  · exact sm_of 5 _ (by decide)
  · exact sm_of 5 _ (by decide)
  · exact sm_of 15 _ (by decide)
  · exact sm_of 15 _ (by decide)

lemma out_P : push g0 (tm NV outN) ∈ Sp (InP PZ) 3 := by
  unfold outN
  simp only [map_add, map_sub, map_neg]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_ <;>
  exact EN_mem _ _ (fun t => reg_PZ _ (by decide) t)

theorem no_G (G : C(I × (Fin 2 → I), Xs ZZ2)) (h0 : ∀ s, G (0, s) = zL2 (cp s))
    (hb : ∀ t, ∀ s ∈ Cube.boundary (Fin 2), G (t, s) ∈ PZ) (h1 : ∀ s, G (1, s) ∈ PZ) : False := by
  let H : C((I × I) × I, Xs ZZ2) := ⟨fun x => G (x.2, ![x.1.1, x.1.2]), by
    refine G.continuous.comp (continuous_snd.prodMk (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst⟩
  have H0 : H.comp (vc 0) = g0 := by
    refine ContinuousMap.ext fun v => ?_
    exact h0 ![v.1, v.2]
  set c : TC (I × I) 3 := tm NV (hexN + outN) with hc
  set w := push H (Pr 0 1 3 c) with hw
  set z := push g0 (tm NV hexN) with hz
  have b0 : push H (tm (fun v => (v, (0:I))) c) = z + push g0 (tm NV outN) := by
    refine (push_tm H (vc 0) g0 H0.symm (vc_aff 0) c).trans ?_
    rw [hc, map_add, map_add]
  have b1 : push H (tm (fun v => (v, (1:I))) c) ∈ Sp (InP PZ) 3 := by
    refine (congrArg (· ∈ Sp (InP PZ) 3) (push_tm H (vc 1) (H.comp (vc 1)) rfl (vc_aff 1) c)).mpr ?_
    exact push_P _ _ (fun v => h1 _) c
  have b2 : push H (Pr 0 1 2 (tb 2 c)) ∈ Sp (InP PZ) 3 := by
    rw [hc, tb_tm, tb_hexout]
    simp only [map_add, map_sub]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · refine tube H (s2 0) (s2_aff 0) (fun a t => hb _ _ ⟨1, Or.inl rfl⟩) 0 30 _ ?_
      funext i; fin_cases i
      · exact Prod.ext rfl NI_zero
      · exact Prod.ext rfl NI_zero
    · refine tube H (s1 1) (s1_aff 1) (fun a t => hb _ _ ⟨0, Or.inr rfl⟩) 0 30 _ ?_
      funext i; fin_cases i
      · exact Prod.ext NI_last rfl
      · exact Prod.ext NI_last rfl
    · refine tube H (s2 1) (s2_aff 1) (fun a t => hb _ _ ⟨1, Or.inr rfl⟩) 30 0 _ ?_
      funext i; fin_cases i
      · exact Prod.ext rfl NI_last
      · exact Prod.ext rfl NI_last
    · refine tube H (s1 0) (s1_aff 0) (fun a t => hb _ _ ⟨0, Or.inl rfl⟩) 0 30 _ ?_
      funext i; fin_cases i
      · exact Prod.ext NI_zero rfl
      · exact Prod.ext NI_zero rfl
  have hbd : bd 3 (-w) - z ∈ Sp (InP PZ) 3 := by
    have : bd 3 (-w) - z = push g0 (tm NV outN) - push H (tm (fun v => (v, (1:I))) c)
        + push H (Pr 0 1 2 (tb 2 c)) := by
      rw [map_neg, hw, bd_push, tb_Pr, map_sub, map_sub, b0]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.sub_mem _ out_P b1) b2
  have hzb : bd 2 z ∈ Sp (InP PZ) 2 := by
    have h := bd_mem (InP PZ) (stable_InP PZ) _ hbd
    rw [map_sub, bd_bd, zero_sub] at h
    exact (Submodule.neg_mem_iff _).1 h
  obtain ⟨w', hw', hd⟩ := small_bd Ug Ug_open Ug_cover PZ (-w) z hex_sm hbd hzb
  have hEz : dlt 0 3 y1 = iR (NI ∘ ![]) z := by rw [dlt_y1]; rfl
  refine Phi_y3 (count (iR (NI ∘ ![]) w') ?_ y1 y2 y3 y1_GG y2_GG y3_GG ?_ e1_mem e2_mem)
  · refine map_mem_supported _ _ _ (fun τ hτ => ?_) w' hw'
    rw [iR_single]
    exact single_GG (fun i => i.elim0) hτ _
  · rw [hEz, ddl_iR, ← map_sub]
    refine map_mem_supported _ _ _ (fun τ hτ => ?_) _ hd
    rw [iR_single]
    exact single_PD hτ _

theorem aLoop_ne : ¬ GenLoop.Homotopic aLoop GenLoop.const := by
  intro h
  obtain ⟨G, h0, hb, h1⟩ := lift_G h
  exact no_G G h0 hb h1

theorem disproof_x : ¬ (type_of% @OMA.S_mo_435612.main) := disproof_of aLoop_ne

end

end OMAx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435612.main) :=
  OMAx.disproof_x

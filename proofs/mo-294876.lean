import OMAStatements.S_mo_294876

namespace OMA.S_mo_294876

open Cardinal Filter
open scoped Topology

universe u

structure RealBanach where
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  [complete : CompleteSpace carrier]

instance RealBanach.instGroup (X : RealBanach.{u}) : NormedAddCommGroup X.carrier := X.group
instance RealBanach.instSpace (X : RealBanach.{u}) : NormedSpace ℝ X.carrier := X.space
instance RealBanach.instComplete (X : RealBanach.{u}) : CompleteSpace X.carrier := X.complete

instance : CoeSort RealBanach.{u} (Type u) := ⟨RealBanach.carrier⟩

def Schur (X : RealBanach.{u}) : Prop :=
  ∀ x : ℕ → X, (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0)) →
    Tendsto x atTop (𝓝 0)

structure Sizes (μ : Cardinal.{u}) : Prop where
  infinite : ℵ₀ ≤ μ
  fixed : μ ^ ℵ₀ = μ
  nextFixed : (Order.succ μ) ^ ℵ₀ = Order.succ μ
  points : ∀ (E : Type u) [MetricSpace E], #E ≤ (dens E) ^ ℵ₀
  small : ∀ (E : Type u) [MetricSpace E], dens E ≤ μ → #E ≤ μ

def Estimate (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ v : ℕ → E, (∃ M : ℝ, ∀ n, ‖v n‖ ≤ M) → ∀ ε : ℝ, 0 < ε →
    ∃ (L : Submodule ℝ E) (_ : FiniteDimensional ℝ L) (f : E →L[ℝ] ℝ),
      ‖f‖ ≤ 1 ∧ ∃ᶠ n in atTop, Metric.infDist (v n) (L : Set E) ≤ f (v n) + ε

def BallQuotient {E F : RealBanach.{u}} (q : E →L[ℝ] F) : Prop :=
  ‖q‖ ≤ 1 ∧ ∀ y : F, ∀ r : ℝ, ‖y‖ < r → ∃ x : E, q x = y ∧ ‖x‖ < r

structure EstimateRules : Prop where
  finite : ∀ E : RealBanach.{u}, FiniteDimensional ℝ E → Estimate E
  pull : ∀ (E F : RealBanach.{u}) (q : E →L[ℝ] F),
    BallQuotient q → FiniteDimensional ℝ q.ker → Estimate F → Estimate E
  sums : ∀ (ι : Type u) (E : ι → RealBanach.{u}),
    (∀ i, Estimate (E i)) → Estimate (lp (fun i => (E i).carrier) 1)
  detect : ∀ (E : RealBanach.{u}) (v : ℕ → E), Estimate E →
    (∃ M : ℝ, ∀ n, ‖v n‖ ≤ M) → (∀ i j, i ≠ j → 2 / 5 < ‖v i - v j‖) →
    ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∃ᶠ n in atTop, 1 / 8 < f (v n)

def HasEstimateQuotient {Y W : RealBanach.{u}} (w : Y →ₗᵢ[ℝ] W) : Prop :=
  ∃ (U : RealBanach.{u}) (q : W →L[ℝ] U), BallQuotient q ∧
    q.ker = w.toLinearMap.range ∧ Estimate U

def Forces (μ : Cardinal.{u}) {Y Z W : RealBanach.{u}}
    (e : Y →ₗᵢ[ℝ] Z) (w : Y →ₗᵢ[ℝ] W) : Prop :=
  ∀ (V : RealBanach.{u}) (B : W →L[ℝ] V), #(Set.range B) ≤ μ →
    ∃ H : Z →L[ℝ] V, ‖H‖ ≤ ‖B‖ ∧ ∀ y : Y, H (e y) = B (w y)

def CompactSource (Z : RealBanach.{u}) : Prop :=
  ∀ V : RealBanach.{u}, Schur V → ∀ R : Z →L[ℝ] V, IsCompactOperator R

abbrev Mark := ∀ (Y W : RealBanach.{u}), (Y →ₗᵢ[ℝ] W) → Prop

def Available (μ : Cardinal.{u}) (P : Mark.{u}) : Prop :=
  ∀ Y : RealBanach.{u}, TopologicalSpace.SeparableSpace Y →
    ∃ (W : RealBanach.{u}) (w : Y →ₗᵢ[ℝ] W),
      dens W ≤ Order.succ μ ∧ HasEstimateQuotient w ∧ P Y W w

def Attached (P : Mark.{u}) (X : RealBanach.{u}) : Prop :=
  ∀ x : ℕ → X, ∃ (Y : RealBanach.{u}) (i : Y →ₗᵢ[ℝ] X),
    TopologicalSpace.SeparableSpace Y ∧ (∀ n, x n ∈ Set.range i) ∧
    ∃ (W : RealBanach.{u}) (w : Y →ₗᵢ[ℝ] W) (J : W →L[ℝ] X),
      P Y W w ∧ ∀ y : Y, J (w y) = (1 / 64 : ℝ) • i y

def FactorMark (μ : Cardinal.{u}) : Mark.{u} :=
  fun Y _ w => ∃ (Z : RealBanach.{u}) (e : Y →ₗᵢ[ℝ] Z),
    CompactSource Z ∧ Forces μ e w

private theorem points_of_dense (E : Type u) [MetricSpace E] :
    #E ≤ (dens E) ^ ℵ₀ := by
  let A : Set Cardinal.{u} := {c | ∃ s : Set E, Dense s ∧ #s = c}
  have hA : A.Nonempty := ⟨_, Set.univ, dense_univ, rfl⟩
  have hd : dens E ∈ A := by
    obtain ⟨c, hc, hmin⟩ := wellFounded_lt.has_min A hA
    have heq : sInf A = c :=
      le_antisymm (csInf_le' hc) (le_csInf hA (fun b hb => le_of_not_gt (hmin b hb)))
    change sInf A ∈ A
    rwa [heq]
  obtain ⟨s, hs, hs'⟩ := hd
  have approx : ∀ x : E, ∃ a : ℕ → s, Tendsto (fun n => (a n : E)) atTop (𝓝 x) := by
    intro x
    obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp (hs x)
    exact ⟨fun n => ⟨a n, ha n⟩, ht⟩
  choose a ha using approx
  have hinj : Function.Injective a := by
    intro x y h
    have hx := ha x
    rw [h] at hx
    exact tendsto_nhds_unique hx (ha y)
  simpa [Cardinal.mk_arrow, hs'] using Cardinal.mk_le_of_injective hinj

private theorem union_cap {ι A : Type u} (s : ι → Set A) {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hi : #ι ≤ c) (hs : ∀ i, #(s i) ≤ c) :
    #(⋃ i, s i) ≤ c := by
  have hsup : (⨆ i, #(s i)) ≤ c := ciSup_le' hs
  calc
    _ ≤ #ι * ⨆ i, #(s i) := Cardinal.mk_iUnion_le s
    _ ≤ c * c := by gcongr
    _ = c := Cardinal.mul_eq_self hc

private theorem next_fixed {μ : Cardinal.{u}} (hi : ℵ₀ ≤ μ) (hm : μ ^ ℵ₀ = μ) :
    (Order.succ μ) ^ ℵ₀ = Order.succ μ := by
  let D := Order.succ μ
  let J := D.ord.ToType
  let N := (ℵ₀ : Cardinal.{u}).out
  have hj : #J = D := by simp [J]
  have hn : #N = ℵ₀ := Cardinal.mk_out _
  have hμ : μ < D := Order.lt_succ _
  have hd : ℵ₀ ≤ D := hi.trans hμ.le
  have seg : ∀ j : J, #(Set.Iic j) ≤ μ := by
    intro j
    have ho := Ordinal.typein_lt_type (α := D.ord.ToType) (· < ·) j
    rw [Ordinal.type_toType] at ho
    have hlt : #(Set.Iio j) < D := Cardinal.lt_ord.mp ho
    have hle : #(Set.Iio j) ≤ μ := Order.lt_succ_iff.mp hlt
    have hsub : Set.Iic j ⊆ insert j (Set.Iio j) := by
      intro k hk
      rcases lt_or_eq_of_le (show k ≤ j from hk) with hl | he
      · exact Set.mem_insert_iff.mpr (Or.inr hl)
      · exact Set.mem_insert_iff.mpr (Or.inl he)
    have h1 : (1 : Cardinal.{u}) ≤ μ := Cardinal.one_le_aleph0.trans hi
    calc
      _ ≤ #(Set.Iio j) + 1 :=
        (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_insert_le
      _ ≤ μ + μ := by gcongr
      _ = μ := Cardinal.add_eq_self hi
  have bounds (f : N → J) : ∃ j : J, ∀ n, f n ≤ j := by
    by_contra! h
    have hU : (⋃ n, Set.Iic (f n)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro j
      obtain ⟨n, hnj⟩ := h j
      exact Set.mem_iUnion.mpr ⟨n, hnj.le⟩
    have hu := union_cap (fun n => Set.Iic (f n)) hi (hn.le.trans hi) (fun n => seg (f n))
    rw [hU, Cardinal.mk_univ, hj] at hu
    exact hμ.not_ge hu
  let pieces (j : J) := Set.range (fun g : N → Set.Iic j => fun n => (g n : J))
  have cover : (⋃ j, pieces j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨j, h⟩ := bounds f
    exact Set.mem_iUnion.mpr ⟨j, (fun n => ⟨f n, h n⟩), rfl⟩
  have hp (j : J) : #(pieces j) ≤ D := by
    apply Cardinal.mk_range_le.trans
    rw [← Cardinal.power_def, hn]
    exact (Cardinal.power_le_power_right (seg j)).trans (hm.le.trans hμ.le)
  have hu := union_cap pieces hd hj.le hp
  rw [cover, Cardinal.mk_univ, ← Cardinal.power_def, hn, hj] at hu
  exact le_antisymm hu (Cardinal.self_le_power D Cardinal.one_le_aleph0)

theorem size_part (κ : Cardinal.{u}) :
    ∃ μ : Cardinal.{u}, κ ≤ μ ∧ Sizes μ := by
  let a := max κ ℵ₀
  have ha : ℵ₀ ≤ a := le_max_right _ _
  let μ := a ^ ℵ₀
  have ham : a ≤ μ := Cardinal.self_le_power a Cardinal.one_le_aleph0
  have hi : ℵ₀ ≤ μ := ha.trans ham
  have hm : μ ^ ℵ₀ = μ := by
    unfold μ
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
  refine ⟨μ, (le_max_left _ _).trans ham, hi, hm, ?_, points_of_dense, ?_⟩
  · exact next_fixed hi hm
  · intro E _ he
    exact (points_of_dense E).trans ((Cardinal.power_le_power_right he).trans_eq hm)

private theorem est_finite (E : RealBanach.{u}) (h : FiniteDimensional ℝ E) :
    Estimate E := by
  intro v _ ε hε
  refine ⟨⊤, by infer_instance, 0, by simp, ?_⟩
  apply Frequently.of_forall
  intro n
  rw [Metric.infDist_zero_of_mem (show v n ∈ ((⊤ : Submodule ℝ E) : Set E) from
    Submodule.mem_top)]
  simpa using hε.le

private theorem est_preimage (E F : RealBanach.{u}) (q : E →L[ℝ] F)
    (hq : BallQuotient q) (hk : FiniteDimensional ℝ q.ker)
    (L : Submodule ℝ F) (hL : FiniteDimensional ℝ L) :
    FiniteDimensional ℝ (L.comap q.toLinearMap) := by
  have hs : Function.Surjective q.toLinearMap := by
    intro y
    obtain ⟨x, hx, _⟩ := hq.2 y (‖y‖ + 1) (by linarith)
    exact ⟨x, hx⟩
  obtain ⟨g, hg⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hid (y : F) : q (g y) = y := LinearMap.congr_fun hg y
  have heq : L.comap q.toLinearMap = q.ker ⊔ L.map g := by
    ext x
    constructor
    · intro hx
      change q x ∈ L at hx
      apply Submodule.mem_sup.mpr
      refine ⟨x - g (q x), ?_, g (q x), ⟨q x, hx, rfl⟩, sub_add_cancel _ _⟩
      change q (x - g (q x)) = 0
      rw [map_sub, hid, sub_self]
    · intro hx
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      change q a = 0 at ha
      change q (a + g b) ∈ L
      rwa [map_add, ha, zero_add, hid]
  rw [heq]
  infer_instance

private theorem est_pull (E F : RealBanach.{u}) (q : E →L[ℝ] F)
    (hq : BallQuotient q) (hk : FiniteDimensional ℝ q.ker) (hf : Estimate F) :
    Estimate E := by
  rintro v ⟨M, hM⟩ ε hε
  have hb (n) : ‖q (v n)‖ ≤ M := by
    calc
      _ ≤ ‖q‖ * ‖v n‖ := q.le_opNorm _
      _ ≤ 1 * ‖v n‖ := mul_le_mul_of_nonneg_right hq.1 (norm_nonneg _)
      _ ≤ M := by simpa using hM n
  obtain ⟨L, hL, f, hfn, hfreq⟩ := hf (fun n => q (v n)) ⟨M, hb⟩ (ε / 2) (half_pos hε)
  let K := L.comap q.toLinearMap
  refine ⟨K, est_preimage E F q hq hk L hL, f.comp q, ?_, ?_⟩
  · exact (f.opNorm_comp_le q).trans
      ((mul_le_mul hfn hq.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  apply hfreq.mono
  intro n hn
  have hlt : Metric.infDist (q (v n)) (L : Set F) < f (q (v n)) + ε := by
    linarith
  obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff (show (L : Set F).Nonempty from
    ⟨0, L.zero_mem⟩)).mp hlt
  rw [dist_eq_norm] at hd
  obtain ⟨z, hz, hzn⟩ := hq.2 _ _ hd
  have hmem : v n - z ∈ (K : Set E) := by
    change q (v n - z) ∈ L
    rwa [map_sub, hz, sub_sub_cancel]
  apply (Metric.infDist_le_dist_of_mem hmem).trans
  rw [dist_eq_norm, sub_sub_cancel]
  exact hzn.le

private theorem est_detect (E : RealBanach.{u}) (v : ℕ → E) (he : Estimate E)
    (hb : ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M)
    (hs : ∀ i j, i ≠ j → 2 / 5 < ‖v i - v j‖) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∃ᶠ n in atTop, 1 / 8 < f (v n) := by
  obtain ⟨L, hL, f, hfn, hfreq⟩ := he v hb (1 / 40) (by norm_num)
  refine ⟨f, hfn, ?_⟩
  intro hneg
  have hnear : ∃ᶠ n in atTop, ∃ z : L, dist (v n) (z : E) < 1 / 6 := by
    apply (hfreq.and_eventually hneg).mono
    rintro n ⟨hn, hn'⟩
    have hlt : Metric.infDist (v n) (L : Set E) < 1 / 6 := by linarith
    obtain ⟨z, hz, hd⟩ := (Metric.infDist_lt_iff (show (L : Set E).Nonempty from
      ⟨0, L.zero_mem⟩)).mp hlt
    exact ⟨⟨z, hz⟩, hd⟩
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hnear
  choose z hz using hh
  obtain ⟨M, hM⟩ := hb
  let : ProperSpace L := FiniteDimensional.proper_real L
  have hball (n) : z n ∈ Metric.closedBall (0 : L) (M + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(z n : E)‖ ≤ M + 1
    have hd := dist_triangle (0 : E) (v (φ n)) (z n)
    rw [dist_zero_left, dist_zero_left] at hd
    linarith [hM (φ n), hz n]
  obtain ⟨a, _, ψ, hψ, ht⟩ :=
    (isCompact_closedBall (0 : L) (M + 1)).tendsto_subseq (x := z) hball
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1 / 60) (by norm_num))
  have hclose (n) (h : N ≤ n) : dist (v (φ (ψ n))) (a : E) < 1 / 6 + 1 / 60 :=
    (dist_triangle _ (z (ψ n) : E) _).trans_lt (add_lt_add (hz _) (hN n h))
  have hsep := hs _ _ ((hφ (hψ (Nat.lt_succ_self N))).ne)
  rw [← dist_eq_norm] at hsep
  have hd := dist_triangle (v (φ (ψ N))) (a : E) (v (φ (ψ (N + 1))))
  rw [dist_comm (a : E)] at hd
  linarith [hclose N le_rfl, hclose (N + 1) (Nat.le_succ _)]

section
variable {ι : Type u} [DecidableEq ι]

-- A finite head whose mass is close to the supremum of recurrent finite masses.
private theorem est_core (a : ℕ → ι → ℝ)
    (hb : ∃ M : ℝ, ∀ n, ∀ s : Finset ι, ∑ i ∈ s, a n i ≤ M)
    {d : ℝ} (hd : 0 < d) :
    ∃ (H : Finset ι) (p : ℕ → Prop), (∃ᶠ n in atTop, p n) ∧
      ∀ s : Finset ι, ∀ᶠ n in atTop, p n → ∑ i ∈ s \ H, a n i ≤ d := by
  let A : Set ℝ := {r | ∃ s : Finset ι, ∃ᶠ n in atTop, r ≤ ∑ i ∈ s, a n i}
  have ha : A.Nonempty := by
    refine ⟨0, ∅, Frequently.of_forall ?_⟩
    simp
  have hba : BddAbove A := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro r ⟨s, hr⟩
    obtain ⟨n, hn⟩ := hr.exists
    exact hn.trans (hM n s)
  obtain ⟨r, ⟨H, hH⟩, hr⟩ := exists_lt_of_lt_csSup ha (sub_lt_self (sSup A) hd)
  refine ⟨H, (fun n => r ≤ ∑ i ∈ H, a n i), hH, ?_⟩
  intro s
  have hsmall : ∀ᶠ n in atTop, ¬ r + d ≤ ∑ i ∈ s ∪ H, a n i := by
    by_contra hn
    have hc : r + d ∈ A := ⟨s ∪ H, hn⟩
    linarith [le_csSup hba hc]
  filter_upwards [hsmall] with n hn hp
  have hdis : Disjoint (s \ H) H := Finset.sdiff_disjoint
  rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union hdis] at hn
  linarith

-- Each chosen term has almost all its mass on the head and one fresh block.
private theorem est_blocks (a : ℕ → ι → ℝ) (b : ℕ → ℝ) (hn : ∀ n i, 0 ≤ a n i)
    (hs : ∀ n, HasSum (a n) (b n)) {d : ℝ} (hd : 0 < d)
    (H : Finset ι) (p : ℕ → Prop) (hp : ∃ᶠ n in atTop, p n)
    (hc : ∀ s : Finset ι, ∀ᶠ n in atTop, p n → ∑ i ∈ s \ H, a n i ≤ d) :
    ∃ (φ : ℕ → ℕ) (T : ℕ → Finset ι), StrictMono φ ∧ (∀ k, p (φ k)) ∧
      (∀ k, Disjoint H (T k)) ∧ (∀ k l, k < l → Disjoint (T k) (T l)) ∧
      ∀ k, b (φ k) - 2 * d ≤ ∑ i ∈ H ∪ T k, a (φ k) i := by
  have hh (n : ℕ) : ∃ s : Finset ι, b n - d < ∑ i ∈ s, a n i :=
    ((hs n).eventually (lt_mem_nhds (sub_lt_self (b n) hd))).exists
  choose s hs' using hh
  let A (m : ℕ) := (Finset.range m).biUnion s
  have hchoose (m : ℕ) : ∃ j ≥ m, p j ∧ ∑ i ∈ A m \ H, a j i ≤ d := by
    obtain ⟨j, hj, ht, hjm⟩ :=
      (hp.and_eventually ((hc (A m)).and (eventually_ge_atTop m))).exists
    exact ⟨j, hjm, hj, ht hj⟩
  choose pick hge hgood using hchoose
  let c : ℕ → ℕ := Nat.rec 0 (fun _ m => pick m + 1)
  let φ (k : ℕ) := pick (c k)
  have hcs (k) : c (k + 1) = φ k + 1 := rfl
  have hcm : StrictMono c := strictMono_nat_of_lt_succ fun k => by
    rw [hcs]
    exact Nat.lt_succ_of_le (hge _)
  have hlt {k l : ℕ} (h : k < l) : φ k < c l := by
    have hh := hcm.monotone (show k + 1 ≤ l from h)
    rwa [hcs] at hh
  let T (k : ℕ) := s (φ k) \ (A (c k) ∪ H)
  refine ⟨φ, T, fun k l h => (hlt h).trans_le (hge _), fun k => (hgood _).1, ?_, ?_, ?_⟩
  · intro k
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_union.mpr (Or.inr hi))
  · intro k l h
    apply Finset.disjoint_left.mpr
    intro i hi ht
    apply (Finset.mem_sdiff.mp ht).2
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
      ⟨φ k, Finset.mem_range.mpr (hlt h), (Finset.mem_sdiff.mp hi).1⟩))
  · intro k
    have hsub : s (φ k) ⊆ (H ∪ T k) ∪ (A (c k) \ H) := by
      intro i hi
      simp only [T, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hdis : Disjoint (H ∪ T k) (A (c k) \ H) := by
      apply Finset.disjoint_left.mpr
      intro i hi ht
      simp only [T, Finset.mem_union, Finset.mem_sdiff] at hi ht
      tauto
    have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := a (φ k)) hsub
      (fun i _ _ => hn _ i)
    rw [Finset.sum_union hdis] at hu
    have hsmall : ∑ i ∈ A (c k) \ H, a (φ k) i ≤ d := (hgood _).2
    linarith [hs' (φ k)]

end

section
variable {ι : Type u} {B : ι → Type u} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)]

private theorem est_dual_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) (x : X) : ‖f x‖ ≤ ‖x‖ :=
  (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _))

private theorem est_functional (hs : ∀ x : lp B 1, HasSum (fun i => ‖x i‖) ‖x‖)
    (g : ∀ i, B i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ∃ f : lp B 1 →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ x : lp B 1, HasSum (fun i => g i (x i)) (f x) := by
  have hsum (x : lp B 1) : Summable (fun i => g i (x i)) :=
    Summable.of_norm_bounded (hs x).summable (fun i => est_dual_le (hg i) (x i))
  let F : lp B 1 →ₗ[ℝ] ℝ := {
    toFun := fun x => ∑' i, g i (x i)
    map_add' := by
      intro x y
      change (∑' i, g i (x i + y i)) = _
      simp only [map_add]
      exact (hsum x).tsum_add (hsum y)
    map_smul' := by
      intro r x
      change (∑' i, g i (r • x i)) = r • ∑' i, g i (x i)
      simp only [map_smul]
      have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, g i (x i)) atTop
          (𝓝 (∑' i, g i (x i))) := (hsum x).hasSum
      have hu : HasSum (fun i => r • g i (x i)) (r • ∑' i, g i (x i)) := by
        change Tendsto (fun s : Finset ι => ∑ i ∈ s, r • g i (x i)) atTop
          (𝓝 (r • ∑' i, g i (x i)))
        simpa only [Finset.smul_sum] using ht.const_smul r
      exact hu.tsum_eq }
  have hb (x : lp B 1) : ‖F x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    refine le_of_tendsto_of_tendsto (hsum x).hasSum.norm (hs x) ?_
    apply Eventually.of_forall
    intro s
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => est_dual_le (hg i) _)
  refine ⟨F.mkContinuous 1 hb, F.mkContinuous_norm_le zero_le_one hb, ?_⟩
  exact fun x => (hsum x).hasSum

private theorem est_assign (v : ℕ → ∀ i, B i) (H : Finset ι)
    (g : ∀ i, B i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1)
    (T : ℕ → Finset ι) (hd : ∀ k, Disjoint H (T k))
    (hp : ∀ k l, k < l → Disjoint (T k) (T l)) :
    ∃ f : ∀ i, B i →L[ℝ] ℝ, (∀ i, ‖f i‖ ≤ 1) ∧
      (∀ i ∈ H, f i = g i) ∧ ∀ k, ∀ i ∈ T k, f i (v k i) = ‖v k i‖ := by
  have hex (i : ι) : ∃ f : B i →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ (i ∈ H → f = g i) ∧
      ∀ k, i ∈ T k → f (v k i) = ‖v k i‖ := by
    by_cases h : ∃ k, i ∈ T k
    · obtain ⟨k, hk⟩ := h
      have hi : i ∉ H := fun hh => Finset.disjoint_left.mp (hd k) hh hk
      have hex' : ∃ f : B i →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f (v k i) = ‖v k i‖ := by
        by_cases hz : v k i = 0
        · exact ⟨0, by simp, by simp [hz]⟩
        obtain ⟨f, hf, hf'⟩ := exists_dual_vector ℝ (v k i) (by simpa using hz)
        exact ⟨f, hf.le, by simpa using hf'⟩
      obtain ⟨f, hf, hf'⟩ := hex'
      refine ⟨f, hf, fun hh => (hi hh).elim, ?_⟩
      intro l hl
      rcases lt_trichotomy k l with hkl | rfl | hlk
      · exact (Finset.disjoint_left.mp (hp _ _ hkl) hk hl).elim
      · exact hf'
      · exact (Finset.disjoint_left.mp (hp _ _ hlk) hl hk).elim
    · exact ⟨g i, hg i, fun _ => rfl, fun k hk => (h ⟨k, hk⟩).elim⟩
  choose f hf heq hT using hex
  exact ⟨f, hf, heq, fun k i hi => hT i k hi⟩

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq ι]

-- Successive extraction on the finite head. The approximants are added in X.
private theorem est_head (he : ∀ i, Estimate (B i))
    (e : ∀ i, B i →ₗ[ℝ] X) (heq : ∀ i x, ‖e i x‖ = ‖x‖)
    (v : ℕ → ∀ i, B i) (hb : ∃ M : ℝ, ∀ n i, ‖v n i‖ ≤ M)
    (p : ℕ → Prop) (hp : ∃ᶠ n in atTop, p n) {d : ℝ} (hd : 0 < d)
    (H : Finset ι) :
    ∃ (L : Submodule ℝ X) (_ : FiniteDimensional ℝ L) (g : ∀ i, B i →L[ℝ] ℝ),
      (∀ i, ‖g i‖ ≤ 1) ∧ ∃ᶠ n in atTop, p n ∧ ∃ z ∈ L,
        ‖(∑ i ∈ H, e i (v n i)) - z‖ ≤ (∑ i ∈ H, g i (v n i)) + H.card * d := by
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by infer_instance, fun _ => 0, by simp, hp.mono ?_⟩
    intro n hn
    exact ⟨hn, 0, Submodule.zero_mem _, by simp⟩
  | @insert i H hi ih =>
    obtain ⟨L, hL, g, hg, hfreq⟩ := ih
    obtain ⟨φ, hφ, hall⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨M, hM⟩ := hb
    obtain ⟨K, hK, f, hf, hgood⟩ :=
      he i (fun n => v (φ n) i) ⟨M, fun n => hM _ _⟩ (d / 2) (half_pos hd)
    let g' : ∀ j, B j →L[ℝ] ℝ := Function.update g i f
    refine ⟨L ⊔ K.map (e i), by infer_instance, g', ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa [g'] using hf
      · simpa [g', h] using hg j
    refine frequently_atTop.mpr ?_
    intro N
    obtain ⟨n, hn, hN⟩ := (hgood.and_eventually
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
    obtain ⟨hpn, z, hz, hzn⟩ := hall n
    have hlt : Metric.infDist (v (φ n) i) (K : Set (B i)) < f (v (φ n) i) + d := by
      linarith
    obtain ⟨y, hy, hy'⟩ := (Metric.infDist_lt_iff (show (K : Set (B i)).Nonempty from
      ⟨0, K.zero_mem⟩)).mp hlt
    rw [dist_eq_norm] at hy'
    refine ⟨φ n, hN, hpn, e i y + z, ?_, ?_⟩
    · exact Submodule.mem_sup.mpr ⟨z, hz, e i y, ⟨y, hy, rfl⟩, add_comm _ _⟩
    have hg' : ∑ j ∈ H, g' j (v (φ n) j) = ∑ j ∈ H, g j (v (φ n) j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [g', hne]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hg', Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, show g' i = f from Function.update_self ..,
      add_sub_add_comm, ← map_sub]
    refine (norm_add_le _ _).trans ?_
    rw [heq]
    linarith

private theorem est_lower {a : ι → ℝ} {b : ℝ} (h : HasSum a b) (s : Finset ι)
    (hn : ∀ i, 0 ≤ a i) : (∑ i ∈ s, a i) ≤ b := by
  have ht : Tendsto (fun t : Finset ι => ∑ i ∈ t, a i) atTop (𝓝 b) := h
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hn i)

private theorem est_rest (x : X) (u : ι → X) (hu : HasSum u x)
    (hn : HasSum (fun i => ‖u i‖) ‖x‖) (H : Finset ι) :
    ‖x - ∑ i ∈ H, u i‖ ≤ ‖x‖ - ∑ i ∈ H, ‖u i‖ := by
  refine le_of_tendsto_of_tendsto (hu.sub_const (∑ i ∈ H, u i)).norm
    (hn.sub_const (∑ i ∈ H, ‖u i‖)) ?_
  filter_upwards [eventually_ge_atTop H] with s hs
  change ‖(∑ i ∈ s, u i) - ∑ i ∈ H, u i‖ ≤ (∑ i ∈ s, ‖u i‖) - ∑ i ∈ H, ‖u i‖
  rw [← Finset.sum_sdiff_eq_sub hs, ← Finset.sum_sdiff_eq_sub hs]
  exact norm_sum_le _ _

private theorem est_combine (x : X) (u : ι → X) (hu : HasSum u x)
    (a t : ι → ℝ) (y : ℝ) (ha : ∀ i, ‖u i‖ = a i)
    (hn : HasSum a ‖x‖) (ht : HasSum t y) (htb : ∀ i, ‖t i‖ ≤ a i)
    (H T : Finset ι) (hdis : Disjoint H T) (hT : ∀ i ∈ T, t i = a i)
    (z : X) (d δ : ℝ) (hz : ‖(∑ i ∈ H, u i) - z‖ ≤ (∑ i ∈ H, t i) + δ)
    (hm : ‖x‖ - 2 * d ≤ ∑ i ∈ H ∪ T, a i) :
    ‖x - z‖ ≤ y + (δ + 4 * d) := by
  have hnon (i) : 0 ≤ a i + t i := by
    have hb := htb i
    rw [Real.norm_eq_abs] at hb
    linarith [(abs_le.mp hb).1]
  have hlow : (∑ i ∈ H ∪ T, (a i + t i)) ≤ ‖x‖ + y :=
    est_lower (hn.add ht) (H ∪ T) hnon
  rw [Finset.sum_union hdis, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_congr rfl hT] at hlow
  rw [Finset.sum_union hdis] at hm
  have hnu : HasSum (fun i => ‖u i‖) ‖x‖ := by simpa only [ha] using hn
  have hr := est_rest x u hu hnu H
  simp only [ha] at hr
  have htri := norm_add_le (x - ∑ i ∈ H, u i) ((∑ i ∈ H, u i) - z)
  rw [sub_add_sub_cancel] at htri
  linarith

private theorem est_sum_of_coords (he : ∀ i, Estimate (B i))
    (e : ∀ i, B i →ₗ[ℝ] lp B 1) (heq : ∀ i x, ‖e i x‖ = ‖x‖)
    (hn : ∀ x : lp B 1, HasSum (fun i => ‖x i‖) ‖x‖)
    (hs : ∀ x : lp B 1, HasSum (fun i => e i (x i)) x) :
    Estimate (lp B 1) := by
  rintro v ⟨M, hM⟩ ε hε
  let a (n : ℕ) (i : ι) := ‖v n i‖
  let d := ε / 8
  have hd : 0 < d := by unfold d; positivity
  have hb (n) (s : Finset ι) : ∑ i ∈ s, a n i ≤ M :=
    (est_lower (hn (v n)) s (fun i => norm_nonneg _)).trans (hM n)
  obtain ⟨H, p, hp, hc⟩ := est_core a ⟨M, hb⟩ hd
  let r := ε / 2 / (H.card + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have herr : (H.card : ℝ) * r + 4 * d ≤ ε := by
    have h : ((H.card : ℝ) + 1) * r = ε / 2 := by
      unfold r
      exact mul_div_cancel₀ _ (by positivity)
    unfold d
    linarith
  have hbi (n) (i : ι) : ‖v n i‖ ≤ M := (lp.norm_apply_le_norm one_ne_zero (v n) i).trans (hM n)
  obtain ⟨L, hL, g, hg, hfreq⟩ :=
    est_head he e heq (fun n i => v n i) ⟨M, hbi⟩ p hp hr H
  let P (n : ℕ) := p n ∧ ∃ z ∈ L,
    ‖(∑ i ∈ H, e i (v n i)) - z‖ ≤ (∑ i ∈ H, g i (v n i)) + H.card * r
  have hc' (s : Finset ι) : ∀ᶠ n in atTop, P n → ∑ i ∈ s \ H, a n i ≤ d :=
    (hc s).mono fun _ h hP => h hP.1
  obtain ⟨φ, T, hφ, hP, hdis, hpw, hm⟩ :=
    est_blocks a (fun n => ‖v n‖) (fun _ _ => norm_nonneg _) (fun n => hn (v n))
      hd H P hfreq hc'
  obtain ⟨f, hf, heH, heT⟩ := est_assign (fun k i => v (φ k) i) H g hg T hdis hpw
  obtain ⟨F, hF, hsum⟩ := est_functional hn f hf
  refine ⟨L, hL, F, hF, frequently_atTop.mpr ?_⟩
  intro k
  obtain ⟨z, hz, hzn⟩ := (hP k).2
  refine ⟨φ k, hφ.id_le k, ?_⟩
  apply (Metric.infDist_le_dist_of_mem (show z ∈ (L : Set (lp B 1)) from hz)).trans
  rw [dist_eq_norm]
  refine le_trans ?_ (add_le_add_right herr _)
  apply est_combine (v (φ k)) (fun i => e i (v (φ k) i)) (hs _)
    (a (φ k)) (fun i => f i (v (φ k) i)) (F (v (φ k))) (fun i => heq i _)
    (hn _) (hsum _) (fun i => est_dual_le (hf i) _) H (T k) (hdis k) (heT k) z d
    (H.card * r) _ (hm k)
  have hsame : ∑ i ∈ H, f i (v (φ k) i) = ∑ i ∈ H, g i (v (φ k) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heH i hi]
  rw [hsame]
  exact hzn

end

private theorem est_sums (ι : Type u) (E : ι → RealBanach.{u})
    (he : ∀ i, Estimate (E i)) : Estimate (lp (fun i => (E i).carrier) 1) := by
  classical
  let B := fun i => (E i).carrier
  let e (i : ι) : B i →ₗ[ℝ] lp B 1 := {
    toFun := fun x => lp.single 1 i x
    map_add' := by intro x y; simp [lp.single_add]
    map_smul' := by intro r x; simp [lp.single_smul] }
  refine est_sum_of_coords (B := B) he e ?_ ?_ ?_
  · intro i x
    change ‖lp.single (E := B) 1 i x‖ = ‖x‖
    simp
  · intro x
    have hp : 0 < (1 : ENNReal).toReal := by simp
    simpa using lp.hasSum_norm hp x
  · intro x
    exact lp.hasSum_single (by simp) x

theorem estimate_part : EstimateRules.{u} := by
  exact ⟨est_finite, est_pull, est_sums, est_detect⟩

private theorem tree_cofinal {μ : Cardinal.{u}} (hs : Sizes μ)
    {C : Type u} (f : (Order.succ μ).ord.ToType → C) (hf : #(Set.range f) ≤ μ) :
    ∃ i, ∀ j, ∃ k, j < k ∧ f k = f i := by
  let D := Order.succ μ
  let I := D.ord.ToType
  have hi : #I = D := by simp [I]
  have seg (j : I) : #(Set.Iic j) ≤ μ := by
    have ho := Ordinal.typein_lt_type (α := D.ord.ToType) (· < ·) j
    rw [Ordinal.type_toType] at ho
    have hlt : #(Set.Iio j) < D := Cardinal.lt_ord.mp ho
    have hle : #(Set.Iio j) ≤ μ := Order.lt_succ_iff.mp hlt
    have hsub : Set.Iic j ⊆ insert j (Set.Iio j) := by
      intro k hk
      rcases lt_or_eq_of_le (show k ≤ j from hk) with hl | he
      · exact Set.mem_insert_iff.mpr (Or.inr hl)
      · exact Set.mem_insert_iff.mpr (Or.inl he)
    have h1 : (1 : Cardinal.{u}) ≤ μ := Cardinal.one_le_aleph0.trans hs.infinite
    calc
      _ ≤ #(Set.Iio j) + 1 :=
        (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_insert_le
      _ ≤ μ + μ := by gcongr
      _ = μ := Cardinal.add_eq_self hs.infinite
  by_contra h
  have bounded : ∀ c : Set.range f, ∃ j : I, ∀ k : I, f k = c.val → k ≤ j := by
    rintro ⟨_, i, rfl⟩
    by_contra! hn
    exact h ⟨i, fun j => by
      obtain ⟨k, hk, hj⟩ := hn j
      exact ⟨k, hj, hk⟩⟩
  choose b hb using bounded
  have cover : (⋃ c, Set.Iic (b c)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact Set.mem_iUnion.mpr ⟨⟨f i, i, rfl⟩, hb ⟨f i, i, rfl⟩ i rfl⟩
  have hu := union_cap (fun c => Set.Iic (b c)) hs.infinite hf (fun c => seg (b c))
  rw [cover, Cardinal.mk_univ, hi] at hu
  exact (Order.lt_succ μ).not_ge hu

private theorem tree_seq (E : Type u) [TopologicalSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    ∃ u : ℕ → E, DenseRange u := by
  exact TopologicalSpace.exists_dense_seq E

private theorem tree_colors {μ : Cardinal.{u}} (hs : Sizes μ)
    {E V I : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set V) (hc : #S ≤ μ) (f : I → E →L[ℝ] V)
    (hf : ∀ i x, f i x ∈ S) : #(Set.range f) ≤ μ := by
  have hm : ∀ g : Set.range f, ∀ x, g.val x ∈ S := by
    rintro ⟨_, i, rfl⟩ x
    exact hf i x
  obtain ⟨u, hu⟩ := tree_seq E
  let a (g : Set.range f) (n : ℕ) : S := ⟨g.val (u n), hm g _⟩
  have hinj : Function.Injective a := by
    intro g h hgh
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hsub : Set.range (u) ⊆ {z | g.val z = h.val z} := by
      rintro _ ⟨n, rfl⟩
      exact congrArg Subtype.val (congrFun hgh n)
    exact closure_minimal hsub (isClosed_eq g.val.continuous h.val.continuous)
      (hu x)
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  have hpow : #S ^ ℵ₀ ≤ μ := (Cardinal.power_le_power_right hc).trans_eq hs.fixed
  simpa [Cardinal.mk_arrow] using hpow

private theorem tree_small {μ : Cardinal.{u}} (hs : Sizes μ)
    (Z : RealBanach.{u}) [TopologicalSpace.SeparableSpace Z] : #Z.carrier ≤ μ := by
  apply hs.small
  obtain ⟨u, hu⟩ := tree_seq Z
  have hd : dens Z ≤ #(Set.range (u)) := by
    unfold dens
    exact csInf_le' ⟨Set.range (u), hu, rfl⟩
  have hc : (Set.range (u)).Countable := Set.countable_range _
  have he : #(Set.range (u)) ≤ ℵ₀ := by
    exact Cardinal.mk_le_aleph0_iff.mpr hc
  exact hd.trans (he.trans hs.infinite)

private structure TreeCopy (μ : Cardinal.{u}) (Z : RealBanach.{u})
    (E : Submodule ℝ Z) where
  W : RealBanach.{u}
  bound : #W.carrier ≤ Order.succ μ
  w : E →ₗᵢ[ℝ] W
  s : W →L[ℝ] Z
  sn : ‖s‖ ≤ 1
  sw : ∀ x, s (w x) = x.val
  U : RealBanach.{u}
  q : W →L[ℝ] U
  ball : BallQuotient q
  ker : q.ker = w.toLinearMap.range
  est : Estimate U

private def TreeLink {μ : Cardinal.{u}} {Z : RealBanach.{u}} {E F : Submodule ℝ Z}
    (a : TreeCopy μ Z E) (b : TreeCopy μ Z F) (h : E ≤ F) : Prop :=
  ∃ c : b.W →L[ℝ] a.W, ‖c‖ ≤ 1 ∧ ∀ x : E, c (b.w (Submodule.inclusion h x)) = a.w x

private theorem tree_assemble {μ : Cardinal.{u}} {Z : RealBanach.{u}}
    {E : ℕ → Submodule ℝ Z} (h : ∀ n, E n ≤ E (n+1))
    {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (make : ∀ (i : I) (n : ℕ) (b : Set.Iio i → TreeCopy μ Z (E (n+1))),
      ∃ a : TreeCopy μ Z (E n), ∀ j, TreeLink a (b j) (h n)) :
    ∃ a : ∀ n, I → TreeCopy μ Z (E n),
      ∀ n i j, j < i → TreeLink (a n i) (a (n+1) j) (h n) := by
  classical
  let step (i : I) (prev : ∀ j, j < i → ∀ n, TreeCopy μ Z (E n)) (n : ℕ) :=
    (make i n (fun j => prev j.val j.property (n+1))).choose
  let d : I → ∀ n, TreeCopy μ Z (E n) := wellFounded_lt.fix step
  refine ⟨fun n i => d i n, ?_⟩
  intro n i j hj
  have he : d i = step i (fun k _ => d k) :=
    WellFounded.fix_eq wellFounded_lt step i
  change TreeLink (d i n) (d j (n+1)) (h n)
  rw [he]
  exact (make i n (fun k => d k.val (n+1))).choose_spec ⟨j, hj⟩

private theorem tree_iso_bound {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (w : E →ₗᵢ[ℝ] V) :
    ‖w.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (w.norm_map x).le

private theorem tree_chain {μ : Cardinal.{u}} (hs : Sizes μ)
    {Z V : RealBanach.{u}} [TopologicalSpace.SeparableSpace Z]
    {E : ℕ → Submodule ℝ Z} (h : ∀ n, E n ≤ E (n+1))
    (a : ∀ n, (Order.succ μ).ord.ToType → TreeCopy μ Z (E n))
    (link : ∀ n i j, j < i → TreeLink (a n i) (a (n+1) j) (h n))
    (r : TreeCopy μ Z (E 0)) (hr : ∀ j, TreeLink r (a 1 j) (h 0))
    (B : r.W →L[ℝ] V) (hb : #(Set.range B) ≤ μ) :
    ∃ f : ∀ n, E n →L[ℝ] V, (∀ x, f 0 x = B (r.w x)) ∧
      (∀ n, ‖f n‖ ≤ ‖B‖) ∧ ∀ n x, f (n+1) (Submodule.inclusion (h n) x) = f n x := by
  classical
  let S := Set.range B
  let P (n : ℕ) (f : E n →L[ℝ] V) := ‖f‖ ≤ ‖B‖ ∧
    ∀ i, ∃ b : (a (n+1) i).W →L[ℝ] V, ‖b‖ ≤ ‖B‖ ∧
      (∀ z, b z ∈ S) ∧ ∀ x, b ((a (n+1) i).w (Submodule.inclusion (h n) x)) = f x
  have down {A D : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (b : A →L[ℝ] V) (c : D →L[ℝ] A) (h₁ : ‖b‖ ≤ ‖B‖) (h₂ : ‖c‖ ≤ 1) :
      ‖b.comp c‖ ≤ ‖B‖ :=
    (b.opNorm_comp_le c).trans ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁)
  let f₀ := B.comp r.w.toContinuousLinearMap
  have h₀ : P 0 f₀ := by
    refine ⟨down B _ le_rfl (tree_iso_bound r.w), ?_⟩
    intro i
    obtain ⟨c, hc, he⟩ := hr i
    exact ⟨B.comp c, down B c le_rfl hc, fun z => ⟨c z, rfl⟩, fun x => congrArg B (he x)⟩
  have nextMap (n : ℕ) (f : {f // P n f}) :
      ∃ g : {g // P (n+1) g}, ∀ x, g.val (Submodule.inclusion (h n) x) = f.val x := by
    choose b hb' hS he using f.property.2
    let g (i : (Order.succ μ).ord.ToType) : E (n+1) →L[ℝ] V :=
      (b i).comp (a (n+1) i).w.toContinuousLinearMap
    have hg : #(Set.range g) ≤ μ :=
      tree_colors hs S hb g (fun i x => hS i _)
    obtain ⟨i, hi⟩ := tree_cofinal hs g hg
    refine ⟨⟨g i, down (b i) _ (hb' i) (tree_iso_bound (a (n+1) i).w), ?_⟩, he i⟩
    intro j
    obtain ⟨k, hj, hk⟩ := hi j
    obtain ⟨c, hc, hkc⟩ := link (n+1) k j hj
    refine ⟨(b k).comp c, down (b k) c (hb' k) hc, fun z => hS k _, ?_⟩
    intro x
    rw [← hk]
    exact congrArg (b k) (hkc x)
  let t : ∀ n, {f // P n f} :=
    Nat.rec (motive := fun n => {f // P n f}) ⟨f₀, h₀⟩ (fun n f => (nextMap n f).choose)
  exact ⟨fun n => (t n).val, fun _ => rfl, fun n => (t n).property.1,
    fun n => (nextMap n (t n)).choose_spec⟩

private theorem tree_extend {Z V : RealBanach.{u}}
    (E : ℕ → Submodule ℝ Z) (h : ∀ n, E n ≤ E (n+1)) (hd : Dense (↑(⨆ n, E n) : Set Z))
    (f : ∀ n, E n →L[ℝ] V) (M : ℝ) (hM : 0 ≤ M) (hn : ∀ n, ‖f n‖ ≤ M)
    (hc : ∀ n x, f (n+1) (Submodule.inclusion (h n) x) = f n x) :
    ∃ H : Z →L[ℝ] V, ‖H‖ ≤ M ∧ ∀ x : E 0, H x = f 0 x := by
  have hm : Monotone E := monotone_nat_of_le_succ h
  let U := ⨆ n, E n
  have ht (i j : ℕ) (hij : i ≤ j) (x : Z) (hi : x ∈ E i) (hj : x ∈ E j) :
      f j ⟨x, hj⟩ = f i ⟨x, hi⟩ := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (hc j ⟨x, hm hij hi⟩).trans (ih _)
  have hh : ∀ x : U, ∃ n, x.val ∈ E n := fun x =>
    (Submodule.mem_iSup_of_directed E hm.directed_le).mp x.property
  choose m mem using hh
  let F (x : U) := f (m x) ⟨x.val, mem x⟩
  have he (x : U) (n : ℕ) (hx : x.val ∈ E n) : F x = f n ⟨x.val, hx⟩ := by
    rcases le_total (m x) n with h₁ | h₁
    · exact (ht _ _ h₁ _ (mem x) hx).symm
    · exact ht n (m x) h₁ x.val hx (mem x)
  let L : U →ₗ[ℝ] V :=
    { toFun := F
      map_add' := by
        intro x y
        let k := max (m x) (m y)
        have hx : x.val ∈ E k := hm (le_max_left _ _) (mem x)
        have hy : y.val ∈ E k := hm (le_max_right _ _) (mem y)
        rw [he x k hx, he y k hy, he (x+y) k ((E k).add_mem hx hy)]
        exact map_add (f k) ⟨_, hx⟩ ⟨_, hy⟩
      map_smul' := by
        intro c x
        rw [he (c • x) (m x) ((E (m x)).smul_mem c (mem x))]
        exact map_smul (f (m x)) c ⟨_, mem x⟩ }
  have hl : ∀ x, ‖L x‖ ≤ M * ‖x‖ := by
    intro x
    exact ((f (m x)).le_opNorm ⟨x.val, mem x⟩).trans
      (mul_le_mul_of_nonneg_right (hn (m x)) (norm_nonneg _))
  let l := L.mkContinuous M hl
  have hd' : DenseRange U.subtypeL := by
    intro x
    have hsub : (U : Set Z) ⊆ Set.range U.subtypeL := fun z hz => ⟨⟨z, hz⟩, rfl⟩
    exact closure_mono hsub (hd x)
  let H := l.extend U.subtypeL
  have heq : ∀ x : U, H x = l x :=
    fun x => l.extend_eq hd' isometry_subtype_coe.isUniformInducing x
  refine ⟨H, ContinuousLinearMap.opNorm_le_bound H hM ?_, ?_⟩
  · intro z
    have hsub : Set.range U.subtypeL ⊆ {t | ‖H t‖ ≤ M * ‖t‖} := by
      rintro _ ⟨x, rfl⟩
      change ‖H x‖ ≤ M * ‖x‖
      rw [heq]
      exact hl x
    exact closure_minimal hsub (isClosed_le H.continuous.norm
      (continuous_const.mul continuous_norm)) (hd' z)
  · intro x
    let y : U := ⟨x.val, le_iSup E 0 x.property⟩
    exact (heq y).trans (he y 0 x.property)

private theorem tree_mem {I : Type u} {X : I → Type u} [∀ i, NormedAddCommGroup (X i)]
    (f : ∀ i, X i) : Memℓp f 1 ↔ Summable (fun i => ‖f i‖) := by
  simpa using (memℓp_gen_iff (f := f) (p := 1) (by norm_num))

private theorem tree_summable {I : Type u} {X : I → Type u} [∀ i, NormedAddCommGroup (X i)]
    (x : lp X 1) : Summable (fun i => ‖x i‖) := (tree_mem _).mp x.property

private theorem tree_lp_card {D : Cardinal.{u}} (hd : ℵ₀ ≤ D) (hfix : D ^ ℵ₀ = D)
    {I : Type u} (hi : #I ≤ D) (X : I → RealBanach.{u}) :
    (∀ i, #(X i).carrier ≤ D) → #(lp (fun i => (X i).carrier) 1) ≤ D := by
  classical
  intro hx
  let G := Σ i, (X i).carrier
  have hg : #G ≤ D := by
    let s (i : I) : Set G := Set.range (fun x : X i => (⟨i, x⟩ : G))
    have hu : (⋃ i, s i) = Set.univ := by
      apply Set.eq_univ_of_forall
      rintro ⟨i, x⟩
      exact Set.mem_iUnion.mpr ⟨i, x, rfl⟩
    have h := union_cap s hd hi (fun i => Cardinal.mk_range_le.trans (hx i))
    rwa [hu, Cardinal.mk_univ] at h
  let A := lp (fun i => (X i).carrier) 1
  let graph (x : A) : Set G := (fun i => (⟨i, x i⟩ : G)) '' {i : I | x i ≠ 0}
  have count (x : A) : (graph x).Countable := by
    have hc : ({i : I | x i ≠ 0}).Countable := by
      apply (tree_summable x).countable_support.mono
      intro i hi
      exact norm_ne_zero_iff.mpr hi
    exact hc.image _
  let S (x : A) := insert (none : Option G) (some '' graph x)
  have enum (x : A) : ∃ a : ℕ → Option G, Set.range a = S x := by
    have hc : (S x).Countable := ((count x).image some).insert none
    have hn : (S x).Nonempty := ⟨none, Set.mem_insert _ _⟩
    obtain ⟨a, ha⟩ := hc.exists_eq_range hn
    exact ⟨a, ha.symm⟩
  choose a ha using enum
  have hi' : Function.Injective a := by
    have aux (x y : A) (he : a x = a y) (i : I) (hx : x i ≠ 0) : x i = y i := by
      have heq : S x = S y := by rw [← ha, ← ha, he]
      have hx' : some (⟨i, x i⟩ : G) ∈ S x :=
        Set.mem_insert_of_mem _ ⟨_, ⟨i, hx, rfl⟩, rfl⟩
      rw [heq] at hx'
      rcases Set.mem_insert_iff.mp hx' with hnone | hsome
      · cases hnone
      obtain ⟨_, ⟨k, _, rfl⟩, hky⟩ := hsome
      have hσ : (⟨k, y k⟩ : G) = ⟨i, x i⟩ := Option.some.inj hky
      have heki : k = i := congrArg Sigma.fst hσ
      subst k
      exact (eq_of_heq (Sigma.mk.inj hσ).2).symm
    intro x y he
    apply lp.ext
    funext i
    by_cases hx : x i = 0
    · by_cases hy : y i = 0
      · exact hx.trans hy.symm
      · exact (aux y x he.symm i hy).symm
    · exact aux x y he i hx
  have hop : #(Option G) ≤ D := by
    rw [Cardinal.mk_option]
    exact (add_le_add hg (Cardinal.one_le_aleph0.trans hd)).trans_eq
      (Cardinal.add_eq_self hd)
  have hp : #(Option G) ^ ℵ₀ ≤ D := (Cardinal.power_le_power_right hop).trans_eq hfix
  refine (Cardinal.mk_le_of_injective hi').trans ?_
  simpa [Cardinal.mk_arrow] using hp

private theorem tree_lp_norm {I : Type u} {X : I → RealBanach.{u}}
    (x : lp (fun i => (X i).carrier) 1) : ‖x‖ = ∑' i, ‖x i‖ := by
  simpa using (lp.norm_eq_tsum_rpow (p := 1) (by norm_num) x)

private theorem tree_sum {I : Type u} [DecidableEq I] (X : I → RealBanach.{u})
    (V : RealBanach.{u}) (s : ∀ i, X i →L[ℝ] V) (hs : ∀ i, ‖s i‖ ≤ 1) :
    ∃ S : lp (fun i => (X i).carrier) 1 →L[ℝ] V, ‖S‖ ≤ 1 ∧
      (∀ i (x : X i), S (lp.single 1 i x) = s i x) ∧
      ∀ x : lp (fun i => (X i).carrier) 1, HasSum (fun i => s i (x i)) (S x) := by
  let A := lp (fun i => (X i).carrier) 1
  have bd (x : A) (i : I) : ‖s i (x i)‖ ≤ ‖x i‖ :=
    ((s i).le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _) (hs i))
  have sm (x : A) : Summable (fun i => s i (x i)) :=
    .of_norm_bounded (tree_summable x) (bd x)
  let S : A →ₗ[ℝ] V :=
    { toFun := fun x => ∑' i, s i (x i)
      map_add' := by
        intro x y
        rw [← (sm x).tsum_add (sm y)]
        exact tsum_congr fun i => map_add (s i) (x i) (y i)
      map_smul' := by
        intro c x
        change (∑' i, s i ((c • x) i)) = c • (∑' i, s i (x i))
        exact (tsum_congr fun i => map_smul (s i) c (x i)).trans
          ((sm x).hasSum.const_smul c).tsum_eq }
  have hS (x : A) : ‖S x‖ ≤ 1 * ‖x‖ := by
    have h : Summable (fun i => ‖s i (x i)‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) (bd x) (tree_summable x)
    rw [one_mul, tree_lp_norm (X := X)]
    exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (bd x) (tree_summable x))
  refine ⟨S.mkContinuous 1 hS, S.mkContinuous_norm_le zero_le_one hS, ?_, fun x => (sm x).hasSum⟩
  intro i x
  change (∑' j, s j ((lp.single 1 i x : A) j)) = s i x
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]

private noncomputable abbrev treeSpace {I : Type u} (X : I → RealBanach.{u}) :
    RealBanach.{u} where
  carrier := lp (fun i => (X i).carrier) 1

private theorem tree_coordinate {I : Type u} (X U : I → RealBanach.{u})
    (q : ∀ i, X i →L[ℝ] U i) (hq : ∀ i, BallQuotient (q i)) :
    ∃ Q : treeSpace X →L[ℝ] treeSpace U, BallQuotient Q ∧ ∀ x i, Q x i = q i (x i) := by
  have aux {C : ℝ} (x : treeSpace X) (f : ∀ i, (U i).carrier)
      (h : ∀ i, ‖f i‖ ≤ C * ‖x i‖) : Memℓp f 1 :=
    (tree_mem _).mpr
      (Summable.of_nonneg_of_le (fun i => norm_nonneg _) h
        ((tree_summable x).mul_left _))
  have bd (x : treeSpace X) (i : I) : ‖q i (x i)‖ ≤ 1 * ‖x i‖ :=
    ((q i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hq i).1 (norm_nonneg _))
  let Q : treeSpace X →ₗ[ℝ] treeSpace U :=
    { toFun := fun x => ⟨fun i => q i (x i), aux x _ (bd x)⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (q i) (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (q i) c (x i)) }
  have bQ (x : treeSpace X) : ‖Q x‖ ≤ 1 * ‖x‖ := by
    rw [tree_lp_norm (X := U), tree_lp_norm (X := X), ← tsum_mul_left]
    exact (tree_summable (Q x)).tsum_le_tsum (bd x) ((tree_summable x).mul_left _)
  refine ⟨Q.mkContinuous 1 bQ, ⟨Q.mkContinuous_norm_le zero_le_one bQ, ?_⟩, fun _ _ => rfl⟩
  intro y r hr
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 1 < c ∧ c * ‖y‖ < r := by
    rcases (norm_nonneg y).eq_or_lt with hz | hp
    · exact ⟨2, by norm_num, by simpa [← hz] using hr⟩
    obtain ⟨c, hc, hc'⟩ := exists_between ((lt_div_iff₀ hp).mpr (by simpa using hr : 1 * ‖y‖ < r))
    exact ⟨c, hc, (lt_div_iff₀ hp).mp hc'⟩
  have lift (i) : ∃ x : X i, q i x = y i ∧ ‖x‖ ≤ c * ‖y i‖ := by
    by_cases hy : y i = 0
    · exact ⟨0, by simp [hy]⟩
    obtain ⟨x, hx, hb⟩ := (hq i).2 (y i) (c * ‖y i‖)
      (lt_mul_of_one_lt_left (norm_pos_iff.mpr hy) hc)
    exact ⟨x, hx, hb.le⟩
  choose a ha hb using lift
  have hm : Memℓp a 1 := (tree_mem _).mpr
    (Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb ((tree_summable y).mul_left _))
  let x : treeSpace X := ⟨a, hm⟩
  refine ⟨x, lp.ext (funext ha), lt_of_le_of_lt ?_ hc'⟩
  rw [tree_lp_norm (X := X), tree_lp_norm (X := U), ← tsum_mul_left]
  exact (tree_summable x).tsum_le_tsum hb ((tree_summable y).mul_left _)

private theorem tree_quotient {A : RealBanach.{u}} (N : Submodule ℝ A)
    (h : IsClosed (N : Set A)) :
    ∃ (W : RealBanach.{u}) (p : A →L[ℝ] W), BallQuotient p ∧ p.ker = N := by
  let _ : IsClosed (N : Set A) := h
  let _ : Fact (IsClosed (N : Set A)) := ⟨h⟩
  let W : RealBanach.{u} := { carrier := A ⧸ N }
  let p : A →L[ℝ] W := N.mkQL
  refine ⟨W, p, ⟨p.opNorm_le_bound zero_le_one ?_, ?_⟩, ?_⟩
  · intro x
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le N x
  · intro y r hy
    obtain ⟨x, hx, hb⟩ := Submodule.Quotient.norm_mk_lt (S := N) y (sub_pos.mpr hy)
    refine ⟨x, hx, ?_⟩
    change ‖x‖ < ‖y‖ + (r - ‖y‖) at hb
    rwa [add_comm, sub_add_cancel] at hb
  · exact N.ker_mkQ

private theorem tree_surj {A W : RealBanach.{u}} {p : A →L[ℝ] W}
    (hp : BallQuotient p) : Function.Surjective p := by
  intro y
  obtain ⟨x, hx, _⟩ := hp.2 y (‖y‖ + 1) (lt_add_one _)
  exact ⟨x, hx⟩

private theorem tree_factor {A W U : RealBanach.{u}} {p : A →L[ℝ] W}
    (hp : BallQuotient p) (s : A →L[ℝ] U) (hs : ‖s‖ ≤ 1) (hk : p.ker ≤ s.ker) :
    ∃ S : W →L[ℝ] U, ‖S‖ ≤ 1 ∧ ∀ x, S (p x) = s x := by
  choose g hg using tree_surj hp
  have eq (x : A) (y : W) (hy : p x = y) : s (g y) = s x := by
    have h : g y - x ∈ p.ker := by
      change p (g y - x) = 0
      rw [map_sub, hg, hy, sub_self]
    exact sub_eq_zero.mp ((map_sub s _ _).symm.trans (show s (g y - x) = 0 from hk h))
  let S : W →ₗ[ℝ] U :=
    { toFun := fun y => s (g y)
      map_add' := by
        intro x y
        exact (eq (g x + g y) (x + y) (by rw [map_add, hg, hg])).trans (map_add s _ _)
      map_smul' := by
        intro c x
        exact (eq (c • g x) (c • x) (by rw [map_smul, hg])).trans (map_smul s _ _) }
  have b (y : W) : ‖S y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul]
    by_contra! h
    obtain ⟨x, hx, hl⟩ := hp.2 y _ h
    have he : S y = s x := eq x y hx
    rw [he] at hl
    exact hl.not_ge ((s.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hs))
  exact ⟨S.mkContinuous 1 b, S.mkContinuous_norm_le zero_le_one b, fun x => eq x _ rfl⟩

private theorem tree_factor_ball {A W U : RealBanach.{u}} {p : A →L[ℝ] W}
    (hp : BallQuotient p) (q : A →L[ℝ] U) (hq : BallQuotient q) (hk : p.ker ≤ q.ker) :
    ∃ Q : W →L[ℝ] U, BallQuotient Q ∧ ∀ x, Q (p x) = q x := by
  obtain ⟨Q, hn, he⟩ := tree_factor hp q hq.1 hk
  refine ⟨Q, ⟨hn, ?_⟩, he⟩
  intro y r hy
  obtain ⟨x, hx, hl⟩ := hq.2 y r hy
  exact ⟨p x, (he x).trans hx, lt_of_le_of_lt
    ((p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.1)) hl⟩

private theorem tree_leaf {μ : Cardinal.{u}} (hs : Sizes μ) (hr : EstimateRules.{u})
    (Z : RealBanach.{u}) [TopologicalSpace.SeparableSpace Z]
    (E : Submodule ℝ Z) (hE : IsClosed (E : Set Z)) :
    Nonempty (TreeCopy μ Z E) := by
  let _ : CompleteSpace E := hE.completeSpace_coe
  let W : RealBanach.{u} := { carrier := E }
  let U : RealBanach.{u} := { carrier := (⊥ : Submodule ℝ Z) }
  have hW : #W.carrier ≤ Order.succ μ :=
    (Cardinal.mk_subtype_le _).trans ((tree_small hs Z).trans (Order.le_succ μ))
  refine ⟨⟨W, hW, { toLinearMap := LinearMap.id, norm_map' := fun _ => rfl }, E.subtypeL, ?_, fun _ => rfl, U, 0,
    ⟨by simp, ?_⟩, ?_, hr.finite U (by change FiniteDimensional ℝ (⊥ : Submodule ℝ Z); infer_instance)⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact le_rfl
  · intro y r hy
    have he : y = 0 := @Subsingleton.elim (⊥ : Submodule ℝ Z) _ y 0
    exact ⟨0, by rw [map_zero, he], by simpa [he] using hy⟩
  · apply Submodule.ext
    intro x
    exact iff_of_true (by change (0 : W →L[ℝ] U) x = 0; rfl) ⟨x, rfl⟩

private theorem tree_restrict {μ : Cardinal.{u}} (hr : EstimateRules.{u})
    {Z : RealBanach.{u}} {E F : Submodule ℝ Z} (hE : IsClosed (E : Set Z))
    (h : E ≤ F) (z : Z) (hf : F = E ⊔ Submodule.span ℝ {z}) (b : TreeCopy μ Z F) :
    ∃ a : TreeCopy μ Z E, TreeLink a b h := by
  let _ : CompleteSpace E := hE.completeSpace_coe
  let w : E →ₗᵢ[ℝ] b.W :=
    { toLinearMap := b.w.toLinearMap.comp (Submodule.inclusion h)
      norm_map' := fun x => b.w.norm_map (Submodule.inclusion h x) }
  have hw : IsClosed (w.toLinearMap.range : Set b.W) := w.isometry.isClosedEmbedding.isClosed_range
  obtain ⟨T, p, hp, hker⟩ := tree_quotient w.toLinearMap.range hw
  have hk : p.ker ≤ b.q.ker := by
    rw [hker, b.ker]
    rintro _ ⟨x, rfl⟩
    exact ⟨Submodule.inclusion h x, rfl⟩
  obtain ⟨Q, hQ, he⟩ := tree_factor_ball hp b.q b.ball hk
  have hz : z ∈ F := by
    rw [hf]
    exact (le_sup_right : Submodule.span ℝ {z} ≤ E ⊔ _) (Submodule.subset_span (by simp))
  let t : F := ⟨z, hz⟩
  have hle : Q.ker ≤ Submodule.span ℝ {p (b.w t)} := by
    intro u hu
    obtain ⟨v, rfl⟩ := tree_surj hp u
    have hv : v ∈ b.q.ker := (he v).symm.trans (show Q (p v) = 0 from hu)
    rw [b.ker] at hv
    obtain ⟨x, rfl⟩ := hv
    have hx : x.val ∈ E ⊔ Submodule.span ℝ {z} := hf.le x.property
    obtain ⟨y, hy, d, hd, hyx⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    let y' : E := ⟨y, hy⟩
    have hx' : x = Submodule.inclusion h y' + c • t := Subtype.ext hyx.symm
    have hzero : p (b.w (Submodule.inclusion h y')) = 0 := by
      change w y' ∈ p.ker
      rw [hker]
      exact ⟨y', rfl⟩
    change p (b.w x) ∈ _
    rw [hx', map_add, map_add, hzero, zero_add, map_smul, map_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hfd : FiniteDimensional ℝ Q.ker :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have ht := hr.pull T b.U Q hQ hfd b.est
  refine ⟨⟨b.W, b.bound, w, b.s, b.sn, fun x => b.sw (Submodule.inclusion h x),
    T, p, hp, hker, ht⟩, ContinuousLinearMap.id ℝ b.W, ?_, fun x => rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact le_rfl

private theorem tree_merge {μ : Cardinal.{u}} {Z : RealBanach.{u}}
    {E : Submodule ℝ Z} {I : Type u} [Nonempty I] (a : I → TreeCopy μ Z E)
    (A U : RealBanach.{u}) (bound : #A.carrier ≤ Order.succ μ) (est : Estimate U)
    (s : A →L[ℝ] Z) (sn : ‖s‖ ≤ 1) (q : A →L[ℝ] U) (ball : BallQuotient q)
    (hk : ∀ v, q v = 0 → s v ∈ E)
    (d : ∀ i, (a i).W →L[ℝ] A) (dn : ∀ i, ‖d i‖ ≤ 1)
    (ds : ∀ i x, s (d i ((a i).w x)) = x.val)
    (dq : ∀ i x, q (d i ((a i).w x)) = 0) :
    ∃ r : TreeCopy μ Z E, ∀ i, ∃ c : (a i).W →L[ℝ] r.W,
      ‖c‖ ≤ 1 ∧ ∀ x, c ((a i).w x) = r.w x := by
  have hn : IsClosed (↑(s.ker ⊓ q.ker) : Set A) := s.isClosed_ker.inter q.isClosed_ker
  obtain ⟨W, p, hp, hker⟩ := tree_quotient (s.ker ⊓ q.ker) hn
  obtain ⟨S, hS, hSp⟩ := tree_factor hp s sn (hker.le.trans inf_le_left)
  obtain ⟨Q, hQ, hQp⟩ := tree_factor_ball hp q ball (hker.le.trans inf_le_right)
  have equal (u v : A) (hs : s u = s v) (hq : q u = q v) : p u = p v := by
    rw [← sub_eq_zero, ← map_sub]
    change u - v ∈ p.ker
    rw [hker]
    exact ⟨(map_sub s _ _).trans (sub_eq_zero.mpr hs),
      (map_sub q _ _).trans (sub_eq_zero.mpr hq)⟩
  let c (i : I) := p.comp (d i)
  have cn (i) : ‖c i‖ ≤ 1 := (p.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (dn i)).trans hp.1)
  obtain ⟨j⟩ := ‹Nonempty I›
  let w : E →ₗᵢ[ℝ] W :=
    { toLinearMap := (c j).toLinearMap.comp (a j).w.toLinearMap
      norm_map' := by
        intro x
        change ‖c j ((a j).w x)‖ = ‖x‖
        apply le_antisymm
        · exact ((c j).le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (cn j)).trans_eq ((a j).w.norm_map x))
        · have he : S (c j ((a j).w x)) = x.val := (hSp _).trans (ds j x)
          exact (congrArg norm he.symm).le.trans ((S.le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hS)) }
  have hw : ∀ x, S (w x) = x.val := fun x => (hSp _).trans (ds j x)
  have ker : Q.ker = w.toLinearMap.range := by
    apply le_antisymm
    · intro u hu
      obtain ⟨v, rfl⟩ := tree_surj hp u
      have hv : q v = 0 := (hQp v).symm.trans hu
      let x : E := ⟨s v, hk v hv⟩
      exact ⟨x, equal _ _ (ds j x) ((dq j x).trans hv.symm)⟩
    · rintro _ ⟨x, rfl⟩
      exact (hQp _).trans (dq j x)
  have hW : #W.carrier ≤ Order.succ μ :=
    (Cardinal.mk_le_of_surjective (tree_surj hp)).trans bound
  refine ⟨⟨W, hW, w, S, hS, hw, U, Q, hQ, ker, est⟩, fun i => ⟨c i, cn i, ?_⟩⟩
  intro x
  exact equal _ _ ((ds i x).trans (ds j x).symm) ((dq i x).trans (dq j x).symm)

private theorem tree_glue {μ : Cardinal.{u}} (hs : Sizes μ) (hr : EstimateRules.{u})
    {Z : RealBanach.{u}} {E : Submodule ℝ Z} (hE : IsClosed (E : Set Z))
    {I : Type u} [Nonempty I] (hi : #I ≤ Order.succ μ) (a : I → TreeCopy μ Z E) :
    ∃ r : TreeCopy μ Z E, ∀ i, ∃ c : (a i).W →L[ℝ] r.W,
      ‖c‖ ≤ 1 ∧ ∀ x, c ((a i).w x) = r.w x := by
  classical
  let X := fun i => (a i).W
  let U := fun i => (a i).U
  have bound := tree_lp_card (hs.infinite.trans (Order.le_succ μ)) hs.nextFixed hi X
    (fun i => (a i).bound)
  obtain ⟨s, sn, he, ht⟩ := tree_sum X Z (fun i => (a i).s) (fun i => (a i).sn)
  obtain ⟨q, ball, hq⟩ := tree_coordinate X U (fun i => (a i).q) (fun i => (a i).ball)
  let d₀ (i) : X i →ₗᵢ[ℝ] treeSpace X :=
    { toFun := fun x => lp.single 1 i x
      map_add' := by
        intro x y
        apply lp.ext
        funext j
        change (lp.single 1 i (x+y) : (treeSpace X).carrier) j =
          (lp.single 1 i x : (treeSpace X).carrier) j + (lp.single 1 i y : (treeSpace X).carrier) j
        by_cases hj : j = i
        · subst j
          simp
        · simp [lp.single_apply, hj]
      map_smul' := by
        intro c x
        apply lp.ext
        funext j
        change (lp.single 1 i (c • x) : (treeSpace X).carrier) j =
          c • (lp.single 1 i x : (treeSpace X).carrier) j
        by_cases hj : j = i
        · subst j
          simp
        · simp [lp.single_apply, hj]
      norm_map' := by
        intro x
        change ‖(lp.single 1 i x : (treeSpace X).carrier)‖ = ‖x‖
        rw [tree_lp_norm (X := X), tsum_eq_single i]
        · simp
        · intro j hj
          simp [lp.single_apply, hj] }
  let d (i) := (d₀ i).toContinuousLinearMap
  have dn (i) : ‖d i‖ ≤ 1 := tree_iso_bound _
  refine tree_merge a (treeSpace X) (treeSpace U) bound (hr.sums I U (fun i => (a i).est))
    s sn q ball ?_ d dn (fun i x => (he i _).trans ((a i).sw x)) ?_
  · intro v hv
    have mem (i) : (a i).s (v i) ∈ E := by
      have hi' : v i ∈ (a i).q.ker := by
        change (a i).q (v i) = 0
        rw [← hq, hv]
        rfl
      rw [(a i).ker] at hi'
      obtain ⟨x, hx⟩ := hi'
      change (a i).w x = v i at hx
      rw [← hx, (a i).sw]
      exact x.property
    exact hE.mem_of_tendsto (ht v) (Eventually.of_forall fun t => E.sum_mem fun i _ => mem i)
  · intro i x
    apply lp.ext
    funext j
    rw [hq]
    change (a j).q ((lp.single 1 i ((a i).w x) : (treeSpace X).carrier) j) = 0
    by_cases hji : j = i
    · subst j
      have hx : (a i).q ((a i).w x) = 0 := by
        change (a i).w x ∈ (a i).q.ker
        rw [(a i).ker]
        exact ⟨x, rfl⟩
      simpa using hx
    · simp [lp.single_apply, hji]

private theorem tree_make {μ : Cardinal.{u}} (hs : Sizes μ) (hr : EstimateRules.{u})
    {Z : RealBanach.{u}} [TopologicalSpace.SeparableSpace Z]
    {E F : Submodule ℝ Z} (hE : IsClosed (E : Set Z)) (h : E ≤ F)
    (z : Z) (hf : F = E ⊔ Submodule.span ℝ {z})
    {I : Type u} (hi : #I ≤ Order.succ μ) (b : I → TreeCopy μ Z F) :
    ∃ a : TreeCopy μ Z E, ∀ i, TreeLink a (b i) h := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    obtain ⟨a⟩ := tree_leaf hs hr Z E hE
    exact ⟨a, fun i => isEmptyElim i⟩
  | inr hn =>
    choose d hd using fun i => tree_restrict hr hE h z hf (b i)
    obtain ⟨a, ha⟩ := tree_glue hs hr hE hi d
    refine ⟨a, ?_⟩
    intro i
    obtain ⟨c, hc, hc'⟩ := ha i
    obtain ⟨k, hk, hk'⟩ := hd i
    refine ⟨c.comp k, (c.opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hk).trans hc), ?_⟩
    intro x
    exact (congrArg c (hk' x)).trans (hc' x)

private theorem tree_root {μ : Cardinal.{u}} (hs : Sizes μ) (hr : EstimateRules.{u})
    {Z : RealBanach.{u}} [TopologicalSpace.SeparableSpace Z]
    (E : ℕ → Submodule ℝ Z) (z : ℕ → Z)
    (hf : ∀ n, E (n+1) = E n ⊔ Submodule.span ℝ {z n})
    (hE : ∀ n, IsClosed (E n : Set Z)) (hd : Dense (↑(⨆ n, E n) : Set Z)) :
    ∃ r : TreeCopy μ Z (E 0), ∀ (V : RealBanach.{u}) (B : r.W →L[ℝ] V),
      #(Set.range B) ≤ μ → ∃ H : Z →L[ℝ] V, ‖H‖ ≤ ‖B‖ ∧ ∀ x : E 0, H x = B (r.w x) := by
  let I := (Order.succ μ).ord.ToType
  have hi : #I = Order.succ μ := by simp [I]
  have h (n) : E n ≤ E (n+1) := by rw [hf]; exact le_sup_left
  have make (i : I) (n : ℕ) (b : Set.Iio i → TreeCopy μ Z (E (n+1))) :=
    tree_make hs hr (hE n) (h n) (z n) (hf n) ((Cardinal.mk_subtype_le _).trans hi.le) b
  obtain ⟨a, link⟩ := tree_assemble h make
  obtain ⟨r, hl⟩ := tree_make hs hr (hE 0) (h 0) (z 0) (hf 0) hi.le (a 1)
  refine ⟨r, ?_⟩
  intro V B hb
  obtain ⟨f, hf₀, hn, hc⟩ := tree_chain hs h a link r hl B hb
  obtain ⟨H, hH, he⟩ := tree_extend E h hd f ‖B‖ (norm_nonneg _) hn hc
  exact ⟨H, hH, fun x => (he x).trans (hf₀ x)⟩

private theorem tree_closed_step {Z : RealBanach.{u}} (E : Submodule ℝ Z)
    (hE : IsClosed (E : Set Z)) (z : Z) :
    IsClosed (↑(E ⊔ Submodule.span ℝ {z}) : Set Z) := by
  obtain ⟨T, p, _, hk⟩ := tree_quotient E hE
  let L := Submodule.span ℝ {p z}
  have he : (↑(E ⊔ Submodule.span ℝ {z}) : Set Z) = p ⁻¹' (L : Set T) := by
    ext x
    change x ∈ E ⊔ Submodule.span ℝ {z} ↔ p x ∈ L
    constructor
    · intro hx
      obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
      have hp : p y = 0 := by
        change y ∈ p.ker
        rwa [hk]
      rw [map_add, hp, zero_add, map_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · intro hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
      refine Submodule.mem_sup.mpr ⟨x - c • z, ?_, c • z,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
      rw [← hk]
      change p (x - c • z) = 0
      rw [map_sub, map_smul, hc, sub_self]
  rw [he]
  exact L.closed_of_finiteDimensional.preimage p.continuous

private theorem tree_finish {μ : Cardinal.{u}} {Y Z : RealBanach.{u}} (e : Y →ₗᵢ[ℝ] Z)
    (r : TreeCopy μ Z e.toLinearMap.range)
    (hr' : ∀ (V : RealBanach.{u}) (B : r.W →L[ℝ] V), #(Set.range B) ≤ μ →
      ∃ H : Z →L[ℝ] V, ‖H‖ ≤ ‖B‖ ∧ ∀ x : e.toLinearMap.range, H x = B (r.w x)) :
    ∃ (W : RealBanach.{u}) (w : Y →ₗᵢ[ℝ] W), dens W ≤ Order.succ μ ∧
      HasEstimateQuotient w ∧ Forces μ e w := by
  let l := e.toLinearMap.rangeRestrict
  have hl (y : Y) : ‖l y‖ = ‖y‖ := by
    change ‖e y‖ = ‖y‖
    exact e.norm_map y
  let i : Y →ₗᵢ[ℝ] ↥(e.toLinearMap.range) := ⟨l, hl⟩
  let w := r.w.comp i
  have hker : r.q.ker = w.toLinearMap.range := by
    rw [r.ker]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, he⟩ := (show x.val ∈ e.toLinearMap.range from x.property)
      exact ⟨y, congrArg r.w (show i y = x from Subtype.ext he)⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨i y, rfl⟩
  have hdW : dens r.W ≤ #r.W.carrier := by
    rw [← Cardinal.mk_univ]
    unfold dens
    apply csInf_le'
    exact ⟨Set.univ, dense_univ, rfl⟩
  refine ⟨r.W, w, hdW.trans r.bound, ⟨r.U, r.q, r.ball, hker, r.est⟩, ?_⟩
  intro V B hb
  obtain ⟨H, hH, he⟩ := hr' V B hb
  exact ⟨H, hH, fun y => he (i y)⟩

theorem tree_part (μ : Cardinal.{u}) (hs : Sizes μ) (hr : EstimateRules.{u})
    (Y Z : RealBanach.{u}) (hy : TopologicalSpace.SeparableSpace Y)
    (hz : TopologicalSpace.SeparableSpace Z) (e : Y →ₗᵢ[ℝ] Z) :
    ∃ (W : RealBanach.{u}) (w : Y →ₗᵢ[ℝ] W), dens W ≤ Order.succ μ ∧
      HasEstimateQuotient w ∧ Forces μ e w := by
  let _ : TopologicalSpace.SeparableSpace Z := hz
  obtain ⟨z, hdense⟩ := tree_seq Z
  let E : ℕ → Submodule ℝ Z :=
    Nat.rec (motive := fun _ => Submodule ℝ Z) e.toLinearMap.range (fun n F => F ⊔ Submodule.span ℝ {z n})
  have hf (n) : E (n+1) = E n ⊔ Submodule.span ℝ {z n} := rfl
  have hE (n : ℕ) : IsClosed {x : Z | x ∈ E n} := by
    induction n with
    | zero => exact e.isometry.isClosedEmbedding.isClosed_range
    | succ n ih =>
      rw [hf]
      exact tree_closed_step (E n) ih (z n)
  have hd : Dense (↑(⨆ n, E n) : Set Z) := by
    refine Dense.mono ?_ (show Dense (Set.range z) from hdense)
    rintro _ ⟨n, rfl⟩
    apply le_iSup E (n+1)
    rw [hf]
    exact (le_sup_right : Submodule.span ℝ {z n} ≤ E n ⊔ _) (Submodule.subset_span (by simp))
  obtain ⟨r, hr'⟩ := tree_root hs hr E z hf hE hd
  exact tree_finish (μ := μ) e r hr'

noncomputable section
open scoped ENNReal Classical

private theorem aDens (E : Type u) [TopologicalSpace E] : dens E ≤ #E := by
  apply csInf_le'
  exact ⟨Set.univ, dense_univ, Cardinal.mk_univ⟩

private theorem aPoints {μ : Cardinal.{u}} (hs : Sizes μ) (E : Type u) [MetricSpace E]
    (he : dens E ≤ Order.succ μ) : #E ≤ Order.succ μ :=
  (hs.points E).trans ((Cardinal.power_le_power_right he).trans_eq hs.nextFixed)

private theorem aUnion {ι A : Type u} (s : ι → Set A) {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hi : #ι ≤ c) (hs : ∀ i, #(s i) ≤ c) :
    #(⋃ i, s i) ≤ c := by
  have hsup : (⨆ i, #(s i)) ≤ c := ciSup_le' hs
  calc
    _ ≤ #ι * ⨆ i, #(s i) := Cardinal.mk_iUnion_le s
    _ ≤ c * c := by gcongr
    _ = c := Cardinal.mul_eq_self hc

private theorem aSeqCard {D : Cardinal.{u}} (h : D ^ ℵ₀ = D) {E : Type u} (he : #E ≤ D) :
    #(ℕ → E) ≤ D := by
  have h' : #E ^ ℵ₀ ≤ D := (Cardinal.power_le_power_right he).trans_eq h
  simpa [Cardinal.mk_arrow] using h'

private theorem aClosureCard {D : Cardinal.{u}} (h : D ^ ℵ₀ = D)
    {E : Type u} [MetricSpace E] (s : Set E) (he : #s ≤ D) : #(closure s) ≤ D := by
  have approx : ∀ x : closure s, ∃ a : ℕ → s, Tendsto (fun n => (a n : E)) atTop (𝓝 (x : E)) := by
    intro x
    obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp x.property
    exact ⟨fun n => ⟨a n, ha n⟩, ht⟩
  choose a ha using approx
  have hinj : Function.Injective a := by
    intro x y hxy
    have hx := ha x
    rw [hxy] at hx
    exact Subtype.ext (tendsto_nhds_unique hx (ha y))
  exact (Cardinal.mk_le_of_injective hinj).trans (aSeqCard h he)

private theorem aIndex {μ : Cardinal.{u}} (hs : Sizes μ) :
    ∃ (I : Type u) (_ord : LinearOrder I), #I = Order.succ μ ∧
      WellFounded ((· < ·) : I → I → Prop) ∧
      (∀ f : ℕ → I, ∃ i : I, ∀ n, f n < i) := by
  let D := Order.succ μ
  let J := D.ord.ToType
  have hj : #J = D := by simp [J]
  have hi := hs.infinite
  have hμ : μ < D := Order.lt_succ _
  have seg : ∀ j : J, #(Set.Iic j) ≤ μ := by
    intro j
    have ho := Ordinal.typein_lt_type (α := D.ord.ToType) (· < ·) j
    rw [Ordinal.type_toType] at ho
    have hlt : #(Set.Iio j) < D := Cardinal.lt_ord.mp ho
    have hle : #(Set.Iio j) ≤ μ := Order.lt_succ_iff.mp hlt
    have hsub : Set.Iic j ⊆ insert j (Set.Iio j) := by
      intro k hk
      rcases lt_or_eq_of_le (show k ≤ j from hk) with hl | he
      · exact Set.mem_insert_iff.mpr (Or.inr hl)
      · exact Set.mem_insert_iff.mpr (Or.inl he)
    have h1 : (1 : Cardinal.{u}) ≤ μ := Cardinal.one_le_aleph0.trans hi
    calc
      _ ≤ #(Set.Iio j) + 1 :=
        (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_insert_le
      _ ≤ μ + μ := by gcongr
      _ = μ := Cardinal.add_eq_self hi
  refine ⟨J, inferInstance, hj, IsWellFounded.wf, ?_⟩
  intro f
  by_contra! h
  have hu := aUnion (fun n : ULift.{u} ℕ => Set.Iic (f n.down)) hi (by simpa using hi)
    (fun n => seg (f n.down))
  have he : (⋃ n : ULift.{u} ℕ, Set.Iic (f n.down)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    obtain ⟨n, hnj⟩ := h j
    exact Set.mem_iUnion.mpr ⟨ULift.up n, hnj⟩
  rw [he, Cardinal.mk_univ, hj] at hu
  exact hμ.not_ge hu

private theorem aCovers {I E : Type u} [Nonempty E] (h : #E ≤ #I) :
    ∃ f : I → E, Function.Surjective f := by
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨Function.invFun g, (Function.leftInverse_invFun g.injective).surjective⟩



section
variable {T E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W U : T → RealBanach.{u}}

private def aHull (R : ∀ i, W i →L[ℝ] E) : Submodule ℝ E :=
  (Submodule.span ℝ (⋃ i, Set.range (R i))).topologicalClosure

private theorem aMem (R : ∀ i, W i →L[ℝ] E) (i : T) (b : W i) :
    R i b ∈ aHull R :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,b,rfl⟩))

private theorem aMin (R : ∀ i, W i →L[ℝ] E) (H : Submodule ℝ E)
    (hc : IsClosed (H : Set E)) (h : ∀ i b, R i b ∈ H) : aHull R ≤ H := by
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp hx
  exact h i b

private def aGood (R : ∀ i, W i →L[ℝ] E) (q : ∀ i, W i →L[ℝ] U i) : Set E :=
  {x | ∃ (s : Finset T) (b : ∀ i, W i), (∀ i ∈ s, ‖b i‖ ≤ 2 * ‖q i (b i)‖) ∧
      x = ∑ i ∈ s, R i (b i)}

-- All scalar multiples of these vectors translate S into S.
private def aStable (S : Set E) : Submodule ℝ E where
  carrier := {x | ∀ (c : ℝ) (y : E), y ∈ S → y + c • x ∈ S}
  add_mem' := by
    intro x z hx hz c y hy
    rw [smul_add, ← add_assoc]
    exact hz c _ (hx c y hy)
  zero_mem' := by
    intro c y hy
    simpa using hy
  smul_mem' := by
    intro a x hx c y hy
    rw [smul_smul]
    exact hx (c * a) y hy

private theorem aClosed (S : Set E) (hS : IsClosed S) :
    IsClosed (aStable S : Set E) := by
  apply isClosed_of_closure_subset
  intro x hx c y hy
  have h : (aStable S : Set E) ⊆ (fun z => y + c • z) ⁻¹' S :=
    fun _ hz => hz c y hy
  exact closure_minimal h (hS.preimage (by fun_prop)) hx

-- Resolve a repeated tag by relifting the total quotient coordinate once.
private theorem aFuse (R : ∀ i, W i →L[ℝ] E) (q : ∀ i, W i →L[ℝ] U i)
    (hq : ∀ i, BallQuotient (q i)) (i : T)
    (hi : ∀ a, q i a = 0 → R i a ∈ aStable (closure (aGood R q))) (b : W i) :
    R i b ∈ aStable (closure (aGood R q)) := by
  classical
  intro c y hy
  have hs : aGood R q ⊆ (fun z => z + c • R i b) ⁻¹' closure (aGood R q) := by
    rintro _ ⟨s, g, hg, rfl⟩
    let d := (if i ∈ s then g i else 0) + c • b
    have hd : (∑ j ∈ s, R j (g j)) + c • R i b =
        (∑ j ∈ s.erase i, R j (g j)) + R i d := by
      dsimp [d]
      rw [map_add, map_smul, ← add_assoc]
      by_cases h : i ∈ s
      · rw [if_pos h, Finset.sum_erase_add _ _ h]
      · rw [if_neg h, map_zero, add_zero, Finset.erase_eq_of_notMem h]
    obtain ⟨v, hv, hv'⟩ : ∃ v : W i, q i v = q i d ∧ ‖v‖ ≤ 2 * ‖q i v‖ := by
      by_cases he : q i d = 0
      · exact ⟨0, by simp [he], by simp⟩
      have hp : 0 < ‖q i d‖ := norm_pos_iff.mpr he
      obtain ⟨v,hv,hv'⟩ := (hq i).2 (q i d) (2 * ‖q i d‖) (by linarith)
      exact ⟨v,hv,by rw [hv]; exact hv'.le⟩
    have hg' : (∑ j ∈ s.erase i, R j (g j)) + R i v ∈ aGood R q := by
      refine ⟨insert i (s.erase i), Function.update g i v, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hv'
        · obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
          rw [Function.update_of_ne hne]
          exact hg j hj'
      · rw [Finset.sum_insert (Finset.notMem_erase _ _), Function.update_self, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hh := hi (d - v) (by rw [map_sub, hv, sub_self])
    have hr := hh 1 _ (subset_closure hg')
    change (∑ j ∈ s, R j (g j)) + c • R i b ∈ closure (aGood R q)
    rw [hd]
    rwa [one_smul, map_sub, add_assoc, add_sub_cancel] at hr
  exact closure_minimal hs (isClosed_closure.preimage (by fun_prop)) hy

private theorem aDense (R : ∀ i, W i →L[ℝ] E) (q : ∀ i, W i →L[ℝ] U i)
    (hq : ∀ i, BallQuotient (q i))
    {r : T → T → Prop} (wf : WellFounded r)
    (hk : ∀ i a, q i a = 0 → R i a ∈
      aHull (W := fun j : {j // r j i} => W j.val) (fun j => R j.val)) :
    (aHull R : Set E) ⊆ closure (aGood R q) := by
  have h : ∀ i b, R i b ∈ aStable (closure (aGood R q)) := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      apply aFuse R q hq i
      intro a ha
      exact aMin _ _ (aClosed _ isClosed_closure) (fun j => ih j.val j.property) (hk i a ha)
  have ht := aMin R _ (aClosed _ isClosed_closure) h
  have hz : (0 : E) ∈ aGood R q := ⟨∅, fun _ => 0, by simp, by simp⟩
  intro x hx
  simpa using (show ∀ (c : ℝ) y, y ∈ closure (aGood R q) →
    y + c • x ∈ closure (aGood R q) from ht hx) 1 0 (subset_closure hz)
end



section
variable {I T E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem aSpanCap {D : Cardinal.{u}} (hi : ℵ₀ ≤ D)
    (s : Set E) (hs : #s ≤ D) (hm : ∀ (c : ℝ) (x : E), x ∈ s → c • x ∈ s) :
    #(Submodule.span ℝ s) ≤ D := by
  let S : ℕ → Set E := Nat.rec (motive := fun _ => Set E) {0} (fun _ z => Set.range (fun p : z × s => p.1.val + p.2.val))
  have h (n : ℕ) : #(↥(S n)) ≤ D := by
    induction n with
    | zero =>
      change #({0} : Set E) ≤ D
      simpa using Cardinal.one_le_aleph0.trans hi
    | succ n ih =>
      change #(Set.range (fun p : ↥(S n) × ↥s => p.1.val + p.2.val)) ≤ D
      apply Cardinal.mk_range_le.trans
      simp only [Cardinal.mk_prod,Cardinal.lift_id]
      calc
        _ ≤ D * D := by gcongr
        _ = D := Cardinal.mul_eq_self hi
  have hadd (m n : ℕ) (x y : E) (hx : x ∈ S m) (hy : y ∈ S n) : x + y ∈ S (m+n) := by
    induction n generalizing y with
    | zero =>
      change y ∈ ({0} : Set E) at hy
      simpa only [Set.mem_singleton_iff.mp hy, add_zero] using hx
    | succ n ih =>
      change y ∈ Set.range (fun p : ↥(S n) × ↥s => p.1.val + p.2.val) at hy
      obtain ⟨⟨⟨z,hz⟩,⟨v,hv⟩⟩,rfl⟩ := hy
      exact ⟨(⟨x+z,ih z hz⟩,⟨v,hv⟩),add_assoc _ _ _⟩
  have hsm (c : ℝ) (n : ℕ) (x : E) (hx : x ∈ S n) : c • x ∈ S n := by
    induction n generalizing x with
    | zero =>
      change x ∈ ({0} : Set E) at hx
      rw [Set.mem_singleton_iff.mp hx,smul_zero]
      exact Set.mem_singleton _
    | succ n ih =>
      change x ∈ Set.range (fun p : ↥(S n) × ↥s => p.1.val + p.2.val) at hx
      obtain ⟨⟨⟨z,hz⟩,⟨v,hv⟩⟩,rfl⟩ := hx
      exact ⟨(⟨c • z,ih z hz⟩,⟨c • v,hm c v hv⟩),(smul_add c z v).symm⟩
  have hsub : (Submodule.span ℝ s : Set E) ⊆ ⋃ n : ULift.{u} ℕ, S n.down := by
    intro x hx
    have hx' : ∃ n, x ∈ S n := by
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨1,(⟨0,Set.mem_singleton _⟩,⟨x,hx⟩),zero_add x⟩
      | zero => exact ⟨0,Set.mem_singleton _⟩
      | add x y _ _ h1 h2 =>
        obtain ⟨m,h1⟩ := h1
        obtain ⟨n,h2⟩ := h2
        exact ⟨m+n,hadd m n x y h1 h2⟩
      | smul c x _ h =>
        obtain ⟨n,h⟩ := h
        exact ⟨n,hsm c n x h⟩
    obtain ⟨n, hn⟩ := hx'
    exact Set.mem_iUnion.mpr ⟨ULift.up n,hn⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (aUnion _ hi (by simpa using hi)
    (fun i => h i.down))

private theorem aHullCap {μ : Cardinal.{u}} (hs : Sizes μ)
    {W : T → RealBanach.{u}} (R : ∀ t, W t →L[ℝ] E)
    (ht : #T ≤ Order.succ μ) (hw : ∀ t, #(W t) ≤ Order.succ μ) :
    #(aHull R) ≤ Order.succ μ := by
  have hi := hs.infinite.trans (Order.le_succ μ)
  apply aClosureCard hs.nextFixed
  apply aSpanCap hi _ (aUnion _ hi ht (fun t => Cardinal.mk_range_le.trans (hw t)))
  intro c x hx
  obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,c • y,map_smul (R i) c y⟩

private theorem aTagCap {μ : Cardinal.{u}} (hs : Sizes μ) (hi : #I = Order.succ μ) :
    #(I × Option I) ≤ Order.succ μ := by
  have hd := hs.infinite.trans (Order.le_succ μ)
  simp [Cardinal.mk_prod, Cardinal.mk_option, hi, Cardinal.add_eq_left hd
    (Cardinal.one_le_aleph0.trans hd), Cardinal.mul_eq_self hd]
end



section
variable {I T : Type u}

private abbrev aSpace (Ω : Type u) := lp (fun _ : Ω => ℝ) ∞

private noncomputable def aEval {Ω : Type u} (p : Ω) : aSpace Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun v => v p
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : aSpace Ω →ₗ[ℝ] ℝ)
    1 (fun v => by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero v p)

private theorem aAssemble {Ω E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ω → E →L[ℝ] ℝ) (hf : ∀ p, ‖f p‖ ≤ 1) :
    ∃ L : E →L[ℝ] aSpace Ω, (∀ x, ‖L x‖ ≤ ‖x‖) ∧ ∀ p x, L x p = f p x := by
  have hb (x : E) (p : Ω) : ‖f p x‖ ≤ ‖x‖ :=
    ((f p).le_opNorm x).trans ((mul_le_mul_of_nonneg_right (hf p) (norm_nonneg _)).trans_eq
      (one_mul _))
  have hm (x : E) : Memℓp (fun p => f p x) ∞ := by
    rw [memℓp_infty_iff]
    exact ⟨‖x‖, by rintro _ ⟨p,rfl⟩; exact hb x p⟩
  let L : E →ₗ[ℝ] aSpace Ω :=
    { toFun := fun x => ⟨fun p => f p x, hm x⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext p
        exact map_add (f p) x y
      map_smul' := by
        intro c x
        apply lp.ext
        funext p
        exact map_smul (f p) c x }
  have hn (x : E) : ‖L x‖ ≤ ‖x‖ := by
    exact lp.norm_le_of_forall_le (norm_nonneg _) (hb x)
  exact ⟨L.mkContinuous 1 (fun x => by rw [one_mul]; exact hn x), hn, fun _ _ => rfl⟩

-- Extend the evaluation functionals independently by Hahn–Banach.
private theorem aExtend {Ω : Type u} {Y W : RealBanach.{u}}
    (w : Y →ₗᵢ[ℝ] W) (i : Y →ₗᵢ[ℝ] aSpace Ω) :
    ∃ L : W →L[ℝ] aSpace Ω, (∀ x, ‖L x‖ ≤ ‖x‖) ∧ ∀ y, L (w y) = i y := by
  let a := i.comp w.equivRange.symm.toLinearIsometry
  have he (p : Ω) : ∃ f : W →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ y, f (w y) = i y p := by
    let g := (aEval p).comp a.toContinuousLinearMap
    have h : ‖g‖ ≤ 1 := by
      apply g.opNorm_le_bound zero_le_one
      intro x
      rw [one_mul]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (a x) p).trans_eq (a.norm_map x)
    obtain ⟨f, hf, hfg⟩ := exists_extension_norm_eq w.toLinearMap.range g
    refine ⟨f, hfg.le.trans h, ?_⟩
    intro y
    change f (w.equivRange y : W) = i y p
    rw [hf (w.equivRange y)]
    change i (w.equivRange.symm (w.equivRange y)) p = i y p
    rw [LinearIsometryEquiv.symm_apply_apply]
  choose f hf hf' using he
  obtain ⟨L,hL,hL'⟩ := aAssemble f hf
  refine ⟨L,hL,fun y => ?_⟩
  apply lp.ext
  funext p
  rw [hL',hf']

private abbrev aPointsOn (T I : Type u) := T → I → ℝ

private structure aBlock (I : Type u) where
  W : RealBanach.{u}
  U : RealBanach.{u}
  q : W →L[ℝ] U
  ball : BallQuotient q
  est : Estimate U
  small : #W ≤ #I
  phi : (I → ℝ) → U →L[ℝ] ℝ
  norm : ∀ t, ‖phi t‖ ≤ 1
  onto : ∀ f : U →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∃ t, phi t = f

-- Each dual ball is parametrized by the same type, before choosing the stages.
private theorem aCode (W U : RealBanach.{u}) (q : W →L[ℝ] U)
    (h : BallQuotient q) (hc : #W ≤ #I) :
    ∃ phi : (I → ℝ) → U →L[ℝ] ℝ, (∀ t, ‖phi t‖ ≤ 1) ∧
      ∀ f : U →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∃ t, phi t = f := by
  classical
  let B := {f : U →L[ℝ] ℝ // ‖f‖ ≤ 1}
  have : Nonempty B := ⟨⟨0,by simp⟩⟩
  obtain ⟨g, hg⟩ := aCovers hc
  let e : B → I → ℝ := fun f t => f.val (q (g t))
  have hi : Function.Injective e := by
    intro f k he
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,hx,_⟩ := h.2 y _ (lt_add_one ‖y‖)
    obtain ⟨t,rfl⟩ := hg x
    rw [← hx]
    exact congrFun he t
  refine ⟨fun t => (Function.invFun e t).val, fun t => (Function.invFun e t).property, ?_⟩
  intro f hf
  refine ⟨e ⟨f,hf⟩, ?_⟩
  exact congrArg Subtype.val (Function.leftInverse_invFun hi (⟨f,hf⟩ : B))
end


section
variable {I T : Type u}
private structure aCell (I T : Type u) (t : T) extends aBlock I where
  R : W →L[ℝ] aSpace (aPointsOn T I)
  err : ∀ b (p : aPointsOn T I), |R b p - phi (p t) (q b)| ≤ ‖b‖ / 64

private def aOld (H : Submodule ℝ (aSpace (aPointsOn T I)))
    {t : T} (A : aCell I T t) : Prop :=
  ∀ b, A.q b = 0 → A.R b ∈ H

private def aTagged (P : Mark.{u}) {t : T} (A : aCell I T t)
    (x : ℕ → aSpace (aPointsOn T I)) : Prop :=
  ∃ (Y : RealBanach.{u}) (i : Y →ₗᵢ[ℝ] aSpace (aPointsOn T I))
    (w : Y →ₗᵢ[ℝ] A.W), TopologicalSpace.SeparableSpace Y ∧
    (∀ n, x n ∈ Set.range i) ∧ P Y A.W w ∧ ∀ y, A.R (w y) = (1 / 64 : ℝ) • i y

private theorem aOne {μ : Cardinal.{u}} (hs : Sizes μ) {P : Mark.{u}}
    (hp : Available μ P) (hI : #I = Order.succ μ) (t : T)
    (H : Submodule ℝ (aSpace (aPointsOn T I))) (hH : IsClosed (H : Set (aSpace (aPointsOn T I))))
    (x : ℕ → aSpace (aPointsOn T I)) (hx : ∀ n, x n ∈ H) :
    ∃ A : aCell I T t, aOld H A ∧ aTagged P A x := by
  let N := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hN : N ≤ H :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)) hH
  have hc : IsClosed (N : Set (aSpace (aPointsOn T I))) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace N := hc.completeSpace_coe
  let Y : RealBanach := {carrier := N}
  let i : Y →ₗᵢ[ℝ] aSpace (aPointsOn T I) := N.subtypeₗᵢ
  have hy : TopologicalSpace.SeparableSpace Y := by
    have hsep := ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
    exact hsep.separableSpace
  obtain ⟨W,w,hd,⟨U,q,hq,hk,hest⟩,hP⟩ := hp Y hy
  have hw : #W ≤ #I := (aPoints hs W hd).trans_eq hI.symm
  obtain ⟨phi, hn, ho⟩ := aCode W U q hq hw
  obtain ⟨L, hL, hl⟩ := aExtend w i
  obtain ⟨M, _, hm⟩ := aAssemble (fun p : aPointsOn T I => phi (p t)) (fun p => hn (p t))
  let R := M.comp q + (1 / 64 : ℝ) • L
  have he (b : W) (p : aPointsOn T I) :
      |R b p - phi (p t) (q b)| ≤ ‖b‖ / 64 := by
    change |M (q b) p + (1 / 64 : ℝ) * L b p - phi (p t) (q b)| ≤ _
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 64)]
    have hbp : |L b p| ≤ ‖b‖ := (lp.norm_apply_le_norm ENNReal.top_ne_zero (L b) p).trans (hL b)
    linarith
  have hr (y : Y) : R (w y) = (1 / 64 : ℝ) • i y := by
    have hh : w y ∈ q.ker := by rw [hk]; exact ⟨y,rfl⟩
    change q (w y) = 0 at hh
    change M (q (w y)) + (1 / 64 : ℝ) • L (w y) = _
    rw [hh,map_zero,zero_add,hl]
  refine ⟨⟨⟨W,U,q,hq,hest,hw,phi,hn,ho⟩,R,he⟩, ?_, Y, i, w, hy, ?_, hP, hr⟩
  · intro b hb
    have hh : b ∈ w.toLinearMap.range := by
      rw [← hk]
      exact hb
    obtain ⟨y,rfl⟩ := hh
    change R (w y) ∈ H
    rw [hr]
    exact H.smul_mem _ (hN (show i y ∈ N from y.property))
  · intro n
    exact ⟨⟨x n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩, rfl⟩
end



section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem aSequence (x : ℕ → E)
    (hw : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0))
    (hn : ¬ Tendsto x atTop (𝓝 0)) :
    ∃ z : ℕ → E, (∀ n, ‖z n‖ = 1) ∧
      (∀ i j, i ≠ j → 3 / 4 < ‖z i - z j‖) ∧
      ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (z n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hf⟩ := hn
  have hex (n : ℕ) (s : Finset E) :
      ∃ k : ℕ, n ≤ k ∧ ε ≤ ‖x k‖ ∧
        ∀ v ∈ s, ‖v‖ = 1 → 3 / 4 < ‖v - ‖x k‖⁻¹ • x k‖ := by
    have h : ∀ᶠ k in atTop, ∀ v ∈ s, ‖v‖ = 1 → ε ≤ ‖x k‖ →
        3 / 4 < ‖v - ‖x k‖⁻¹ • x k‖ := by
      rw [eventually_all_finset]
      intro v _
      by_cases hv : ‖v‖ = 1
      · have hv0 : ‖v‖ ≠ 0 := by rw [hv]; norm_num
        obtain ⟨f, hfr, hfv⟩ := exists_dual_vector ℝ v hv0
        change f v = ‖v‖ at hfv
        filter_upwards [(hw f).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
          with k hk _ hk'
        have hfk : f (x k) < ε / 4 := hk
        have hp : 0 < ‖x k‖ := hε.trans_le hk'
        have ht : ‖x k‖⁻¹ * f (x k) < 1/4 := by
          rw [inv_mul_lt_iff₀ hp]
          linarith
        have hb := (le_abs_self _).trans (f.le_opNorm (v - ‖x k‖⁻¹ • x k))
        rw [map_sub, map_smul, smul_eq_mul, hfv, hfr, one_mul, hv] at hb
        linarith
      · simp [hv]
    obtain ⟨k, hk, hk', hnk⟩ := (hf.and_eventually (h.and (eventually_ge_atTop n))).exists
    rw [dist_zero_right] at hk
    exact ⟨k, hnk, hk, fun v hv hv' => hk' v hv hv' hk⟩
  classical
  let u := fun k => ‖x k‖⁻¹ • x k
  choose k hk hkε hsep using hex
  let G := fun (n : ℕ) (f : ∀ i : ℕ, i < n → ℕ) =>
    k n (Finset.univ.image (fun i : Fin n => u (f i.val i.isLt)))
  let wf : WellFounded ((· < ·) : ℕ → ℕ → Prop) := IsWellFounded.wf
  let a : ℕ → ℕ := wf.fix (C := fun _ => ℕ) G
  have ha (n : ℕ) : a n = k n (Finset.univ.image (fun i : Fin n => u (a i.val))) := by
    exact WellFounded.fix_eq (C := fun _ => ℕ) wf G n
  have hb (n : ℕ) : ε ≤ ‖x (a n)‖ := by rw [ha]; apply hkε
  have hu (n : ℕ) : ‖u (a n)‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt (hε.trans_le (hb n)))]
  have hd (i j : ℕ) (hij : i < j) : 3 / 4 < ‖u (a i) - u (a j)‖ := by
    rw [ha j]
    exact hsep _ _ _ (Finset.mem_image.mpr ⟨⟨i,hij⟩, Finset.mem_univ _, rfl⟩) (hu i)
  refine ⟨fun n => u (a n), hu, ?_, ?_⟩
  · intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact hd i j h
    · rw [norm_sub_rev]; exact hd j i h
  · intro f
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hat : Tendsto a atTop atTop := tendsto_atTop_mono (f := id)
      (fun n => by change n ≤ a n; rw [ha]; apply hk) tendsto_id
    filter_upwards [Metric.tendsto_nhds.mp ((hw f).comp hat) (ε * δ) (by positivity)]
      with n hn
    change dist (f (x (a n))) 0 < ε * δ at hn
    rw [dist_zero_right] at hn
    dsimp [u]
    rw [dist_zero_right, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (hε.trans_le (hb n))]
    exact hn.trans_le (mul_le_mul_of_nonneg_right (hb n) hδ.le)
end



section
variable {I T : Type u}

private abbrev aSum (A : ∀ t : T, aCell I T t) :=
  lp (fun t => (A t).U.carrier) 1

private theorem aNormOne (A : ∀ t : T, aCell I T t) (v : aSum A)
    (s : Finset T) (hs : ∀ t ∉ s, v t = 0) : ‖v‖ = ∑ t ∈ s, ‖v t‖ := by
  have h : ‖v‖ = ∑' t, ‖v t‖ := by
    simpa using lp.norm_eq_tsum_rpow (by norm_num) v
  rw [h]
  exact tsum_eq_sum (fun i hi => by rw [hs i hi,norm_zero])

private theorem aSingleSum (A : ∀ t : T, aCell I T t) (s : Finset T)
    (b : ∀ t, (A t).U) :
    ∃ v : aSum A, v = ∑ t ∈ s, lp.single 1 t (b t) ∧
      (∀ t ∈ s, v t = b t) ∧ ∀ t ∉ s, v t = 0 := by
  classical
  let v : aSum A := ∑ t ∈ s, lp.single 1 t (b t)
  have he (t : T) : v t = ∑ i ∈ s, (lp.single 1 i (b i) : aSum A) t := by
    unfold v
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (_ + ·) ih
  refine ⟨v,rfl,?_,?_⟩
  · intro t ht
    rw [he, Finset.sum_eq_single_of_mem t ht]
    · simp
    · intro i _ hi
      simp [hi, Ne.symm hi]
  · intro t ht
    rw [he]
    apply Finset.sum_eq_zero
    intro i hi
    have h : i ≠ t := fun h => ht (h ▸ hi)
    simp [h,Ne.symm h]

private def aFits (A : ∀ t : T, aCell I T t)
    (x : aSpace (aPointsOn T I)) (v : aSum A) : Prop :=
  ‖v‖ ≤ 2 ∧ ∃ s : Finset T, (∀ i ∉ s, v i = 0) ∧
    ∀ s' : Finset T, s ⊆ s' → ∀ p : aPointsOn T I,
    |x p - ∑ i ∈ s', (A i).phi (p i) (v i)| ≤ 1 / 16

-- One p simultaneously norms the finitely many projected components.
private theorem aFit (A : ∀ t : T, aCell I T t)
    (x : aSpace (aPointsOn T I)) (hx : ‖x‖ = 1)
    (ha : x ∈ closure (aGood (W := fun t => (A t).W) (U := fun t => (A t).U)
      (fun t => (A t).R) (fun t => (A t).q))) :
    ∃ v : aSum A, aFits A x v ∧ ∀ f : aSum A →L[ℝ] ℝ, ∀ p : aPointsOn T I,
      (∀ i u, (A i).phi (p i) u = f (lp.single 1 i u)) → |x p - f v| ≤ 1 / 16 := by
  classical
  obtain ⟨z,⟨s,b,hb,rfl⟩,he⟩ := Metric.mem_closure_iff.mp ha (1/64) (by norm_num)
  rw [dist_eq_norm] at he
  let u := fun i => (A i).q (b i)
  let m := ∑ i ∈ s, ‖u i‖
  let y := ∑ i ∈ s, (A i).R (b i)
  let g := fun p : aPointsOn T I => ∑ i ∈ s, (A i).phi (p i) (u i)
  have hg (p : aPointsOn T I) : |x p - g p| ≤ 1/64 + m/32 := by
    have h1 : |x p - y p| ≤ 1 / 64 := (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) p).trans he.le
    have h2 : |y p - g p| ≤ m / 32 := by
      change |aEval p y - g p| ≤ _
      unfold y g m
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply ((A i).err (b i) p).trans
      have h : ‖b i‖ ≤ 2 * ‖u i‖ := hb i hi
      linarith
    exact (abs_sub_le _ (y p) _).trans (add_le_add h1 h2)
  have hn (i : T) : ∃ t, (A i).phi t (u i) = ‖u i‖ := by
    by_cases h : u i = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨f,hf,hf'⟩ := exists_dual_vector ℝ (u i) (norm_ne_zero_iff.mpr h)
    obtain ⟨t,ht⟩ := (A i).onto f hf.le
    exact ⟨t,by rw [ht]; exact hf'⟩
  choose p hp using hn
  have hm : m ≤ 3/2 := by
    have h1 := (abs_le.mp (hg p)).1
    have h2 : g p = m := Finset.sum_congr rfl (fun i _ => hp i)
    have h3 : |x p| ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero x p).trans hx.le
    linarith [le_abs_self (x p)]
  have hh (p : aPointsOn T I) : |x p - g p| ≤ 1/16 := (hg p).trans (by linarith)
  obtain ⟨v, hv, hv1, hv2⟩ := aSingleSum A s u
  refine ⟨v, ⟨?_,s,hv2,?_⟩, ?_⟩
  · have ht : ‖v‖ = m := by
      rw [aNormOne A v s hv2]
      exact Finset.sum_congr rfl (fun i hi => by rw [hv1 i hi])
    linarith
  · intro s' hs p
    rw [← Finset.sum_subset hs (fun i _ hi => by rw [hv2 i hi,map_zero])]
    have heq : (∑ i ∈ s, (A i).phi (p i) (v i)) = g p :=
      Finset.sum_congr rfl (fun i hi => by rw [hv1 i hi])
    rw [heq]
    exact hh p
  · intro f p hfp
    rw [hv,map_sum]
    have heq : (∑ i ∈ s, f (lp.single 1 i (u i))) = g p :=
      Finset.sum_congr rfl (fun i _ => (hfp i _).symm)
    rw [heq]
    exact hh p

private theorem aSep (A : ∀ t : T, aCell I T t)
    {x y : aSpace (aPointsOn T I)} {v w : aSum A}
    (hx : aFits A x v) (hy : aFits A y w) (h : 3 / 4 < ‖x - y‖) :
    2 / 5 < ‖v - w‖ := by
  classical
  obtain ⟨s,hs0,hs⟩ := hx.2
  obtain ⟨t,ht0,ht⟩ := hy.2
  let r := s ∪ t
  by_contra! hn
  apply h.not_ge
  suffices hpoint : ∀ p, ‖(x-y) p‖ ≤ 3/4 by
    exact lp.norm_le_of_forall_le (by norm_num) hpoint
  intro p
  have h1 := hs r Finset.subset_union_left p
  have h2 := ht r Finset.subset_union_right p
  have h3 : |(∑ i ∈ r, (A i).phi (p i) (v i)) - ∑ i ∈ r, (A i).phi (p i) (w i)| ≤ 2/5 := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (g := fun i => ‖(v-w) i‖) ?_).trans ?_
    · intro i _
      rw [← map_sub]
      apply (((A i).phi (p i)).le_opNorm _).trans
      exact (mul_le_mul_of_nonneg_right ((A i).norm (p i)) (norm_nonneg _)).trans_eq (one_mul _)
    · have h0 (i) (hi : i ∉ r) : (v - w) i = 0 := by
        change v i - w i = 0
        rw [hs0 i (fun h => hi (Finset.mem_union_left t h)),
          ht0 i (fun h => hi (Finset.mem_union_right s h)), sub_self]
      exact (aNormOne A (v - w) r h0).symm.le.trans hn
  change |x p - y p| ≤ 3/4
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end



section
variable {I T E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev aBan (H : Submodule ℝ E) (h : IsClosed (H : Set E)) : RealBanach :=
  letI : CompleteSpace H := h.completeSpace_coe
  {carrier := H}

private abbrev aTotal (A : ∀ t : T, aCell I T t) :=
  aHull (W := fun t => (A t).W) (fun t => (A t).R)

private theorem aTotalClosed (A : ∀ t : T, aCell I T t) :
    IsClosed (aTotal A : Set (aSpace (aPointsOn T I))) :=
  Submodule.isClosed_topologicalClosure _

private abbrev aFinal (A : ∀ t : T, aCell I T t) :=
  aBan (aTotal A) (aTotalClosed A)

private noncomputable def aEarlier (A : ∀ t : T, aCell I T t) (r : T → T → Prop) (i : T) :=
  aHull (W := fun t : {j // r j i} => (A t.val).W) (fun t => (A t.val).R)

private theorem aSchur (hr : EstimateRules.{u}) (A : ∀ t : T, aCell I T t)
    (r : T → T → Prop) (h : WellFounded r)
    (ho : ∀ i, aOld (aEarlier A r i) (A i)) :
    Schur (aFinal A) := by
  classical
  intro x hw
  by_contra hn
  obtain ⟨z,hz,hsep,hweak⟩ := aSequence x hw hn
  have hd := aDense (W := fun t => (A t).W) (U := fun t => (A t).U)
    (fun t => (A t).R) (fun t => (A t).q) (fun t => (A t).ball) h ho
  let y : ℕ → aSpace (aPointsOn T I) := fun n => (z n).val
  have hf (n : ℕ) := aFit A (y n) (hz n) (hd (z n).property)
  choose v hv hv' using hf
  let F : RealBanach := {carrier := aSum A}
  obtain ⟨f,hf,ht⟩ := hr.detect F v
    (hr.sums T (fun t => (A t).U) (fun t => (A t).est))
    ⟨2,fun n => (hv n).1⟩ (fun i j hij => aSep A (hv i) (hv j) (hsep i j hij))
  have hp (i : T) : ∃ t, ∀ u, (A i).phi t u = f (lp.single 1 i u) := by
    let g := f.comp (lp.singleContinuousLinearMap ℝ (fun t => (A t).U.carrier) 1 i)
    have hg : ‖g‖ ≤ 1 := by
      apply g.opNorm_le_bound zero_le_one
      intro u
      apply (f.le_opNorm (lp.single 1 i u)).trans
      rw [lp.norm_single zero_lt_one]
      exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    obtain ⟨t,hg'⟩ := (A i).onto g hg
    exact ⟨t, fun u => by rw [hg']; rfl⟩
  choose p hp using hp
  let L : aFinal A →L[ℝ] ℝ := (aEval p).comp (aTotal A).subtypeL
  obtain ⟨n,h1,h2⟩ := (ht.and_eventually
    ((hweak L).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)))).exists
  have h3 := (abs_le.mp (hv' n f p hp)).1
  change y n p < 1/16 at h2
  linarith
end



section
variable {I T : Type u}

private def aSeed {t : T} (A : aCell I T t) : Prop :=
  (∃ b, ‖A.q b‖ = 1) ∧ ∀ b p, A.R b p = A.phi (p t) (A.q b)

private theorem aInitial {μ : Cardinal.{u}} (hs : Sizes μ)
    (hr : EstimateRules.{u}) (hi : #I = Order.succ μ)
    (H : Submodule ℝ (aSpace (aPointsOn T I))) (t : T) :
    ∃ A : aCell I T t, aOld H A ∧ aSeed A := by
  classical
  let W : RealBanach := {carrier := ULift.{u} ℝ}
  have hfd : FiniteDimensional ℝ W := inferInstanceAs (FiniteDimensional ℝ (ULift.{u} ℝ))
  have hW : #W ≤ #I := by
    have ht : (2 : Cardinal.{u}) ≤ ℵ₀ := by
      rw [← one_add_one_eq_two]
      exact (add_le_add Cardinal.one_le_aleph0 Cardinal.one_le_aleph0).trans_eq
        (Cardinal.add_eq_self le_rfl)
    have h2 := ht.trans (hs.infinite.trans (Order.le_succ μ))
    rw [hi]
    have hreal : (𝔠 : Cardinal.{u}) ≤ Order.succ μ := by
      change (2 : Cardinal.{u}) ^ ℵ₀ ≤ _
      exact (Cardinal.power_le_power_right h2).trans_eq hs.nextFixed
    change #(ULift.{u} ℝ) ≤ _
    simpa [Cardinal.mk_real] using hreal
  let q : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
  have hq : BallQuotient q :=
    ⟨q.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact le_rfl),
      fun y _ hy => ⟨y,rfl,hy⟩⟩
  obtain ⟨phi, hn, ho⟩ := aCode W W q hq hW
  obtain ⟨M, _, hm⟩ := aAssemble (fun p : aPointsOn T I => phi (p t)) (fun p => hn (p t))
  have he (b : W) (p : aPointsOn T I) : |M b p - phi (p t) (q b)| ≤ ‖b‖ / 64 := by
    change |M b p - phi (p t) b| ≤ _
    rw [hm,sub_self,abs_zero]
    positivity
  refine ⟨⟨⟨W,W,q,hq,hr.finite W hfd,hW,phi,hn,ho⟩,M,he⟩,?_,?_,fun b p => hm p b⟩
  · intro b hb
    change b = 0 at hb
    change M b ∈ H
    rw [hb,map_zero]
    exact H.zero_mem
  · refine ⟨ULift.up (1 : ℝ),?_⟩
    change ‖(1:ℝ)‖ = 1
    exact norm_one

private theorem aBig {μ : Cardinal.{u}} (hs : Sizes μ)
    (hi : #I = Order.succ μ) (A : ∀ t : I × Option I, aCell I (I × Option I) t)
    (hseed : ∀ i, aSeed (A (i,none))) :
    Order.succ μ ≤ dens (aFinal A) := by
  classical
  choose b hb using fun i => (hseed i).1
  let f : I → aFinal A := fun i => ⟨(A (i,none)).R (b i),
    aMem (W := fun t => (A t).W) (fun t => (A t).R) (i,none) (b i)⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    let t := (i,(none : Option I))
    let s := (j,(none : Option I))
    have hst : s ≠ t := fun h => hij (congrArg Prod.fst h.symm)
    have hn : ‖(A t).q (b i)‖ ≠ 0 := by rw [hb]; norm_num
    obtain ⟨g,hg,hgu⟩ := exists_dual_vector ℝ ((A t).q (b i)) hn
    change g ((A t).q (b i)) = ‖(A t).q (b i)‖ at hgu
    obtain ⟨r,hr⟩ := (A t).onto g hg.le
    obtain ⟨z,hz⟩ := (A s).onto 0 (by simp)
    let p : aPointsOn (I × Option I) I := fun k => if k = t then r else z
    have h : (A (i,none)).R (b i) p = (A (j,none)).R (b j) p :=
      congrArg (fun x : aFinal A => x.val p) he
    rw [(hseed i).2,(hseed j).2] at h
    change (A t).phi (p t) ((A t).q (b i)) = (A s).phi (p s) ((A s).q (b j)) at h
    rw [show p t = r from if_pos rfl,show p s = z from if_neg hst,hr,hz,hgu] at h
    have ht : ‖(A t).q (b i)‖ = 1 := hb i
    simp [ht] at h
  by_contra! he
  have h := (Cardinal.mk_le_of_injective hf).trans
    (hs.small (aFinal A) (Order.lt_succ_iff.mp he))
  rw [hi] at h
  exact (Order.lt_succ μ).not_ge h
end



section
variable {I : Type u} [LinearOrder I]
private abbrev aTag (I : Type u) := I × Option I
private abbrev aEnv (I : Type u) := aSpace (aPointsOn (aTag I) I)
private abbrev aRow (i : I) := ∀ j : Option I, aCell I (aTag I) (i,j)

private abbrev aPrev (i : I) (F : ∀ k : I, k < i → aRow k) :=
  aHull (W := fun t : {t : aTag I // t.1 < i} => (F t.val.1 t.property t.val.2).W)
    (fun t => (F t.val.1 t.property t.val.2).R)

private def aRowOK (P : Mark.{u}) (i : I) (H : Submodule ℝ (aEnv I)) (B : aRow i) : Prop :=
  (∀ j, aOld H (B j)) ∧ aSeed (B none) ∧
  ∀ x : ℕ → aEnv I, (∀ n, x n ∈ H) → ∃ j, aTagged P (B j) x

private theorem aBuild {μ : Cardinal.{u}} (hs : Sizes μ)
    (hr : EstimateRules.{u}) {P : Mark.{u}} (hp : Available μ P)
    (hi : #I = Order.succ μ) (i : I) (F : ∀ k : I, k < i → aRow k) :
    ∃ B : aRow i, aRowOK P i (aPrev i F) B := by
  classical
  let H := aPrev i F
  have hc : IsClosed (H : Set (aEnv I)) := Submodule.isClosed_topologicalClosure _
  have hcap : #(↥H) ≤ Order.succ μ := by
    apply aHullCap hs
    · exact (Cardinal.mk_subtype_le _).trans (aTagCap hs hi)
    · exact fun t => (F t.val.1 t.property t.val.2).small.trans_eq hi
  obtain ⟨g,hg⟩ := aCovers ((aSeqCard hs.nextFixed hcap).trans_eq hi.symm)
  obtain ⟨Z,hZ,hZ'⟩ := aInitial hs hr hi H (i,(none : Option I))
  choose G hG hG' using fun j =>
    aOne hs hp hi (i,some j) H hc (fun n => (g j n).val) (fun n => (g j n).property)
  let B : aRow i := fun j => match j with
    | none => Z
    | some k => G k
  refine ⟨B,?_,hZ',?_⟩
  · intro j
    cases j with
    | none => exact hZ
    | some j => exact hG j
  · intro x hx
    obtain ⟨j,hj⟩ := hg (fun n => ⟨x n,hx n⟩)
    refine ⟨some j,?_⟩
    have hh := hG' j
    rw [hj] at hh
    exact hh

private abbrev aBefore (A : ∀ t : aTag I, aCell I (aTag I) t) (i : I) :=
  aPrev i (fun k _ j => A (k,j))

-- Recursion only on the first component of a tag.
private theorem aRows {μ : Cardinal.{u}} (hs : Sizes μ)
    (hr : EstimateRules.{u}) {P : Mark.{u}} (hp : Available μ P)
    (hi : #I = Order.succ μ) (hw : WellFounded ((· < ·) : I → I → Prop)) :
    ∃ A : ∀ t : aTag I, aCell I (aTag I) t,
      ∀ i, aRowOK P i (aBefore A i) (fun j => A (i,j)) := by
  classical
  choose G hG using aBuild hs hr hp hi
  let rows : ∀ i, aRow i := hw.fix G
  refine ⟨fun t => rows t.1 t.2, ?_⟩
  intro i
  change aRowOK P i (aPrev i (fun k _ => rows k)) (rows i)
  have he : rows i = G i (fun k _ => rows k) := WellFounded.fix_eq hw G i
  rw [he]
  exact hG _ _

-- A countable collection of rows has a strict upper bound.
private theorem aCatch (A : ∀ t : aTag I, aCell I (aTag I) t)
    (hb : ∀ f : ℕ → I, ∃ i : I, ∀ n, f n < i) (hne : Nonempty I)
    (x : ℕ → aFinal A) : ∃ i : I, ∀ n, (x n).val ∈ aBefore A i := by
  have hm (i j : I) (h : i < j) : aBefore A i ≤ aBefore A j := by
    apply aMin _ _ (Submodule.isClosed_topologicalClosure _)
    intro t b
    exact aMem (W := fun s : {k : aTag I // k.1 < j} => (A s.val).W)
      (fun s => (A s.val).R) ⟨t.val, t.property.trans h⟩ b
  let H : Submodule ℝ (aEnv I) :=
    { carrier := {y | ∃ i, y ∈ aBefore A i}
      zero_mem' := ⟨Classical.choice hne, Submodule.zero_mem _⟩
      add_mem' := by
        rintro y z ⟨i,hi⟩ ⟨j,hj⟩
        obtain ⟨k,hk⟩ := hb (fun _ => max i j)
        exact ⟨k,Submodule.add_mem _ (hm i k ((le_max_left _ _).trans_lt (hk 0)) hi)
          (hm j k ((le_max_right _ _).trans_lt (hk 0)) hj)⟩
      smul_mem' := by
        rintro c y ⟨i,hi⟩
        exact ⟨i,Submodule.smul_mem _ c hi⟩ }
  have hc : IsClosed (H : Set (aEnv I)) := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hy
    change ∀ n, ∃ i, z n ∈ aBefore A i at hz
    choose f hf using hz
    obtain ⟨i,hi⟩ := hb f
    have hcl : IsClosed (aBefore A i : Set (aEnv I)) := Submodule.isClosed_topologicalClosure _
    exact ⟨i,hcl.mem_of_tendsto ht (Eventually.of_forall fun n => hm _ i (hi n) (hf n))⟩
  have ht : aTotal A ≤ H := by
    apply aMin _ _ hc
    intro t b
    obtain ⟨i,hi⟩ := hb (fun _ => t.1)
    exact ⟨i,aMem (W := fun s : {k : aTag I // k.1 < i} => (A s.val).W)
      (fun s => (A s.val).R) ⟨t,hi 0⟩ b⟩
  have hh (n : ℕ) : ∃ i, (x n).val ∈ aBefore A i := ht (x n).property
  choose f hf using hh
  obtain ⟨i,hi⟩ := hb f
  exact ⟨i,fun n => hm _ i (hi n) (hf n)⟩
end



private theorem aAttach {I : Type u} [LinearOrder I] {P : Mark.{u}}
    (A : ∀ t : aTag I, aCell I (aTag I) t)
    (ho : ∀ i, aRowOK P i (aBefore A i) (fun j => A (i,j)))
    (hb : ∀ f : ℕ → I, ∃ i : I, ∀ n, f n < i) (hne : Nonempty I) :
    Attached P (aFinal A) := by
  intro x
  obtain ⟨i,hi⟩ := aCatch A hb hne x
  obtain ⟨j,Y,e,w,hy,hx,hP,he⟩ := (ho i).2.2 (fun n => (x n).val) hi
  let t := (i,j)
  have hR : ∀ b, (A t).R b ∈ aTotal A :=
    aMem (W := fun t => (A t).W) (fun t => (A t).R) t
  let J : (A t).W →L[ℝ] aFinal A := (A t).R.codRestrict (aTotal A) hR
  have hm (y : Y) : e y ∈ aTotal A := by
    have hh := (aTotal A).smul_mem (64:ℝ) (hR (w y))
    rw [he,smul_smul,show (64:ℝ) * (1/64) = 1 by norm_num,one_smul] at hh
    exact hh
  let E : Y →ₗᵢ[ℝ] aFinal A :=
    { toLinearMap := e.toLinearMap.codRestrict (aTotal A) hm
      norm_map' := fun y => e.norm_map y }
  refine ⟨Y,E,hy,?_,(A t).W,w,J,hP,fun y => Subtype.ext (he y)⟩
  intro n
  obtain ⟨y,h⟩ := hx n
  exact ⟨y,Subtype.ext h⟩


end

theorem attachment_part (μ : Cardinal.{u}) (hs : Sizes μ) (hr : EstimateRules.{u})
    (P : Mark.{u}) (hp : Available μ P) :
    ∃ X : RealBanach.{u}, dens X = Order.succ μ ∧ Schur X ∧ Attached P X := by
  obtain ⟨I,ord,hi,hw,hb⟩ := aIndex hs
  have hne : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by
    rw [hi]
    exact ne_of_gt ((Cardinal.aleph0_pos.trans_le hs.infinite).trans (Order.lt_succ μ)))
  obtain ⟨A,ho⟩ := aRows hs hr hp hi hw
  refine ⟨aFinal A, le_antisymm ?_ (aBig hs hi A (fun i => (ho i).2.1)), ?_,
    aAttach A ho hb hne⟩
  · exact (aDens (aFinal A)).trans
      (aHullCap hs (W := fun t => (A t).W) (fun t => (A t).R) (aTagCap hs hi)
        (fun t => (A t).small.trans_eq hi))
  · exact aSchur hr A (fun s t => s.1 < t.1) (InvImage.wf Prod.fst hw)
      (fun t => (ho t.1).1 t.2)


section Superspace

open TopologicalSpace

-- Use the product topology on the bounded real dual.

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def spBall (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) :
    Set (E → ℝ) :=
  {f | (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℝ) x, f (c • x) = c * f x) ∧
       ∀ x, |f x| ≤ M * ‖x‖}

private noncomputable def spMap {M : ℝ} (p : spBall E M) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := p.val
      map_add' := p.property.1
      map_smul' := p.property.2.1 }
    M (fun x => by
      change ‖p.val x‖ ≤ M * ‖x‖
      rw [Real.norm_eq_abs]
      exact p.property.2.2 x)

private theorem spMem {M : ℝ} (p : E →L[ℝ] ℝ)
    (h : ∀ x, |p x| ≤ M * ‖x‖) : (fun x => p x) ∈ spBall E M :=
  ⟨map_add p, fun c x => map_smul p c x, h⟩

private theorem spCompact (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) :
    IsCompact (spBall E M) := by
  have hc : IsClosed (spBall E M) := by
    unfold spBall
    simp only [Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals first | apply isClosed_eq | apply isClosed_le
    all_goals fun_prop
  have hi (x : E) : IsCompact (Set.Icc (-(M * ‖x‖)) (M * ‖x‖)) := isCompact_Icc
  apply (isCompact_pi_infinite hi).of_isClosed_subset hc
  exact fun _ hf x => abs_le.mp (hf.2.2 x)

private theorem spCount [TopologicalSpace.SeparableSpace E] (M : ℝ) :
    SecondCountableTopology (spBall E M) := by
  letI : CompactSpace (spBall E M) := isCompact_iff_compactSpace.mp (spCompact E M)
  obtain ⟨⟨s, hs, hd⟩⟩ := (inferInstance : TopologicalSpace.SeparableSpace E)
  letI : Countable s := hs.to_subtype
  have he : DenseRange (fun i : s => i.val) := by
    intro x
    exact closure_mono (show s ⊆ Set.range (fun i : s => i.val) from
      fun y hy => ⟨⟨y, hy⟩, rfl⟩) (hd x)
  let r : spBall E M → s → ℝ := fun p i => p.val i.val
  have hr : Continuous r := by
    exact continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val
  have hi : Function.Injective r := by
    intro p q hpq
    apply Subtype.ext
    exact he.equalizer (spMap p).continuous (spMap q).continuous hpq
  exact (hr.isClosedEmbedding hi).isInducing.secondCountableTopology

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]

private theorem spNormer (x : E) :
    ∃ p : E →L[ℝ] ℝ, ‖p‖ ≤ 1 ∧ p x = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx]⟩
  obtain ⟨p, hp, he⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  exact ⟨p, hp.le, by simpa using he⟩

private noncomputable def spEmbed (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompactSpace (spBall E 1)] : E →ₗᵢ[ℝ] C(spBall E 1, ℝ) where
  toFun x := ⟨fun p => p.val x, (continuous_apply x).comp continuous_subtype_val⟩
  map_add' x y := ContinuousMap.ext fun p => p.property.1 x y
  map_smul' c x := ContinuousMap.ext fun p => p.property.2.1 c x
  norm_map' x := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
      intro p
      change ‖p.val x‖ ≤ ‖x‖
      simpa only [Real.norm_eq_abs, one_mul] using p.property.2.2 x
    · obtain ⟨l, hl, he⟩ := spNormer x
      let p : spBall E 1 := ⟨l, spMem l fun y => by
        rw [← Real.norm_eq_abs]
        exact (l.le_opNorm y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg y))⟩
      have hb := ContinuousMap.norm_coe_le_norm
        (⟨fun q : spBall E 1 => q.val x, (continuous_apply x).comp continuous_subtype_val⟩ :
          C(spBall E 1, ℝ)) p
      change ‖l x‖ ≤ _ at hb
      rw [he, Real.norm_of_nonneg (norm_nonneg x)] at hb
      exact hb

-- Pointwise square sums bounded by one imply scalar square summability.
private theorem spBessel (h : ℕ → C(K, ℝ))
    (hs : ∀ N : ℕ, ∀ x : K, ∑ i ∈ Finset.range N, (h i x)^2 ≤ 1)
    (l : C(K, ℝ) →L[ℝ] ℝ) : Tendsto (fun n => l (h n)) atTop (𝓝 0) := by
  have hb (N : ℕ) : ∑ i ∈ Finset.range N, (l (h i)) ^ 2 ≤ ‖l‖ ^ 2 := by
    let a := ∑ i ∈ Finset.range N, (l (h i)) ^ 2
    have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let f := ∑ i ∈ Finset.range N, l (h i) • h i
    have hf : ‖f‖ ≤ Real.sqrt a := by
      apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
      intro x
      simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        Real.norm_eq_abs]
      rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt ha]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => l (h i)) (fun i => h i x)).trans
        (mul_le_of_le_one_right ha (hs N x))
    have he : l f = a := by simp only [f, a, map_sum, map_smul, smul_eq_mul, sq]
    have hle := (l.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg l))
    rw [he, Real.norm_of_nonneg ha] at hle
    change a ≤ _
    nlinarith [Real.sq_sqrt ha, sq_nonneg (‖l‖ - Real.sqrt a)]
  have ht : Summable (fun i => (l (h i)) ^ 2) :=
    summable_of_sum_range_le (fun i => sq_nonneg _) hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [dist_zero_right, Real.norm_eq_abs]
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rw [sq_abs]; exact hn)

variable {V : RealBanach.{u}}

-- If every f fails, iterate f ↦ f (1 - g²). The drop dominates (f g)².
private theorem spMask (R : C(K, ℝ) →L[ℝ] V) (hV : Schur V)
    (p : C(K, ℝ) →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ p 1) :
    ∃ f : C(K, ℝ), ε / 2 < p f ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ g : C(K, ℝ), ‖g‖ ≤ 1 → |p (f * (g * g))| < δ → ‖R (f * g)‖ ≤ ε / 2 := by
  by_contra! h
  let S := {f : C(K, ℝ) // (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ε / 2 < p f}
  have step (f : S) : ∃ g : C(K, ℝ), ‖g‖ ≤ 1 ∧
      |p (f.val * (g * g))| < p f.val - ε / 2 ∧ ε / 2 < ‖R (f.val * g)‖ :=
    h f.val f.property.2 _ (sub_pos.mpr f.property.2)
  choose g hg hsmall hlarge using step
  let nxt : S → S := fun f =>
    ⟨f.val - f.val * (g f * g f), by
      constructor
      · intro x
        have hx := f.property.1 x
        have hy : |g f x| ≤ 1 := (ContinuousMap.norm_coe_le_norm (g f) x).trans (hg f)
        have hsq : g f x * g f x ≤ 1 := by
          nlinarith [sq_abs (g f x), abs_nonneg (g f x)]
        simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply]
        constructor
        · exact sub_nonneg.mpr (mul_le_of_le_one_right hx.1 hsq)
        · exact (sub_le_self _ (mul_nonneg hx.1 (mul_self_nonneg _))).trans hx.2
      · rw [map_sub]
        linarith [(abs_lt.mp (hsmall f)).2]⟩
  let f : ℕ → S := Nat.rec ⟨1, fun x => by simp, by linarith⟩ (fun _ b => nxt b)
  let z (n : ℕ) := (f n).val * g (f n)
  have ha (N : ℕ) (x : K) :
      (∑ i ∈ Finset.range N, (z i x)^2) + (f N).val x ≤ 1 := by
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using ((f 0).property.1 x).2
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hle := (f N).property.1 x
      have hb : (f N).val x ^ 2 ≤ (f N).val x := by nlinarith [hle.1, hle.2]
      change (∑ i ∈ Finset.range N, (z i x)^2) + (z N x)^2 + (nxt (f N)).val x ≤ 1
      simp only [nxt, z, ContinuousMap.sub_apply, ContinuousMap.mul_apply] at ih ⊢
      nlinarith only [ih, mul_le_mul_of_nonneg_right hb (sq_nonneg (g (f N) x))]
  have hs (N : ℕ) (x : K) : (∑ i ∈ Finset.range N, (z i x)^2) ≤ 1 :=
    (le_add_of_nonneg_right ((f N).property.1 x).1).trans (ha N x)
  have ht := hV (fun n => R (z n)) fun l => spBessel z hs (l.comp R)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht _ (half_pos hε)).exists
  rw [dist_zero_right] at hn
  exact (hlarge (f n)).not_ge hn.le

private noncomputable def spTest (p : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) : C(K, ℝ) →L[ℝ] ℝ :=
  p.comp (ContinuousLinearMap.mul ℝ (C(K, ℝ)) f)

private theorem spTest_apply (p : C(K, ℝ) →L[ℝ] ℝ) (f g : C(K, ℝ)) :
    spTest p f g = p (f * g) := rfl

-- A finite subcover suffices for all unit ball tests at this accuracy.
set_option maxHeartbeats 800000 in
private theorem spControl (R : C(K, ℝ) →L[ℝ] V) (hV : Schur V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type u) (_ : Finite I) (p : I → C(K, ℝ) →L[ℝ] ℝ) (δ : I → ℝ),
      (∀ i, 0 < δ i) ∧ ∀ g : C(K, ℝ), ‖g‖ ≤ 1 →
        (∀ i, |p i (g * g)| < δ i) → ‖R g‖ < ε := by
  classical
  let A := spBall C(K, ℝ) ‖R‖ ∩ {q : C(K, ℝ) → ℝ | ε ≤ q 1}
  have ha : IsCompact A := (spCompact _ _).inter_right
    (isClosed_le continuous_const (continuous_apply (1 : C(K, ℝ))))
  let l : A → C(K, ℝ) →L[ℝ] ℝ := fun q => spMap (M := ‖R‖) ⟨q.val, q.property.1⟩
  have hmask (q : A) := spMask R hV (l q) hε q.property.2
  choose f hf δ hd h using hmask
  let U (q : A) := {r : C(K, ℝ) → ℝ | ε / 2 < r (f q)}
  have ho (q : A) : IsOpen (U q) :=
    isOpen_lt continuous_const (continuous_apply (f q))
  have hc : A ⊆ ⋃ q, U q := by
    intro r hr
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hf ⟨r, hr⟩⟩
  obtain ⟨s, hs⟩ := ha.elim_finite_subcover U ho hc
  refine ⟨↥s, inferInstance, (fun i => spTest (l i.val) (f i.val)),
    (fun i => δ i.val), fun i => hd i.val, ?_⟩
  intro g hg hsmall
  by_contra! hge
  obtain ⟨b, hb, he⟩ := spNormer (R g)
  let r := spTest (b.comp R) g
  have hb' (v : V) : |b v| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hb)
  have hr : (fun t => r t) ∈ A := by
    constructor
    · apply spMem r
      intro t
      exact (hb' (R (g * t))).trans ((R.le_opNorm (g * t)).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le g t).trans
          (mul_le_of_le_one_left (norm_nonneg t) hg)) (norm_nonneg R)))
    · change ε ≤ b (R (g * 1))
      rwa [mul_one, he]
  obtain ⟨q, hq, hlt⟩ := Set.mem_iUnion₂.mp (hs hr)
  have hm := h q g hg (hsmall ⟨q, hq⟩)
  change ε / 2 < b (R (g * f q)) at hlt
  rw [mul_comm g] at hlt
  exact hlt.not_ge ((le_abs_self _).trans ((hb' _).trans hm))

private def spDecay {I : Type u} (p : I → C(K, ℝ) →L[ℝ] ℝ)
    (z : ℕ → C(K, ℝ)) : Prop :=
  ∀ (i : I) (f : C(K, ℝ)), Tendsto (fun n => p i (f * z n)) atTop (𝓝 0)

-- Average pairs with small cross terms, keeping the scalar lower bound.
private theorem spAverage {I : Type u} [Finite I] (p : I → C(K, ℝ) →L[ℝ] ℝ)
    (δ : I → ℝ) (hd : ∀ i, 0 < δ i)
    (q : C(K, ℝ) →L[ℝ] ℝ) (a : ℝ) (z : ℕ → C(K, ℝ))
    (hz : ∀ n, ‖z n‖ ≤ 1) (hq : ∀ n, a ≤ q (z n)) (hp : spDecay p z) :
    ∃ g : C(K, ℝ), ‖g‖ ≤ 1 ∧ a ≤ q g ∧ ∀ i, |p i (g * g)| < δ i := by
  let b (j : ℕ) (i : I) := (1 / 2 : ℝ) ^ j * ‖p i‖ + δ i / 2
  have step (j : ℕ) : ∃ w : ℕ → C(K, ℝ), (∀ n, ‖w n‖ ≤ 1) ∧
      (∀ n, a ≤ q (w n)) ∧ spDecay p w ∧
      ∀ i n, |p i (w n * w n)| ≤ b j i := by
    induction j with
    | zero =>
      refine ⟨z, hz, hq, hp, fun i n => ?_⟩
      have hmul : ‖z n * z n‖ ≤ 1 := (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hz n)).trans (hz n))
      rw [← Real.norm_eq_abs]
      apply ((p i).le_opNorm _).trans
      unfold b
      rw [pow_zero, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hmul).trans
        (le_add_of_nonneg_right (half_pos (hd i)).le)
    | succ j ih =>
      obtain ⟨w, hw, hwq, hwp, hw2⟩ := ih
      have pair (n : ℕ) : ∃ k, n ≤ k ∧ ∀ i, |p i (w n * w k)| < δ i / 2 := by
        have h : ∀ᶠ k in atTop, ∀ i, |p i (w n * w k)| < δ i / 2 := by
          apply eventually_all.mpr
          intro i
          simpa only [abs_zero] using
            (hwp i (w n)).abs.eventually (gt_mem_nhds (by simpa using half_pos (hd i) :
              |(0 : ℝ)| < δ i / 2))
        exact ((eventually_ge_atTop n).and h).exists
      choose k hk hsmall using pair
      have kt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
      let v (n : ℕ) := (1 / 2 : ℝ) • (w n + w (k n))
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · intro n
        unfold v
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [norm_add_le (w n) (w (k n)), hw n, hw (k n)]
      · intro n
        simp only [v, map_smul, map_add, smul_eq_mul]
        linarith [hwq n, hwq (k n)]
      · intro i f
        have hlim := ((hwp i f).add ((hwp i f).comp kt)).const_smul (1 / 2 : ℝ)
        simpa only [v, mul_smul_comm, mul_add, map_smul, map_add, Function.comp_def,
          add_zero, smul_zero] using hlim
      · intro i n
        have he : v n * v n = (1 / 4 : ℝ) •
            (w n * w n + (w n * w (k n) + w n * w (k n)) + w (k n) * w (k n)) := by
          ext x
          simp only [v, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
            ContinuousMap.add_apply, smul_eq_mul]
          ring
        rw [he, map_smul, smul_eq_mul, map_add, map_add, map_add]
        have h1 := abs_le.mp (hw2 i n)
        have h2 := abs_le.mp (hw2 i (k n))
        have h3 := abs_lt.mp (hsmall n i)
        have hb : b (j + 1) i = b j i / 2 + δ i / 4 := by
          unfold b
          rw [pow_succ]
          ring
        rw [hb, abs_le]
        constructor <;> linarith
  have he : ∀ᶠ j in atTop, ∀ i, b j i < δ i := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun j : ℕ => b j i) atTop (𝓝 (δ i / 2)) := by
      have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const ‖p i‖).add_const (δ i / 2)
      simpa only [zero_mul, zero_add, b] using hl
    exact ht.eventually (gt_mem_nhds (half_lt_self (hd i)))
  obtain ⟨j, hj⟩ := he.exists
  obtain ⟨w, hw, hwq, _, hw2⟩ := step j
  exact ⟨w 0, hw 0, hwq 0, fun i => (hw2 i 0).trans_lt (hj i)⟩

-- Extract in a countable product of pointwise compact dual balls.
private theorem spDiagonal [TopologicalSpace.SeparableSpace C(K, ℝ)]
    {I : Type u} [Countable I] (p : I → C(K, ℝ) →L[ℝ] ℝ)
    (z : ℕ → C(K, ℝ)) (hz : ∀ n, ‖z n‖ ≤ 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i (f : C(K, ℝ)), ∃ t : ℝ,
      Tendsto (fun n => p i (f * z (s n))) atTop (𝓝 t) := by
  let B (i : I) := spBall C(K, ℝ) ‖p i‖
  letI hB (i : I) : CompactSpace (B i) :=
    isCompact_iff_compactSpace.mp (spCompact _ _)
  letI hB' (i : I) : SecondCountableTopology (B i) := spCount _
  let u : ℕ → ∀ i, B i := fun n i =>
    ⟨fun f => spTest (p i) (z n) f, spMem _ fun f => by
      rw [spTest_apply, ← Real.norm_eq_abs]
      exact ((p i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hz n))) (norm_nonneg _))⟩
  obtain ⟨y, _, s, hs, ht⟩ :=
    isCompact_univ.tendsto_subseq (x := u) (fun n => Set.mem_univ _)
  refine ⟨s, hs, fun i f => ⟨(y i).val f, ?_⟩⟩
  have hc : Continuous (fun b : ∀ i, B i => (b i).val f) :=
    (continuous_apply f).comp (continuous_subtype_val.comp (continuous_apply i))
  have he := (hc.tendsto _).comp ht
  change Tendsto (fun n => p i (z (s n) * f)) atTop (𝓝 ((y i).val f)) at he
  simpa only [mul_comm f] using he

private theorem spUpper {I : ℕ → Type u} [∀ m, Finite (I m)]
    (R : C(K, ℝ) →L[ℝ] V) (p : ∀ m, I m → C(K, ℝ) →L[ℝ] ℝ)
    (δ : ∀ m, I m → ℝ) (hd : ∀ m i, 0 < δ m i)
    (hc : ∀ m, ∀ g : C(K, ℝ), ‖g‖ ≤ 1 →
        (∀ i, |p m i (g * g)| < δ m i) → ‖R g‖ < 1 / ((m : ℝ) + 1))
    (z : ℕ → C(K, ℝ)) (hz : ∀ n, ‖z n‖ ≤ 1) (hp : ∀ m, spDecay (p m) z)
    (l : V →L[ℝ] ℝ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, l (R (z n)) < a := by
  by_contra h
  have hfr : ∀ n : ℕ, ∃ k, n ≤ k ∧ a ≤ l (R (z k)) := by simpa using h
  choose s hs hs' using hfr
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  have ht : Tendsto (fun m : ℕ => ‖l‖ * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖l‖
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  have hdec : spDecay (p m) (z ∘ s) := fun i f => (hp m i f).comp hst
  obtain ⟨g, hg, hge, hsmall⟩ := spAverage (p m) (δ m) (hd m) (l.comp R) a (z ∘ s)
    (fun n => hz (s n)) hs' hdec
  have hle : l (R g) ≤ ‖l‖ * (1 / ((m : ℝ) + 1)) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hc m g hg hsmall).le (norm_nonneg _))
  exact hm.not_ge (hge.trans hle)

-- Work in the half-unit ball so that differences have norm at most one.
set_option maxHeartbeats 800000 in
private theorem spCauchy [TopologicalSpace.SeparableSpace C(K, ℝ)]
    (R : C(K, ℝ) →L[ℝ] V) (hV : Schur V) (x : ℕ → C(K, ℝ))
    (hx : ∀ n, ‖x n‖ ≤ 1 / 2) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq (fun n => R (x (s n))) := by
  have hctl (m : ℕ) := spControl R hV (1 / ((m : ℝ) + 1)) (by positivity)
  choose I hI p δ hd hc using hctl
  letI : ∀ m, Finite (I m) := hI
  obtain ⟨s, hs, ht⟩ := spDiagonal (I := Σ m, I m) (fun i => p i.1 i.2) x
    (fun n => (hx n).trans (by norm_num))
  refine ⟨s, hs, ?_⟩
  rw [Metric.cauchySeq_iff]
  by_contra! hn
  obtain ⟨ε, hε, hsep⟩ := hn
  choose a ha b hb hab using hsep
  have ta : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have tb : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  let z (n : ℕ) := x (s (a n)) - x (s (b n))
  have hz (n : ℕ) : ‖z n‖ ≤ 1 := by
    unfold z
    exact (norm_sub_le _ _).trans
      ((add_le_add (hx _) (hx _)).trans_eq (by norm_num))
  have hp (m : ℕ) : spDecay (p m) z := by
    intro i f
    obtain ⟨t, h⟩ := ht ⟨m, i⟩ f
    simpa only [z, mul_sub, map_sub, Function.comp_def, sub_self] using
      (h.comp ta).sub (h.comp tb)
  have lim : Tendsto (fun n => R (z n)) atTop (𝓝 0) := by
    apply hV
    intro l
    apply tendsto_order.mpr
    constructor
    · intro r hr
      have hu := spUpper R p δ hd hc z hz hp (-l) (-r) (neg_pos.mpr hr)
      simpa only [ContinuousLinearMap.neg_apply, neg_lt_neg_iff] using hu
    · exact fun r hr => spUpper R p δ hd hc z hz hp l r hr
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp lim _ hε).exists
  rw [dist_zero_right] at hn
  exact hn.not_ge (by simpa only [z, map_sub, dist_eq_norm] using hab n)

private theorem spOperator [TopologicalSpace.SeparableSpace C(K, ℝ)]
    (R : C(K, ℝ) →L[ℝ] V) (hV : Schur V) : IsCompactOperator R := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap
    (by norm_num : (0 : ℝ) < 1 / 2)).mpr
  refine ⟨closure (R '' Metric.closedBall 0 (1 / 2)), ?_, subset_closure⟩
  apply isCompact_iff_isSeqCompact.mpr
  intro y hy
  have ha : ∀ n : ℕ, ∃ b : C(K, ℝ), ‖b‖ ≤ 1 / 2 ∧
      dist (y n) (R b) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hy n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨b, by simpa only [Metric.mem_closedBall, dist_zero_right] using hb, hd⟩
  choose x hx hxy using ha
  obtain ⟨s, hs, hcs⟩ := spCauchy R hV x hx
  obtain ⟨a, ht⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim : Tendsto (y ∘ s) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hε))
    have h₂ := Metric.tendsto_nhds.mp ht _ (half_pos hε)
    filter_upwards [h₁, h₂] with n hn hm
    exact (dist_triangle _ (R (x (s n))) _).trans_lt
      ((add_lt_add ((hxy (s n)).trans hn) hm).trans_eq (add_halves ε))
  exact ⟨_, isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => hy (s n)),
    s, hs, hlim⟩

end Superspace

theorem superspace_part (Y : RealBanach.{u}) (hy : TopologicalSpace.SeparableSpace Y) :
    ∃ (Z : RealBanach.{u}) (e : Y →ₗᵢ[ℝ] Z),
      TopologicalSpace.SeparableSpace Z ∧ CompactSource Z := by
  let K := spBall Y 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (spCompact Y 1)
  letI : SecondCountableTopology K := spCount 1
  let Z : RealBanach.{u} := { carrier := C(K, ℝ) }
  refine ⟨Z, spEmbed Y, inferInstanceAs (TopologicalSpace.SeparableSpace C(K, ℝ)), ?_⟩
  intro V hV R
  exact spOperator (K := K) (V := V) R hV

theorem compact_part (X : RealBanach.{u}) (T : X →L[ℝ] X)
    (h : ∀ x : ℕ → X, ∃ (Z : RealBanach.{u}) (z : ℕ → Z) (R : Z →L[ℝ] X),
      IsCompactOperator R ∧ (∀ n, ‖z n‖ = ‖x n‖) ∧
        ∀ n, R (z n) = (1 / 64 : ℝ) • T (x n)) :
    IsCompactOperator T := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨closure (T '' Metric.closedBall 0 1), ?_, subset_closure⟩
  apply isCompact_iff_isSeqCompact.mpr
  intro y hy
  have ha : ∀ n : ℕ, ∃ b : X, b ∈ Metric.closedBall 0 1 ∧
      dist (y n) (T b) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hy n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨b, hb, hd⟩
  choose x hx hxy using ha
  obtain ⟨Z, z, R, hR, hz, he⟩ := h x
  obtain ⟨K, hK, hsub⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).mp hR
  have hmem : ∀ n, R (z n) ∈ K := by
    intro n
    apply hsub
    refine ⟨z n, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, hz] using hx n
  obtain ⟨a, _, φ, hφ, ht⟩ := hK.tendsto_subseq (x := fun n => R (z n)) hmem
  have hconv : Tendsto (fun n => T (x (φ n))) atTop (𝓝 ((64 : ℝ) • a)) := by
    simpa only [Function.comp_def, he, smul_smul,
      show (64 : ℝ) * (1 / 64) = 1 by norm_num, one_smul] using ht.const_smul (64 : ℝ)
  have hlim : Tendsto (y ∘ φ) atTop (𝓝 ((64 : ℝ) • a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hε))
    have h₂ := Metric.tendsto_nhds.mp hconv _ (half_pos hε)
    filter_upwards [h₁, h₂] with n hn hm
    exact (dist_triangle _ (T (x (φ n))) _).trans_lt
      ((add_lt_add ((hxy (φ n)).trans hn) hm).trans_eq (add_halves ε))
  exact ⟨_, isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => hy (φ n)),
    φ, hφ, hlim⟩

theorem not_main : ¬ (type_of% @main.{u}) := by
  rintro ⟨κ, hκ⟩
  obtain ⟨μ, hκμ, hs⟩ := size_part κ
  have hr := estimate_part.{u}
  have hp : Available μ (FactorMark μ) := by
    intro Y hy
    obtain ⟨Z, e, hz, hZ⟩ := superspace_part Y hy
    obtain ⟨W, w, hd, hq, hf⟩ := tree_part μ hs hr Y Z hy hz e
    exact ⟨W, w, hd, hq, Z, e, hZ, hf⟩
  obtain ⟨X, hd, hX, ha⟩ := attachment_part μ hs hr (FactorMark μ) hp
  have hκX : κ ≤ dens X := by
    rw [hd]
    exact hκμ.trans (Order.le_succ μ)
  obtain ⟨T, hnc, hsmall⟩ := hκ ℝ X hκX
  have hcard : #(Set.range T) ≤ μ := by
    rw [hd, Order.lt_succ_iff] at hsmall
    exact hs.small (Set.range T) hsmall
  apply hnc
  apply compact_part X T
  intro x
  obtain ⟨Y, i, _, hx, W, w, J, hmark, hJ⟩ := ha x
  obtain ⟨Z, e, hc, hf⟩ := hmark
  have him : Set.range (T.comp J) ⊆ Set.range T := by
    rintro _ ⟨v, rfl⟩
    exact ⟨J v, rfl⟩
  obtain ⟨H, _, he⟩ := hf X (T.comp J) ((Cardinal.mk_le_mk_of_subset him).trans hcard)
  choose y hy using hx
  refine ⟨Z, fun n => e (y n), H, hc X hX H, ?_, ?_⟩
  · intro n
    rw [e.norm_map, ← hy n, i.norm_map]
  · intro n
    rw [he, ContinuousLinearMap.comp_apply, hJ, map_smul, hy]

end OMA.S_mo_294876
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294876.main) := OMA.S_mo_294876.not_main

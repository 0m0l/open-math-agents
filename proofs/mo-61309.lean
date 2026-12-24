import OMAStatements.S_mo_61309
import Mathlib

open Set Filter Topology
open scoped BigOperators

namespace Counter

abbrev P := ℝ → ℝ
abbrev E := P × (P → ℝ)

def K : Set P := {p | (∀ i, 0 ≤ p i) ∧ ∀ s : Finset ℝ, ∑ i ∈ s, p i ≤ 1}
def B : Set (P → ℝ) := univ.pi fun _ => Icc 0 1
def X : Set E := K ×ˢ B
def F (d : P → ℝ) (x : E) : Set E := {y | y ∈ X ∧ (x.2 x.1 = 0 → y.2 x.1 = 1) ∧ x.2 x.1 * y.2 x.1 / 2 ≤ y.1 (d x.1)}

lemma index_exists : ∃ d : P → ℝ, ∀ p ∈ K, p (d p) = 0 := by
  classical
  have aux (p : P) (hp : p ∈ K) : ∃ i, p i = 0 := by
    have hs : Summable p := summable_of_sum_le hp.1 hp.2
    have hc := hs.countable_support
    by_contra! h
    have hu : Function.support p = univ := Set.eq_univ_of_forall h
    exact not_countable_univ (α := ℝ) (hu ▸ hc)
  exact ⟨fun p => if hp : p ∈ K then (aux p hp).choose else 0, fun p hp => by simp [hp, (aux p hp).choose_spec]⟩

lemma compactK : IsCompact K := by
  have hclosed : IsClosed K := by
    change IsClosed ({p : P | ∀ i, 0 ≤ p i} ∩ {p : P | ∀ s : Finset ℝ, ∑ i ∈ s, p i ≤ 1})
    simp only [Set.ofPred_forall]
    apply IsClosed.inter <;> apply isClosed_iInter
    · intro i; exact isClosed_le continuous_const (continuous_apply i)
    · intro s; apply isClosed_le _ continuous_const; fun_prop
  exact (isCompact_univ_pi (fun _ : ℝ => isCompact_Icc (α := ℝ) (a := 0) (b := 1))).of_isClosed_subset hclosed (by
    intro p hp i _
    exact ⟨hp.1 i, by simpa using hp.2 {i}⟩)

lemma convexK : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · intro s
    change ∑ i ∈ s, (a * p i + b * q i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hp.2 s) ha, mul_le_mul_of_nonneg_left (hq.2 s) hb]

lemma goodX : X.Nonempty ∧ IsCompact X ∧ Convex ℝ X := by
  have hz : (0 : P) ∈ K := by simp [K]
  have hb : (0 : P → ℝ) ∈ B := fun _ _ => ⟨le_rfl,zero_le_one⟩
  exact ⟨⟨(0,0),hz,hb⟩,compactK.prod (isCompact_univ_pi (fun _ => isCompact_Icc)), convexK.prod (convex_pi (fun _ _ => convex_Icc _ _))⟩

lemma atom_exists (i : ℝ) : ∃ r ∈ K, r i = 1 := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ⟨fun j => by by_cases h : i = j <;> simp [h], ?_⟩, if_pos rfl⟩
  intro s
  simp only [Finset.sum_ite_eq]
  split <;> norm_num

lemma goodF (d : P → ℝ) (x : E) (hx : x ∈ X) : (F d x).Nonempty ∧ F d x ⊆ X ∧ IsClosed (F d x) ∧ Convex ℝ (F d x) := by
  obtain ⟨r,hr,hr1⟩ := atom_exists (d x.1)
  have hxb := hx.2 x.1 (Set.mem_univ x.1)
  refine ⟨⟨(r,fun _ => 1), ⟨hr, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, fun _ => rfl, ?_⟩,fun _ h => h.1,?_,?_⟩
  · change x.2 x.1 * 1 / 2 ≤ r (d x.1)
    rw [hr1]; linarith [hxb.2]
  · change IsClosed (X ∩ ({y : E | x.2 x.1 = 0 → y.2 x.1 = 1} ∩ {y : E | x.2 x.1 * y.2 x.1 / 2 ≤ y.1 (d x.1)}))
    refine goodX.2.1.isClosed.inter (IsClosed.inter ?_ (isClosed_le (by fun_prop) (by fun_prop)))
    by_cases he : x.2 x.1 = 0
    · simp only [he,true_implies]; exact isClosed_eq (by fun_prop) continuous_const
    · simp [he]
  · intro y hy z hz a b ha hb hab
    refine ⟨goodX.2.2 hy.1 hz.1 ha hb hab, ?_, ?_⟩
    · intro h
      change a * y.2 x.1 + b * z.2 x.1 = 1
      rw [hy.2.1 h, hz.2.1 h]; linarith
    · change x.2 x.1 * (a * y.2 x.1 + b * z.2 x.1) / 2 ≤ a * y.1 (d x.1) + b * z.1 (d x.1)
      nlinarith [mul_le_mul_of_nonneg_left hy.2.2 ha, mul_le_mul_of_nonneg_left hz.2.2 hb]

lemma tighten (d : P → ℝ) {x y : E} (hx : x ∈ X) (hy : y ∈ F d x) {U : Set E} (hu : IsOpen U) (hyu : y ∈ U) : ∃ q ∈ K, (q,y.2) ∈ U ∧ x.2 x.1 * y.2 x.1 / 2 < q (d x.1) := by
  obtain ⟨r,hr,hr1⟩ := atom_exists (d x.1)
  let g : ℝ → P := fun t => (1-t) • y.1 + t • r
  have hg : Continuous (fun t => (g t, y.2)) := by dsimp [g]; fun_prop
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (hu.preimage hg) 0 (by simpa [g] using hyu)
  let t := min (e/2) (1/2 : ℝ)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htb : t ∈ Metric.ball 0 e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨g t, convexK hy.1.1 hr (by linarith) ht.le (by ring), hball htb, ?_⟩
  change _ < (1-t) * y.1 (d x.1) + t * r (d x.1)
  rw [hr1]
  have hb : x.2 x.1 * y.2 x.1 ≤ 1 := by
    simpa using mul_le_mul (hx.2 x.1 trivial).2 (hy.1.2 x.1 trivial).2 (hy.1.2 x.1 trivial).1 zero_le_one
  nlinarith [mul_le_mul_of_nonneg_left hy.2.2 (sub_nonneg.mpr ht'.le), mul_le_mul_of_nonneg_left hb ht.le]

lemma hit (d : P → ℝ) (U : Set E) (hu : IsOpen U) : ∃ V : Set E, IsOpen V ∧ {x ∈ X | (F d x ∩ U).Nonempty} = V ∩ X := by
  classical
  refine ⟨interior {x | (F d x ∩ U).Nonempty}, isOpen_interior, ?_⟩
  ext x
  constructor
  · rintro ⟨hx,y,hy,hyu⟩
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, hx⟩
    obtain ⟨q,hq,hqu,hs⟩ := tighten d hx hy hu hyu
    obtain ⟨s,u,hsu,hsub⟩ := isOpen_pi_iff.mp (hu.preimage (continuous_const.prodMk continuous_id : Continuous (fun b : P → ℝ => (q,b)))) y.2 hqu
    have h1 : ∀ᶠ w : E in 𝓝 x, w.1 ∉ s.erase x.1 := ((s.erase x.1).finite_toSet.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds (by simp)
    have h2 : ∀ᶠ w : E in 𝓝 x, w.2 x.1 * y.2 x.1 / 2 < q (d x.1) :=
      (isOpen_lt (f := fun w : E => w.2 x.1 * y.2 x.1 / 2) (by fun_prop) continuous_const).mem_nhds hs
    have h3 : ∀ᶠ w : E in 𝓝 x, w.2 x.1 = 0 → y.2 x.1 = 1 := by
      by_cases hh : y.2 x.1 = 1
      · exact Eventually.of_forall (fun _ _ => hh)
      · have hn : x.2 x.1 ≠ 0 := fun he => hh (hy.2.1 he)
        have hn' : ∀ᶠ w : E in 𝓝 x, w.2 x.1 ≠ 0 := (isOpen_ne_fun (f := fun w : E => w.2 x.1) (by fun_prop) continuous_const).mem_nhds hn
        filter_upwards [hn'] with w hw using fun h => (hw h).elim
    filter_upwards [h1,h2,h3] with w h1 h2 h3
    by_cases he : w.1 = x.1
    · refine ⟨(q,y.2), ⟨⟨hq,hy.1.2⟩, ?_, ?_⟩, hqu⟩
      · simpa only [he] using h3
      · simpa only [he] using h2.le
    · have hn : w.1 ∉ s := fun hm => h1 (Finset.mem_erase.mpr ⟨he,hm⟩)
      let v : ℝ := if w.2 w.1 = 0 then 1 else 0
      let b : P → ℝ := Function.update y.2 w.1 v
      have hb1 : b w.1 = v := Function.update_self ..
      have hb2 (j : P) (hj : j ≠ w.1) : b j = y.2 j := Function.update_of_ne hj ..
      have hb : b ∈ B := by
        intro j _
        by_cases hj : j = w.1
        · rw [hj,hb1]; dsimp [v]; split <;> norm_num
        · rw [hb2 _ hj]; exact hy.1.2 _ trivial
      refine ⟨(q,b), ⟨⟨hq,hb⟩, ?_, ?_⟩, hsub ?_⟩
      · intro hz
        change b w.1 = 1
        simp [hb1,v,hz]
      · change w.2 w.1 * b w.1 / 2 ≤ q (d w.1)
        by_cases hz : w.2 w.1 = 0 <;> simpa [hb1,v,hz] using hq.1 (d w.1)
      · intro j hj
        rw [hb2 j (fun h => hn (h ▸ hj))]
        exact (hsu j hj).2
  · rintro ⟨hi,hx⟩
    have hs : interior {w : E | (F d w ∩ U).Nonempty} ⊆ {w | (F d w ∩ U).Nonempty} := interior_subset
    exact ⟨hx,hs hi⟩

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61309.main) := by
  intro h
  obtain ⟨d,hd⟩ := index_exists
  obtain ⟨hn,hk,hc⟩ := goodX
  obtain ⟨x,hx,hf⟩ := h E X (F d) hn hk hc (goodF d) (hit d)
  obtain ⟨_,hzero,hle⟩ := hf
  rw [hd _ hx.1] at hle
  have he : x.2 x.1 = 0 := by nlinarith [sq_nonneg (x.2 x.1)]
  linarith [hzero he]

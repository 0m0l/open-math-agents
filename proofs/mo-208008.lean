import OMAStatements.S_mo_208008
import Mathlib

open Metric Set Filter
open scoped Topology
open OMA.S_mo_208008

namespace OMA.Mo208008

theorem planeDimension : Module.finrank ℝ Plane = 2 :=
  finrank_euclideanSpace_fin

theorem circleConnected (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (sphere c r) := by
  apply isConnected_sphere _ c hr
  rw [← Module.finrank_eq_rank, planeDimension]
  norm_num

theorem interFinite {a b : Plane} (hab : a ≠ b) (r s : ℝ) :
    (sphere a r ∩ sphere b s).Finite := by
  classical
  let C := sphere a r ∩ sphere b s
  change C.Finite
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    by_cases hxy : ∃ y ∈ C, x ≠ y
    · obtain ⟨y, hy, hne⟩ := hxy
      refine ((finite_singleton y).insert x).subset ?_
      intro z hz
      change z = x ∨ z ∈ ({y} : Set Plane)
      simpa only [mem_singleton_iff] using
        EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two planeDimension hab hne
          hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
    · refine (finite_singleton x).subset ?_
      intro z hz
      by_contra h
      exact hxy ⟨z, hz, fun e => h (mem_singleton_iff.mpr e.symm)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]
    exact finite_empty

theorem circleInfinite (c : Plane) {r : ℝ} (hr : 0 < r) :
    (sphere c r).Infinite := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Plane))).mpr hr.le
  have hn : ‖x‖ = r := by simpa [mem_sphere, dist_zero_right] using hx
  have hx0 : x ≠ 0 := by
    intro h
    exact hr.ne (by simpa [h] using hn)
  refine (circleConnected c hr.le).isPreconnected.infinite_of_nontrivial ?_
  refine ⟨c + x, ?_, c - x, ?_, ?_⟩
  · simpa [mem_sphere, dist_eq_norm] using hn
  · have h : c - x - c = -x := by abel
    simpa [mem_sphere, dist_eq_norm, h] using hn
  · intro he
    have ht : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      calc
        x + x = (c + x) - (c - x) := by abel
        _ = 0 := sub_eq_zero.mpr he
    exact hx0 ((smul_eq_zero.mp ht).resolve_left (by norm_num))

theorem genericParent (S : Finset Plane) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ sphere (0 : Plane) (2 * r), c ∉ S ∧
      ∀ y ∈ sphere c r, ∀ p ∈ S, ∀ q ∈ S, dist p y = r → dist q y = r → p = q := by
  classical
  let B : Set Plane := ⋃ p ∈ (S : Set Plane), ⋃ q ∈ (S.erase p : Set Plane),
    sphere p r ∩ sphere q r
  have hB : B.Finite := by
    apply S.finite_toSet.biUnion
    intro p _
    apply (S.erase p).finite_toSet.biUnion
    intro q hq
    exact interFinite (Finset.mem_erase.mp hq).1.symm r r
  let D : Set Plane := ⋃ y ∈ B \ {0}, sphere (0 : Plane) (2 * r) ∩ sphere y r
  have hD : D.Finite := by
    apply (hB.sdiff (t := ({0} : Set Plane))).biUnion
    intro y hy
    exact interFinite (fun h : (0 : Plane) = y => hy.2 (mem_singleton_iff.mpr h.symm)) (2 * r) r
  obtain ⟨c, hc, hcD⟩ :=
    (circleInfinite 0 (show 0 < 2 * r by positivity)).exists_notMem_finite (hD.union S.finite_toSet)
  refine ⟨c, hc, fun h => hcD (Or.inr h), ?_⟩
  intro y hy p hp q hq hpy hqy
  by_contra hpq
  have hyB : y ∈ B := by
    simp only [B, mem_iUnion, Finset.mem_coe, Finset.mem_erase, mem_inter_iff, mem_sphere]
    exact ⟨p, hp, q, ⟨fun h => hpq h.symm, hq⟩, (dist_comm y p).trans hpy, (dist_comm y q).trans hqy⟩
  have hy0 : y ≠ 0 := by
    intro hy0
    have h : dist c 0 = r := by simpa [hy0, dist_comm] using hy
    have hc' : dist c 0 = 2 * r := hc
    linarith
  apply hcD
  left
  simp only [D, mem_iUnion, Set.mem_sdiff, mem_inter_iff]
  exact ⟨y, ⟨hyB, hy0⟩, hc, (dist_comm c y).trans hy⟩

theorem tangentOfNorm (c u : Plane) {r : ℝ} (hu : ‖u‖ = r) :
    IsTangentPair c r (c + u) (c - u) := by
  have hp : dist (c + u) c = r := by simpa [dist_eq_norm] using hu
  have hm : dist (c - u) c = r := by
    have h : c - u - c = -u := by abel
    simpa [dist_eq_norm, h] using hu
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply mem_closedBall.mpr
    have ht := dist_triangle x (c + u) c
    rw [hp] at ht
    linarith [mem_closedBall.mp hx]
  · intro x hx
    apply mem_closedBall.mpr
    have ht := dist_triangle x (c - u) c
    rw [hm] at ht
    linarith [mem_closedBall.mp hx]
  · have h : (c + u) - (c - u) = (2 : ℝ) • u := by rw [two_smul]; abel
    rw [dist_eq_norm, h, norm_smul, hu]
    norm_num

theorem someIncludeSomeExclude (c p : Plane) {r : ℝ} (hr : 0 < r) (hpc : p ≠ c)
    (hp : dist p c ≤ 2 * r) :
    (∃ x ∈ sphere c r, dist p x ≤ r) ∧ (∃ x ∈ sphere c r, r < dist p x) := by
  let d := ‖p - c‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpc)
  have hdup : d ≤ 2 * r := by simpa [d, dist_eq_norm] using hp
  let t := r / d
  have ht : 0 < t := div_pos hr hd
  have htd : t * d = r := div_mul_cancel₀ r hd.ne'
  let u := t • (p - c)
  have hu : ‖u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, htd]
  have hn : dist (c + u) c = r := by simpa [dist_eq_norm] using hu
  have hn' : dist (c - u) c = r := by
    have h : c - u - c = -u := by abel
    simpa [dist_eq_norm, h] using hu
  refine ⟨⟨c + u, hn, ?_⟩, ⟨c - u, hn', ?_⟩⟩
  · have h : p - (c + u) = (1 - t) • (p - c) := by
      rw [sub_smul, one_smul]
      dsimp only [u]
      abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs]
    change |1 - t| * d ≤ r
    rw [← abs_of_nonneg hd.le, ← abs_mul, sub_mul, one_mul, htd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h : p - (c - u) = (1 + t) • (p - c) := by
      rw [add_smul, one_smul]
      dsimp only [u]
      abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), add_mul,
      one_mul, htd]
    linarith

theorem successorCount (S : Finset Plane) (p y z : Plane) (r : ℝ)
    (hp : p ∈ S) (hy : dist p y ≤ r) (hz : r < dist p z)
    (hOthers : ∀ q ∈ S.erase p, dist q y ≤ r ↔ dist q z ≤ r) :
    countInDisk S y r = countInDisk S z r + 1 := by
  classical
  let A := S.filter (fun q => q ∈ closedBall y r)
  let B := S.filter (fun q => q ∈ closedBall z r)
  have hpB : p ∉ B := fun h => hz.not_ge (mem_closedBall.mp (Finset.mem_filter.mp h).2)
  have heq : A = insert p B := by
    ext q
    simp only [A, B, Finset.mem_filter, Finset.mem_insert, mem_closedBall]
    by_cases h : q = p
    · subst q
      simp [hp, hy]
    · constructor
      · intro ⟨hq, hd⟩
        exact Or.inr ⟨hq, (hOthers q (Finset.mem_erase.mpr ⟨h, hq⟩)).1 hd⟩
      · rintro (he | ⟨hq, hd⟩)
        · exact (h he).elim
        · exact ⟨hq, (hOthers q (Finset.mem_erase.mpr ⟨h, hq⟩)).2 hd⟩
  change A.card = B.card + 1
  rw [heq, Finset.card_insert_of_notMem hpB]

theorem membershipClopen (S : Finset Plane) (c p : Plane) (r : ℝ) (hp : p ∈ S)
    (hUnique : ∀ y ∈ sphere c r, ∀ p ∈ S, ∀ q ∈ S,
      dist p y = r → dist q y = r → p = q)
    (hEven : ∀ y ∈ sphere c r, Even (countInDisk S y r)) :
    IsClopen {y : sphere c r | dist p (y : Plane) ≤ r} := by
  classical
  have hcont (q : Plane) : Continuous (fun y : sphere c r => dist q (y : Plane)) :=
    continuous_const.dist continuous_subtype_val
  refine ⟨isClosed_le (hcont p) continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
  intro y hy
  change dist p (y : Plane) ≤ r at hy
  rcases hy.lt_or_eq with hplt | hpeq
  · filter_upwards [(hcont p).continuousAt.eventually_lt continuousAt_const hplt] with z hz
    exact hz.le
  · have hnear : ∀ᶠ z : sphere c r in 𝓝 y,
        ∀ q ∈ S.erase p, dist q (y : Plane) ≤ r ↔ dist q (z : Plane) ≤ r := by
      apply (Filter.eventually_all_finset (S.erase p)).mpr
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
      have he : dist q (y : Plane) ≠ r :=
        fun he => hne (hUnique y y.property p hp q hqS hpeq he).symm
      rcases he.lt_or_gt with hlt | hgt
      · filter_upwards [(hcont q).continuousAt.eventually_lt continuousAt_const hlt] with z hz
        exact iff_of_true hlt.le hz.le
      · filter_upwards [continuousAt_const.eventually_lt (hcont q).continuousAt hgt] with z hz
        exact iff_of_false hgt.not_ge hz.not_ge
    filter_upwards [hnear] with z hz
    by_contra! hpz
    have h := successorCount S p y z r hp hy hpz hz
    have hY := hEven y y.property
    have hZ := hEven z z.property
    rw [Nat.even_iff] at hY hZ
    omega

end OMA.Mo208008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208008.main) := by
  classical
  intro h
  obtain ⟨n, k, hn, S, _, _, hS⟩ := h
  let r := (n : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr hn
  obtain ⟨c, hc, hcS, hUnique⟩ := OMA.Mo208008.genericParent S hr
  have hcNorm : ‖c‖ = 2 * r := by simpa [mem_sphere, dist_zero_right] using hc
  have hcPair : IsTangentPair 0 (2 * r) c (-c) := by
    simpa using OMA.Mo208008.tangentOfNorm (0 : Plane) c hcNorm
  obtain ⟨hOdd, _, hEven, _⟩ := hS c (-c) hcPair
  have hAllEven (y : Plane) (hy : y ∈ sphere c r) : Even (countInDisk S y r) := by
    have hnorm : ‖y - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
    have hpair := OMA.Mo208008.tangentOfNorm c (y - c) hnorm
    have hcy : c + (y - c) = y := by abel
    rw [hcy] at hpair
    exact (hEven _ _ hpair).1
  let T := S.filter (fun p => p ∈ closedBall c (2 * r))
  have hT : Odd T.card := hOdd
  have hpos : 0 < T.card := by
    obtain ⟨m, hm⟩ := hT
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hp
  have hne : p ≠ c := fun h => hcS (h ▸ hpS)
  have : PreconnectedSpace (sphere c r) :=
    isPreconnected_iff_preconnectedSpace.mp (OMA.Mo208008.circleConnected c hr.le).isPreconnected
  have hcl := OMA.Mo208008.membershipClopen S c p r hpS hUnique hAllEven
  obtain ⟨⟨y, hy, hyp⟩, ⟨z, hz, hzp⟩⟩ :=
    OMA.Mo208008.someIncludeSomeExclude c p hr hne (mem_closedBall.mp hpc)
  have hUniv := hcl.eq_univ ⟨⟨y, hy⟩, hyp⟩
  have hzIn : (⟨z, hz⟩ : sphere c r) ∈ {y : sphere c r | dist p (y : Plane) ≤ r} := by
    rw [hUniv]
    exact Set.mem_univ _
  exact hzp.not_ge hzIn

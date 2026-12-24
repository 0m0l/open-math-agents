import OMAReductions.R_oeis_a139004_R1
import Mathlib

/-!
# Limiting phases of factorials and integer square roots

This proof builds on the phase observation of board note 2469902.
It derives nonempty finite derivatives using the doubling map.
It also obtains two sequences with a common center and a prescribed
geometric separation at every accumulation point.

The analysis and the finite derivative argument were developed jointly
by the two Codex collaborators, with an independent review by Antigravity.
-/

namespace Knuth
open Filter Topology Set
abbrev T := AddCircle (1 : ℝ)
def Per (p : T) : Prop := ∃ k : ℕ, 0 < k ∧ (2^k : ℕ) • p = p
def orbit (p : T) : Set T := Set.range fun k : ℕ => (2^k : ℕ) • p
def Omega (p : T) : Set T := ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
def W (B : Set T) := {t : T | ∃ u : T, ∀ n : ℕ, t + (2^n : ℕ) • u ∈ B}
def Center (K : Set T) (t : T) : Prop :=
  t ∈ K ∧ ∃ (a : ℝ) (x y : ℕ → T), 1/4 ≤ a ∧ a ≤ 1/2 ∧
    ∀ h : ℕ, x h ∈ K ∧ y h ∈ K ∧ 2 • x (h+1) = x h + t ∧
      2 • y (h+1) = y h + t ∧ y h - x h = ((a / (2:ℝ)^h : ℝ) : T)
def centers (K : Set T) := {t | Center K t}
def der {X : Type*} [TopologicalSpace X] (K : Set X) := {t | AccPt t (Filter.principal K)}
def hyp (K : Set T) : Prop :=
  ∀ t : ℝ, (t : T) ∈ K → (∀ z ∈ Omega (((2:ℝ)^t : ℝ) : T), (t : T) + z ∈ K) ∧
    ((∃ k : ℕ, (2^k : ℕ) • (((2:ℝ)^t : ℝ) : T) = 0) → (t : T) ∈ der K)

private theorem avoidZero96 {f : ℕ → T} (hf : Tendsto f atTop (𝓝 0))
    (hne : ∀ i, f i ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ i in atTop, m • f i ≠ 0 := by
  let S : Set T := (fun k : ℕ => (((k : ℝ) / m * 1 : ℝ) : T)) '' Iio m
  have hc : IsClosed (S \ {0}) :=
    ((finite_Iio m).image _ |>.sdiff (t := {0})).isClosed
  have h0 : (0 : T) ∈ (S \ {0})ᶜ := by simp
  filter_upwards [hf (hc.isOpen_compl.mem_nhds h0)] with i hi h
  obtain ⟨k, hk, h'⟩ := (AddCircle.nsmul_eq_zero_iff hm).mp h
  exact hi ⟨⟨k, hk, h'⟩, hne i⟩

private theorem toSeq96 {x : T} {A : Set T} (hx : x ∈ der A) :
    ∃ f : ℕ → T, (∀ i, f i ≠ x ∧ f i ∈ A) ∧ Tendsto f atTop (𝓝 x) := by
  have h : x ∈ closure {z | z ≠ x ∧ z ∈ A} :=
    mem_closure_iff_frequently.mpr (accPt_iff_frequently.mp hx)
  exact mem_closure_iff_seq_limit.mp h

private theorem iso96 {x : T} {A : Set T} (hx : x ∉ der A)
    {f : ℕ → T} (hf : Tendsto f atTop (𝓝 x)) (h : ∀ i, f i ∈ A) :
    ∀ᶠ i in atTop, f i = x := by
  have hn : ¬∃ᶠ z in 𝓝 x, z ≠ x ∧ z ∈ A := mt accPt_iff_frequently.mpr hx
  filter_upwards [hf.eventually (not_frequently.mp hn)] with i hi
  exact Classical.byContradiction fun he => hi ⟨he,h i⟩

theorem closedW {B : Set T} (hB : IsClosed B) : IsClosed (W B) := by
  let S := ⋂ n : ℕ, {p : T × T | p.1 + (2^n : ℕ) • p.2 ∈ B}
  have hs : IsClosed S :=
    isClosed_iInter fun n => hB.preimage (continuous_fst.add (continuous_snd.nsmul _))
  have he : W B = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(x,u), mem_iInter.mpr hu, rfl⟩
    · rintro ⟨⟨t,u⟩,h,rfl⟩
      exact ⟨u, mem_iInter.mp h⟩
  rw [he]
  exact (hs.isCompact.image continuous_fst).isClosed

theorem derW {B : Set T} : der (W B) ⊆ W (der B) := by
  intro t ht
  obtain ⟨v,hv,htv⟩ := toSeq96 ht
  choose p hp using fun i => (show ∃ u : T, ∀ n : ℕ, v i + (2^n : ℕ) • u ∈ B from (hv i).2)
  obtain ⟨u,φ,hφ,hpφ⟩ := CompactSpace.tendsto_subseq p
  have htφ := htv.comp hφ.tendsto_atTop
  have fixed (n : ℕ) (h : t + (2^n : ℕ) • u ∉ der B) :
      ∀ᶠ i in atTop, v (φ i) - t = (2^n : ℕ) • (u - p (φ i)) := by
    filter_upwards [iso96 h (htφ.add (hpφ.nsmul (2^n : ℕ))) (fun i => hp (φ i) n)] with i hi
    simp only [Function.comp_apply] at hi
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (hi.trans (add_comm _ _))
  by_cases hx : ∀ n : ℕ, t + (2^n : ℕ) • u ∈ der B
  · exact ⟨u,hx⟩
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  refine ⟨(2^(j+1) : ℕ) • u, fun n => ?_⟩
  rw [← mul_smul, ← pow_add]
  by_contra he
  have hl : (2^j : ℕ) < 2^(n+(j+1)) := pow_lt_pow_right₀ (by decide) (by omega)
  have ht0 : Tendsto (fun i => v (φ i) - t) atTop (𝓝 0) := by
    simpa using htφ.sub (tendsto_const_nhds (x := t))
  obtain ⟨i,hi,h1,h2⟩ := ((avoidZero96 ht0
    (fun i => sub_ne_zero.mpr (hv (φ i)).1) (Nat.sub_pos_of_lt hl)).and
    ((fixed j hj).and (fixed _ he))).exists
  apply hi
  rw [sub_nsmul _ hl.le, ← sub_eq_add_neg, h1, smul_comm (2^(n+(j+1)) : ℕ) (2^j : ℕ)]
  rw [← h2, ← h1, sub_self]

private theorem exactNorm96 (z : T) (n : ℕ) (h : (n : ℝ) * ‖z‖ ≤ 1/2) :
    ‖n • z‖ = (n : ℝ) * ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let y := x - (round x : ℝ)
  have he : (↑y : T) = ↑x := by
    have hi : (↑(↑(round x) : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
    rw [show y = x - (round x : ℝ) from rfl, AddCircle.coe_sub, hi, sub_zero]
  have hy : ‖(↑x : T)‖ = |y| := by simp [AddCircle.norm_eq, y]
  change ‖n • (↑x : T)‖ = (n : ℝ) * ‖(↑x : T)‖
  change (n : ℝ) * ‖(↑x : T)‖ ≤ 1 / 2 at h
  rw [hy] at h
  rw [hy, ← he, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h1 : |(n : ℝ) * y| = n * |y| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  rw [← h1]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa only [abs_one,h1] using h)

private theorem distZoom96 {x y : T} {r : ℝ} (hd : x ≠ y)
    (hs : dist x y ≤ r) (hr : r ≤ 1/2) :
    ∃ n : ℕ, r/2 ≤ dist ((2^n : ℕ) • x) ((2^n : ℕ) • y) ∧
        dist ((2^n : ℕ) • x) ((2^n : ℕ) • y) ≤ r := by
  have hp := dist_pos.mpr hd
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hp).mpr hs) (by norm_num : (1:ℝ) < 2)
  have h1 := (le_div_iff₀ hp).mp hl
  have h2 := (div_lt_iff₀ hp).mp hu
  rw [pow_succ] at h2
  rw [dist_eq_norm] at h1 h2
  refine ⟨n,?_⟩
  rw [dist_eq_norm, ← smul_sub, exactNorm96 _ _ (by push_cast; exact h1.trans hr)]
  push_cast
  exact ⟨by linarith,h1⟩

private theorem lateOmega96 {p x : T} {f : ℕ → ℕ} (hf : ∀ i, i ≤ f i)
    (hx : Tendsto (fun i => (2^f i : ℕ) • p) atTop (𝓝 x)) : x ∈ Omega p := by
  refine mem_iInter.mpr fun n => isClosed_closure.mem_of_tendsto hx ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  exact subset_closure ⟨f i, hi.trans (hf i), rfl⟩

private theorem omegaPair96 {p : T}
    (hinj : Function.Injective fun i : ℕ => (2^i : ℕ) • p)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ x ∈ Omega p, ∃ y ∈ Omega p, r/2 ≤ dist x y ∧ dist x y ≤ r := by
  obtain ⟨w,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => (2^i : ℕ) • p)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (r/2) (by positivity))
  let a (i : ℕ) := φ (N+i)
  let b (i : ℕ) := φ (N+i+1)
  have H (i : ℕ) : dist ((2^a i : ℕ) • p) ((2^b i : ℕ) • p) ≤ r := by
    have h1 : dist ((2^a i : ℕ) • p) w < r/2 := hN (N+i) (by omega)
    have h2 : dist ((2^b i : ℕ) • p) w < r/2 := hN (N+i+1) (by omega)
    exact (dist_triangle_right _ _ w).trans (by linarith)
  choose n hn using fun i => distZoom96
    (hinj.ne (hφ.lt_iff_lt.mpr (show N+i < N+i+1 by omega)).ne) (H i) hr'
  let u (i : ℕ) := ((2^(n i+a i) : ℕ) • p, (2^(n i+b i) : ℕ) • p)
  obtain ⟨⟨x,y⟩,ψ,hψ,hu⟩ := CompactSpace.tendsto_subseq u
  have hx := (continuous_fst.tendsto _).comp hu
  have hy := (continuous_snd.tendsto _).comp hu
  refine ⟨x,lateOmega96 (f := fun i => n (ψ i)+a (ψ i)) ?_ hx, y,
    lateOmega96 (f := fun i => n (ψ i)+b (ψ i)) ?_ hy, ?_⟩
  · intro i
    have h0 : i ≤ ψ i := hψ.id_le i
    have h1 : N+ψ i ≤ a (ψ i) := hφ.id_le _
    omega
  · intro i
    have h0 : i ≤ ψ i := hψ.id_le i
    have h1 : N+ψ i+1 ≤ b (ψ i) := hφ.id_le _
    omega
  · apply (isClosed_Icc (a := r/2) (b := r)).mem_of_tendsto (hx.dist hy)
    exact Eventually.of_forall fun i => by
      simpa only [Function.comp_apply, u, pow_add, mul_smul, mem_Icc] using hn (ψ i)

private theorem omegaInf96 {p : T}
    (hinj : Function.Injective fun i : ℕ => (2^i : ℕ) • p) :
    (Omega p).Infinite := by
  intro hf
  let S := (fun z : T × T => dist z.1 z.2) '' (Omega p ×ˢ Omega p)
  have hc : IsClosed (S \ {0}) := ((hf.prod hf).image _ |>.sdiff).isClosed
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (hc.isOpen_compl.mem_nhds (show (0:ℝ) ∈ (S \ {0})ᶜ by simp))
  let r := min (ε/2) (1/2)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨x,hx,y,hy,hl,hu⟩ := omegaPair96 hinj hr (min_le_right _ _)
  have hu' : dist x y < ε := lt_of_le_of_lt (hu.trans (min_le_left _ _)) (by linarith)
  have hb : dist x y ∈ Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg] using hu'
  exact h hb ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩, show dist x y ≠ 0 by linarith⟩

private theorem omegaShift96 {p u : T} (hu : u ∈ Omega p) (j : ℕ) :
    (2^j : ℕ) • u ∈ Omega p := by
  refine mem_iInter.mpr fun n => ?_
  have h : Continuous fun x : T => (2^j : ℕ) • x := continuous_id.nsmul _
  apply closure_mono _ (image_closure_subset_closure_image h
    (mem_image_of_mem _ (mem_iInter.mp hu n)))
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨j+i,show n ≤ j+i from le_add_left (show n ≤ i from hi),by simp [pow_add,mul_smul]⟩

private theorem infToW96 {p t : T} {K : Set T}
    (hi : (Omega p).Infinite) (h : ∀ z ∈ Omega p, t + z ∈ K) : t ∈ W (der K) := by
  obtain ⟨u,_,hu⟩ := hi.exists_accPt_of_subset_isCompact isCompact_univ (subset_univ _)
  obtain ⟨f,hf,ht⟩ := toSeq96 (A := Omega p) hu
  refine ⟨u,fun n => ?_⟩
  by_contra he
  have hh := iso96 he ((tendsto_const_nhds (x := t)).add (ht.nsmul (2^n : ℕ)))
    (fun i => h _ (omegaShift96 (hf i).2 n))
  have hz : Tendsto (fun i => f i - u) atTop (𝓝 0) := by
    simpa using ht.sub (tendsto_const_nhds (x := u))
  obtain ⟨i,hi',heq⟩ := ((avoidZero96 hz (fun i => sub_ne_zero.mpr (hf i).1)
    (show 0 < (2^n : ℕ) by positivity)).and hh).exists
  exact hi' (by rw [smul_sub,sub_eq_zero]; exact add_left_cancel heq)

private theorem irrInj96 {x : ℝ} (hx : Irrational x) :
    Function.Injective fun j : ℕ => (2^j : ℕ) • (x : T) := by
  suffices hh : ∀ i j : ℕ, i < j → (2^i : ℕ) • (x : T) ≠ (2^j : ℕ) • (x : T) by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hh j i h he.symm)
      (le_of_not_gt fun h => hh i j h he)
  intro i j hij he
  have h : (2^i : ℕ) < 2^j := pow_lt_pow_right₀ (by decide) hij
  let m := (2^j : ℕ) - 2^i
  have hm : 0 < m := Nat.sub_pos_of_lt h
  have hz : (↑(m • x) : T) = 0 := by
    rw [AddCircle.coe_nsmul, show m = (2^j : ℕ) - 2^i from rfl, sub_nsmul _ h.le, he, add_neg_cancel]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
  apply (irrational_iff_ne_rational x).mp hx k (m : ℤ) (by omega)
  rw [Int.cast_natCast,eq_div_iff (by positivity : (m:ℝ) ≠ 0),mul_comm]
  exact hk.symm

private theorem irrationalPow96 {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    Irrational ((2:ℝ) ^ ((m:ℝ) / n)) := by
  have hn := hm.trans hmn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply irrational_nrt_of_notint_nrt n (2^m : ℤ) _ _ hn
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ hn'.ne',
      Real.rpow_natCast]
    norm_cast
  · rintro ⟨z,hz⟩
    have hl := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < (m:ℝ)/n)
    have hu := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      ((div_lt_one hn').mpr (show (m:ℝ) < n by exact_mod_cast hmn))
    rw [hz] at hl hu
    rw [Real.rpow_one] at hu
    have h1 : (1:ℤ) < z := by exact_mod_cast hl
    have h2 : z < (2:ℤ) := by exact_mod_cast hu
    omega

private theorem wMon96 {A B : Set T} (h : A ⊆ B) : W A ⊆ W B := by
  rintro t ⟨u,hu⟩
  exact ⟨u,fun i => h (hu i)⟩

private theorem inW96 {B : Set T} {t : T} (ht : t ∈ B) : t ∈ W B :=
  ⟨0,fun _ => by simpa using ht⟩

private theorem manIrr96 {K : Set T} (h : hyp K) {t : ℝ} (ht : (t : T) ∈ K)
    (hi : Irrational ((2:ℝ)^t)) : (t : T) ∈ W (der K) :=
  infToW96 (omegaInf96 (irrInj96 hi)) (h t ht).1

private theorem rationalShift96 {K : Set T} (h : hyp K) {t : ℝ}
    (ht : (t : T) ∈ K) {q : ℚ} (hq : (q : ℝ) = (2:ℝ)^t)
    {z : T} (hz : z ∈ Omega (((2:ℝ)^t : ℝ) : T))
    (hne : z ≠ 0) {n : ℕ} (hn : 0 < n) (hzero : n • z = 0) :
    (t : T) + z ∈ W (der K) := by
  obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hzero
  rw [mul_one] at he
  have hm' : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hne (by simpa using he.symm))
  have hq' : q ≠ 0 := Rat.cast_ne_zero.mp (show (q : ℝ) ≠ 0 by rw [hq]; positivity)
  have hmK := (h t ht).1 z hz
  rw [← he, ← AddCircle.coe_add] at hmK ⊢
  apply manIrr96 h hmK
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), ← hq]
  exact (irrationalPow96 hm' hm).ratCast_mul hq'

private theorem inWW96 {K : Set T} (h : hyp K) {t : ℝ} (ht : (t : T) ∈ K) :
    (t : T) ∈ W (W (der K)) := by
  by_cases hi : Irrational ((2:ℝ)^t)
  · exact inW96 (manIrr96 h ht hi)
  obtain ⟨q,hq⟩ : ∃ q : ℚ, (q : ℝ) = (2:ℝ)^t := not_not.mp hi
  let p : T := (((2:ℝ)^t : ℝ) : T)
  by_cases hd : ∃ k : ℕ, (2^k : ℕ) • p = 0
  · exact inW96 (inW96 ((h t ht).2 hd))
  have hn : 0 < q.den := q.den_pos
  have hz : q.den • p = 0 := by
    unfold p
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, ← hq]
    have hr : (q : ℝ) = (q.num:ℝ) / q.den := by exact Rat.cast_def q
    rw [hr, mul_div_cancel₀ _ (show (q.den : ℝ) ≠ 0 by positivity)]
  let S : Set T := (fun k : ℕ => (((k:ℝ)/q.den*1 : ℝ) : T)) '' Iio q.den
  have hsc : IsClosed (S \ {0}) := ((finite_Iio q.den).image _ |>.sdiff).isClosed
  have ho : Omega p ⊆ S \ {0} := by
    intro x hx
    refine closure_minimal ?_ hsc (mem_iInter.mp hx 0)
    rintro _ ⟨i,_,rfl⟩
    have hh : q.den • (2^i : ℕ) • p = 0 := by rw [smul_comm,hz,smul_zero]
    obtain ⟨a,ha,ha'⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hh
    exact ⟨⟨a,ha,ha'⟩,fun he => hd ⟨i,he⟩⟩
  obtain ⟨u,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => (2^i : ℕ) • p)
  have hlim : u ∈ Omega p := lateOmega96 (f := φ) (fun i => hφ.id_le i) hu
  refine ⟨u,fun i => ?_⟩
  have hv := omegaShift96 hlim i
  obtain ⟨⟨a,ha,ha'⟩,hne⟩ := ho hv
  exact rationalShift96 h ht hq hv hne hn ((AddCircle.nsmul_eq_zero_iff hn).mpr ⟨a,ha,ha'⟩)

theorem twiceW {K : Set T} (h : hyp K) : K ⊆ W (W (der K)) := by
  intro t ht
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
  exact inWW96 (t := x) h ht

private theorem iterW96 {K : Set T} (h : hyp K) (n : ℕ) :
    der^[n] K ⊆ W (W (der^[n+1] K)) := by
  induction n with
  | zero => exact twiceW h
  | succ n ih =>
    rw [Function.iterate_succ_apply' der n,Function.iterate_succ_apply' der (n+1)]
    intro x hx
    have hh : x ∈ der (W (W (der^[n+1] K))) :=
      AccPt.mono hx (principal_mono.mpr ih)
    exact wMon96 derW (derW hh)

theorem finiteNonempty {K : Set T} (hne : K.Nonempty) (_hK : IsClosed K)
    (h : hyp K) : ∀ n : ℕ, (der^[n] K).Nonempty := by
  intro n
  induction n with
  | zero => exact hne
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨u,hu⟩ := iterW96 h n hx
    obtain ⟨v,hv⟩ := hu 0
    exact ⟨_,hv 0⟩

end Knuth

namespace Knuth
open Filter Topology Set Real OMA.S_oeis_a139004
noncomputable section

def L (x : ℝ) := logb 2 (logb 2 x)
def tower (t : ℝ) := (2 : ℝ)^((2:ℝ)^t)

def K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}

theorem closedK : IsClosed K := isClosed_iInter fun _ => isClosed_closure

lemma tower_pos (t : ℝ) : 0 < tower t := by unfold tower; positivity

lemma towerL {b : ℕ} (h : 2 ≤ b) : tower (L b) = b := by
  have h' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  unfold tower L
  rw [Real.rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) h'),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

lemma tower_next (t : ℝ) : tower (t+1) = tower t ^ 2 := by
  unfold tower
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]

lemma lower_one {t : ℝ} (h : Reach ⌊tower (t+1)⌋₊) : Reach ⌊tower t⌋₊ := by
  apply Reach.sqrt at h
  rw [tower_next] at h
  suffices e : Nat.sqrt ⌊tower t ^ 2⌋₊ = ⌊tower t⌋₊ by rwa [e] at h
  have h0 := (tower_pos t).le
  symm
  apply Nat.eq_of_le_of_lt_succ
  · rw [← Nat.lt_succ_iff, Nat.sqrt_lt, Nat.floor_lt (sq_nonneg _)]
    push_cast
    nlinarith [Nat.lt_floor_add_one (tower t)]
  · rw [Nat.lt_succ_iff, Nat.le_sqrt, Nat.le_floor_iff (sq_nonneg _)]
    push_cast
    nlinarith [Nat.floor_le h0]

lemma lower {x y : ℝ} (hx : Reach ⌊tower x⌋₊) (eq : (y : T) = (x : T)) (le : y ≤ x) :
    Reach ⌊tower y⌋₊ := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp eq)
  have he : (k : ℝ) = -y + x := by simpa using hk
  have hk0 : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have hxy : x = y + (k.toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
    linarith
  rw [hxy] at hx
  clear hxy hk hk0 he
  generalize k.toNat = m at hx
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc] at hx
    exact ih (lower_one hx)

lemma lift_closure {p : Set T} {t : ℝ} (ht : (t : T) ∈ closure p) :
    t ∈ closure ((fun x : ℝ => (x : T)) ⁻¹' p) := by
  have h : IsOpenMap (fun x : ℝ => (x : T)) := QuotientAddGroup.isOpenMap_coe
  exact h.preimage_closure_subset_closure_preimage ht

theorem near {t : ℝ} (ht : (t : T) ∈ K) :
    ∃ b : ℕ, Reach b ∧ |(b : ℝ) - tower t| ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (lift_closure ((mem_iInter.mp ht) m))
  have hl : Tendsto (fun n => tower (s n)) atTop (𝓝 (tower t)) := by
    exact (show Continuous tower by unfold tower; fun_prop (disch := norm_num)).continuousAt.tendsto.comp lim
  obtain ⟨i,hi,hlt,hgt⟩ := ((lim.eventually (gt_mem_nhds hm)).and
    ((hl.eventually (gt_mem_nhds (Nat.lt_floor_add_one (tower t)))).and
     (hl.eventually (lt_mem_nhds (show (⌊tower t⌋₊:ℝ) - 1 < tower t by
       linarith [Nat.floor_le (tower_pos t).le]))))).exists
  obtain ⟨b,hb,h2,hbig,he⟩ := hs i
  have hr : Reach ⌊tower (L b)⌋₊ := by rw [towerL h2, Nat.floor_natCast]; exact hb
  have h1 : ⌊tower (s i)⌋₊ ≤ ⌊tower t⌋₊ := Nat.lt_succ_iff.mp
    ((Nat.floor_lt (tower_pos _).le).mpr (by push_cast; exact hlt))
  have h2' : ⌊tower t⌋₊ ≤ ⌊tower (s i)⌋₊ + 1 := by
    by_contra! h
    have hh : (⌊tower (s i)⌋₊:ℝ)+2 ≤ (⌊tower t⌋₊:ℝ) := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one (tower (s i))]
  have hh : (⌊tower (s i)⌋₊:ℝ) ≤ (⌊tower t⌋₊:ℝ) := by exact_mod_cast h1
  by_cases e : tower t = ⌊tower t⌋₊
  · refine ⟨⌊tower (s i)⌋₊,lower hr he.symm (le_trans hi.le hbig), ?_⟩
    have hh' : (⌊tower t⌋₊:ℝ) ≤ (⌊tower (s i)⌋₊:ℝ)+1 := by exact_mod_cast h2'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have l := lt_of_le_of_ne (Nat.floor_le (tower_pos t).le) (Ne.symm e)
  obtain ⟨j,hj,hjl,hju⟩ := ((lim.eventually (gt_mem_nhds hm)).and
    ((hl.eventually (lt_mem_nhds l)).and (hl.eventually (gt_mem_nhds (Nat.lt_floor_add_one (tower t)))))).exists
  obtain ⟨b',hr',h2'',hb',he'⟩ := hs j
  have hy : Reach ⌊tower (s j)⌋₊ := lower (x:=L b') (by rw [towerL h2'', Nat.floor_natCast]; exact hr') he'.symm (le_trans hj.le hb')
  rw [(Nat.floor_eq_iff (tower_pos _).le).mpr ⟨hjl.le,hju⟩] at hy
  exact ⟨_,hy,abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (tower t)], by linarith⟩⟩

theorem inK {b : ℕ → ℕ} {u : T} (hr : ∀ᶠ i in atTop, Reach (b i))
    (hb : Tendsto b atTop atTop)
    (hu : Tendsto (fun i => (L (b i) : T)) atTop (𝓝 u)) : u ∈ K := by
  have ht : Tendsto (fun i => L (b i)) atTop atTop := by
    have hl := Real.tendsto_logb_atTop (b := 2) (by norm_num)
    exact hl.comp (hl.comp (tendsto_natCast_atTop_atTop.comp hb))
  refine mem_iInter.mpr fun n => isClosed_closure.mem_of_tendsto hu ?_
  filter_upwards [hr, hb.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (n:ℝ))] with i hi h2 h3
  exact subset_closure ⟨b i,hi,h2,h3,rfl⟩

theorem nonemptyK : K.Nonempty := by
  have ex (n : ℕ) : ∃ b : ℕ, Reach b ∧ n+4 ≤ b := by
    induction n with
    | zero => exact ⟨4,.start,by decide⟩
    | succ n ih =>
      obtain ⟨b,hb,h⟩ := ih
      obtain _ | b := b
      · omega
      refine ⟨_, .fact hb, ?_⟩
      rw [Nat.factorial_succ]
      nlinarith [Nat.self_le_factorial b]
  choose b hb h using ex
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono (f := id) (fun n => le_trans
    (Nat.le_add_right n 4) (h n)) tendsto_id
  obtain ⟨t, -, φ, hm, hu⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (L (b n) : T)) (fun _ => Set.mem_univ _)
  exact ⟨t,inK (b := b ∘ φ) (Eventually.of_forall fun i => hb _) (ht.comp hm.tendsto_atTop) hu⟩


def c : ℝ := 1 / Real.log 2

lemma log_ratio : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero

theorem fac_log :
    Tendsto (fun n : ℕ => logb 2 (n.factorial : ℝ) / n - logb 2 (n : ℝ)) atTop (𝓝 (-c)) := by
  have ha := (Real.continuousAt_log (x := √π) (by positivity)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => log (2 * (n : ℝ)) / n) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := log 2)).div_atTop hn).add (log_ratio.comp hn)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply]
    rw [log_mul (by norm_num) (by positivity), add_div]
  have hl := (((ha.div_atTop hn).add (hb.const_mul (1/2))).sub
    (tendsto_const_nhds (x := (1:ℝ)))).div_const (log 2)
  simp only [mul_zero, add_zero, zero_sub, neg_div] at hl
  unfold c
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, logb]
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  have hnz : (n : ℝ) ≠ 0 := by positivity
  have hlz : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp
  ring

theorem fac_zoom {Y : ℕ → ℝ} {b : ℕ → ℕ} (hY : Tendsto Y atTop atTop)
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1) :
    Tendsto (fun n => logb 2 ((b n).factorial : ℝ) / (2 : ℝ) ^ Y n - Y n)
      atTop (𝓝 (-c)) := by
  let X := fun n => (2 : ℝ) ^ Y n
  have hX : Tendsto X atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hY
  have hb' : ∀ᶠ n in atTop, |(b n : ℝ) - X n| ≤ 1 := hb
  have hbR : Tendsto (fun i => (b i : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hb', hX.eventually (eventually_ge_atTop (z+1))] with n hh hz
    change z ≤ (b n : ℝ)
    linarith [(abs_le.mp hh).1]
  have hbN : Tendsto b atTop atTop := tendsto_natCast_atTop_iff.mp hbR
  have pos (i : ℕ) : 0 < X i := by unfold X; positivity
  have shrink {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun i => ((b i : ℝ) - X i) * f i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hf.norm.trans_eq (by simp))
    filter_upwards [hb'] with n hh
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  have ratio : Tendsto (fun i => (b i : ℝ) / X i) atTop (𝓝 1) := by
    have h := (shrink hX.inv_tendsto_atTop).add_const 1
    rw [zero_add] at h
    apply h.congr
    intro i
    have := pos i
    simp only [Pi.inv_apply]
    field_simp
    ring
  have lratio : Tendsto (fun i => logb 2 ((b i : ℝ) / X i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_logb (b:=2) (x:=1) one_ne_zero).tendsto.comp ratio
  have hs := (log_ratio.comp hX).div_const (Real.log 2)
  rw [zero_div] at hs
  have small := shrink hs
  have h := (((fac_log.comp hbN).add lratio).mul ratio).add small
  simp only [add_zero, mul_one] at h
  apply h.congr'
  filter_upwards [hbR.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  have e : logb 2 (X i) = Y i := Real.logb_rpow (by norm_num) (by norm_num)
  rw [logb_div hi.ne' (pos i).ne']
  change _ = _ / X i - Y i
  rw [← e]
  have := pos i
  have hlz : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold logb
  field_simp
  ring

lemma cont_cast : Continuous (fun t : ℝ => (t : T)) := AddCircle.continuous_mk' _
lemma cast_nat (n : ℕ) : ((n : ℝ) : T) = 0 := by
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨n, by simp⟩

lemma grow {Y : ℕ → ℝ} {b : ℕ → ℕ} (hY : Tendsto Y atTop atTop)
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1) :
    Tendsto b atTop atTop := by
  have hx := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hY
  apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hb, hx.eventually (eventually_ge_atTop (z+1))] with i h hi
  change z+1 ≤ (2:ℝ)^Y i at hi
  change z ≤ (b i:ℝ)
  linarith [(abs_le.mp h).1]

lemma log_perturb {X Y : ℕ → ℝ} {d : ℝ} (hY : Tendsto Y atTop atTop)
    (he : Tendsto (fun n => X n - Y n) atTop (𝓝 d)) :
    Tendsto (fun n => logb 2 (X n) - logb 2 (Y n)) atTop (𝓝 0) := by
  have ht := (he.div_atTop hY).add_const 1
  rw [zero_add] at ht
  have hr : Tendsto (fun i => X i / Y i) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [hY.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
    ring
  have hs : Tendsto (fun i => logb 2 (X i / Y i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_logb (b:=2) (x:=1) one_ne_zero).tendsto.comp hr
  apply hs.congr'
  filter_upwards [hY.eventually (eventually_gt_atTop 0),hr.eventually (lt_mem_nhds zero_lt_one)]
    with i hi he'
  have := ne_of_gt he'
  have hx : X i ≠ 0 := fun h => this (by rw [h,zero_div])
  exact logb_div hx hi.ne'

lemma zoom {Y : ℕ → ℝ} {b : ℕ → ℕ} {u : T} (hY : Tendsto Y atTop atTop)
    (hr : ∀ᶠ n in atTop, Reach (b n))
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1)
    (hu : Tendsto (fun i => ((Y i + logb 2 (Y i) : ℝ) : T)) atTop (𝓝 u)) :
    u ∈ K := by
  have hbt := grow hY hb
  have hf : Tendsto (fun i => (b i).factorial) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.self_le_factorial (b i)) hbt
  refine inK (b := fun i => (b i).factorial) (hr.mono fun _ h => .fact h) hf ?_
  have hd := log_perturb (X:=fun i => logb 2 ((b i).factorial:ℝ) / (2:ℝ)^Y i)
    hY (fac_zoom hY hb)
  have he := hu.add (cont_cast.continuousAt.tendsto.comp hd)
  simp only [AddCircle.coe_zero, add_zero] at he
  apply he.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 1)] with i h
  have hx : 0 < logb 2 ((b i).factorial:ℝ) := Real.logb_pos (by norm_num)
    (by exact_mod_cast h)
  simp only [Function.comp_apply]
  rw [← AddCircle.coe_add, Real.logb_div hx.ne' (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  unfold L
  congr 1
  ring

lemma add_big {f g : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop (𝓝 a)) : Tendsto (fun n => f n + g n) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hf.eventually (eventually_ge_atTop (z-a+1)),
    hg.eventually (lt_mem_nhds (show a-1 < a by linarith))] with i h h'
  linarith

lemma prod_scale {j : ℕ → ℕ} {t : ℕ → ℝ} {a : ℝ} (hj : Tendsto j atTop atTop)
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => (2 : ℝ)^(j n) * (2:ℝ)^(t n)) atTop atTop := by
  have hh : Tendsto (fun i => (j i : ℝ) + t i) atTop atTop :=
    add_big (tendsto_natCast_atTop_atTop.comp hj) ht
  apply ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hh).congr
  intro i
  simp only [Function.comp_apply, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]

lemma scale_log (j : ℕ) (t : ℝ) : logb 2 ((2:ℝ)^j * (2:ℝ)^t) = j + t := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.logb_rpow (by norm_num) (by norm_num)]

lemma scale_cast (j : ℕ) (t : ℝ) :
    (((2:ℝ)^j * (2:ℝ)^t : ℝ) : T) = (2^j:ℕ) • (((2:ℝ)^t:ℝ) : T) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  push_cast
  rfl

theorem mag {j : ℕ → ℕ} {t : ℕ → ℝ} {a : ℝ} {z : T}
    (hj : Tendsto j atTop atTop) (ht : Tendsto t atTop (𝓝 a))
    (hm : ∀ i, (t i : T) ∈ K)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^t i : ℝ) : T)) atTop (𝓝 z)) :
    (a : T) + z ∈ K := by
  have h (i : ℕ) := near (t:=(j i:ℝ)+t i) (by rw [AddCircle.coe_add,cast_nat,zero_add]; exact hm i)
  choose b hr he using h
  refine zoom (prod_scale hj ht) (Eventually.of_forall hr) (Eventually.of_forall ?_) ?_
  · intro i
    simpa only [tower, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast] using he i
  apply ((cont_cast.continuousAt.tendsto.comp ht).add hz).congr
  intro i
  rw [scale_log, AddCircle.coe_add, AddCircle.coe_add, cast_nat, zero_add,add_comm]
  rfl

lemma omega_step {t : ℝ} (ht : (t:T) ∈ K) {z : T}
    (hz : z ∈ Omega (((2:ℝ)^t:ℝ) : T)) : (t:T) + z ∈ K := by
  have h (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ dist ((2^k:ℕ) • (((2:ℝ)^t:ℝ):T)) z < 1 / ((i:ℝ)+1) := by
    obtain ⟨_,⟨k,hk,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hz i)
      (1 / ((i:ℝ)+1)) (by positivity)
    exact ⟨k,hk,by rw [dist_comm]; exact hd⟩
  choose j hj he using h
  refine mag (t:=fun _ => t) (j:=j) (tendsto_atTop_mono hj tendsto_id)
    tendsto_const_nhds (fun _ => ht) ?_
  simp only [scale_cast]
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (he i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma down_zoom {X : ℕ → ℝ} {u : T} (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ i in atTop, Reach ⌊(2:ℝ)^X i⌋₊)
    (hu : Tendsto (fun i => ((X i + logb 2 (X i) : ℝ) : T)) atTop (𝓝 u)) :
    u ∈ K := by
  refine zoom hX hr (Eventually.of_forall fun i => ?_) hu
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((2:ℝ)^X i)],
    by linarith [Nat.floor_le (show 0 ≤ (2:ℝ)^X i by positivity)]⟩

lemma lowered {h b : ℕ} (hr : Reach b) (hb : 2 ≤ b) {y : ℝ} (hy : 0 < y)
    (he : (y:T) = 0) :
    Reach ⌊(2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^y / (2:ℝ)^h)⌋₊ := by
  have hl : 0 < logb 2 (b:ℝ) := Real.logb_pos (by norm_num)
    (by exact_mod_cast (show 1 < b by omega))
  have ee : tower (L b - y - h) = (2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^y / (2:ℝ)^h) := by
    unfold tower L
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_logb (by norm_num) (by norm_num) hl, Real.rpow_natCast]
  rw [← ee]
  refine lower (x:=L b) ?_ ?_ (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  · rw [towerL hb,Nat.floor_natCast]
    exact hr
  rw [AddCircle.coe_sub,AddCircle.coe_sub,he,cast_nat,sub_zero,sub_zero]

theorem dyadic {t : ℝ} (ht : (t:T) ∈ K) {m : ℕ}
    (hm : (2^m:ℕ) • (((2:ℝ)^t : ℝ):T) = 0) (h : ℕ) :
    (t:T) + ((-c / (2:ℝ)^h : ℝ) : T) ∈ K := by
  let Y := fun i : ℕ => (2:ℝ)^i * (2:ℝ)^t
  have hY : Tendsto Y atTop atTop := prod_scale tendsto_id tendsto_const_nhds
  have hy (i : ℕ) : 0 < Y i := by unfold Y; positivity
  have hy0 (i : ℕ) (hi : m ≤ i) : (Y i : T) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold Y
    rw [scale_cast,add_comm,pow_add,mul_smul,hm,smul_zero]
  have hn (i : ℕ) := near (t:=(i:ℝ)+t) (by rw [AddCircle.coe_add,cast_nat,zero_add]; exact ht)
  choose b hr he using hn
  have hb : ∀ᶠ i in atTop, |(b i : ℝ) - (2:ℝ)^Y i| ≤ 1 :=
    Eventually.of_forall fun i => by
      simpa only [tower,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] using he i
  let X := fun i => logb 2 ((b i).factorial : ℝ) / (2:ℝ)^Y i / (2:ℝ)^h
  let V := fun i => Y i / (2:ℝ)^h
  have hV : Tendsto V atTop atTop := hY.atTop_div_const (by positivity)
  have he' : Tendsto (fun i => X i - V i) atTop (𝓝 (-c / (2:ℝ)^h)) := by
    simpa only [X,V,sub_div] using (fac_zoom hY hb).div_const ((2:ℝ)^h)
  have hX : Tendsto X atTop atTop := (add_big hV he').congr (by intro i; ring)
  refine down_zoom hX ?_ ?_
  · filter_upwards [eventually_ge_atTop m, (grow hY hb).eventually (eventually_ge_atTop 2)]
      with i hi hi'
    exact lowered (h:=h) (.fact (hr i)) (hi'.trans (Nat.self_le_factorial _)) (hy i) (hy0 i hi)
  have hp := log_perturb hV he'
  have hg := (cont_cast.continuousAt.tendsto.comp he').add (cont_cast.continuousAt.tendsto.comp hp)
  simp only [AddCircle.coe_zero,add_zero] at hg
  apply ((tendsto_const_nhds (x:=(t:T))).add hg).congr'
  filter_upwards [eventually_ge_atTop (m+h)] with i hi
  have hv : V i = (2:ℝ)^(i-h) * (2:ℝ)^t := by
    unfold V Y
    rw [show (2:ℝ)^i = 2^(i-h) * 2^h by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  have ev : (V i : T) = 0 := by rw [hv]; exact hy0 (i-h) (by omega)
  have el : (logb 2 (V i) : T) = (t:T) := by
    rw [hv,scale_log,AddCircle.coe_add,cast_nat,zero_add]
  simp only [Function.comp_apply, AddCircle.coe_add, AddCircle.coe_sub, ev, el]
  abel

theorem dyadic_der {t : ℝ} (ht : (t:T) ∈ K) {m : ℕ}
    (hm : (2^m:ℕ) • (((2:ℝ)^t : ℝ):T) = 0) : (t:T) ∈ der K := by
  have hu : Tendsto (fun h : ℕ => c / (2:ℝ)^h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl := (tendsto_const_nhds (x:=(t:T))).add (cont_cast.continuousAt.tendsto.comp hu.neg)
  simp only [neg_zero, AddCircle.coe_zero, add_zero,Function.comp_def,← neg_div] at hl
  have cp : 0 < c := one_div_pos.mpr (Real.log_pos (by norm_num))
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨h,hh,hlt⟩ := ((hl.eventually hU).and (hu.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨_,⟨hh,dyadic ht hm h⟩,?_⟩
  intro he
  have eq := add_left_cancel (he.trans (add_zero (t:T)).symm)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp eq
  have hk' : (k : ℝ) = -c / (2:ℝ)^h := by simpa using hk
  have h1 : (k : ℝ) < 0 := by rw [hk',neg_div]; exact neg_neg_of_pos (by positivity)
  have h2 : (-1:ℝ) < k := by rw [hk',neg_div]; linarith
  have h3 : k < 0 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  omega

theorem k_hyp : hyp K := fun _ h => ⟨fun _ hu => omega_step h hu,
  fun ⟨_, hm⟩ => dyadic_der h hm⟩

lemma pair_seq {t : ℝ} (ht : (t:T) ∈ der K) :
    ∃ p q : ℕ → ℝ, Tendsto p atTop (𝓝 t) ∧ Tendsto q atTop (𝓝 t) ∧
      (∀ i, (p i:T) ∈ K) ∧ (∀ i, (q i:T) ∈ K) ∧ (∀ i, p i < q i) := by
  have hc : (t:T) ∈ closure (K \ {(t:T)}) := by
    refine mem_closure_iff.mpr fun U hU h => ?_
    obtain ⟨x, ⟨hu,hk⟩,hx⟩ := accPt_iff_nhds.mp ht U (hU.mem_nhds h)
    exact ⟨x,hu,hk,hx⟩
  have hk : (t:T) ∈ K := closure_minimal sdiff_subset closedK hc
  obtain ⟨r,hr,hl⟩ := mem_closure_iff_seq_limit.mp (lift_closure hc)
  refine ⟨fun i => min t (r i),fun i => max t (r i), ?_,?_,?_,?_,?_⟩
  · simpa using (tendsto_const_nhds (x:=t)).min hl
  · simpa using (tendsto_const_nhds (x:=t)).max hl
  · intro i
    dsimp only
    rcases le_total t (r i) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]; exact (hr i).1
  · intro i
    dsimp only
    rcases le_total t (r i) with h|h
    · rw [max_eq_right h]; exact (hr i).1
    rwa [max_eq_left h]
  · intro i
    dsimp only
    have ne : r i ≠ t := fun e => (hr i).2 (by simp [e])
    rcases lt_or_gt_of_ne ne with h|h
    · rwa [min_eq_right h.le,max_eq_left h.le]
    rwa [min_eq_left h.le,max_eq_right h.le]

lemma pick_scale {d : ℕ → ℝ} (hp : ∀ i, 0 < d i) (hd : Tendsto d atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᶠ i in atTop, (2:ℝ)^(k i) * d i ∈ Icc (1/4:ℝ) (1/2) := by
  have ex (i : ℕ) : ∃ k : ℕ, d i ≤ 1/2 → (2:ℝ)^k * d i ∈ Icc (1/4:ℝ) (1/2) := by
    by_cases h : d i ≤ 1/2
    · have h' : (1:ℝ) ≤ (1/2) / d i := (le_div_iff₀ (hp i)).mpr (by linarith)
      obtain ⟨n,hl,hr⟩ := exists_nat_pow_near h' (show (1:ℝ)<2 by norm_num)
      rw [pow_succ] at hr
      have := (div_lt_iff₀ (hp i)).mp hr
      exact ⟨n, fun _ => ⟨by linarith,(le_div_iff₀ (hp i)).mp hl⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose k hk using ex
  have he := (hd.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))).mono
    (fun i hi => hk i hi.le)
  refine ⟨k,tendsto_atTop.2 fun z => ?_,he⟩
  have hs := hd.const_mul ((2:ℝ)^z)
  rw [mul_zero] at hs
  filter_upwards [he,hs.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with i hi hi'
  by_contra! h
  exact (not_lt.mpr (hi.1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.le) (hp i).le))) hi'

def wind (k : ℕ → ℕ) (p : ℕ → ℝ) (i h : ℕ) : T :=
  (((2:ℝ)^(k i-h) * (2:ℝ)^(p i) : ℝ) : T)

lemma tower_wind {t : ℝ} {k : ℕ → ℕ} {p : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hp : Tendsto p atTop (𝓝 t))
    (hm : ∀ i, (p i:T) ∈ K) {x : ℕ → T}
    (hx : Tendsto (wind k p) atTop (𝓝 x)) (h : ℕ) :
    (t:T) + x h ∈ K ∧ 2 • ((t:T) + x (h+1)) = (t:T) + x h + (t:T) := by
  have hh : Tendsto (fun i => k i - h) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (z+h))] with i hi
    omega
  have e : 2 • x (h+1) = x h := by
    have hl := tendsto_pi_nhds.mp hx (h+1)
    have h2 := hl.add hl
    rw [two_nsmul]
    apply tendsto_nhds_unique_of_eventuallyEq h2 (tendsto_pi_nhds.mp hx h)
    filter_upwards [hk.eventually (eventually_ge_atTop (h+1))] with i hi
    simp only [wind]
    rw [← AddCircle.coe_add, ← two_mul, ← mul_assoc, ← pow_succ',
      show k i - (h+1) + 1 = k i - h by omega]
  exact ⟨mag hh hp hm (tendsto_pi_nhds.mp hx h), by rw [smul_add,e,two_nsmul]; abel⟩

theorem k_center : der K ⊆ centers K := by
  intro u hu
  obtain ⟨t,rfl⟩ := (show Function.Surjective (fun t : ℝ => (t:T)) from
    QuotientAddGroup.mk_surjective) u
  obtain ⟨p,q,hp,hq,hpm,hqm,hl⟩ := pair_seq hu
  let d := fun i : ℕ => (2:ℝ)^(q i) - (2:ℝ)^(p i)
  have hc : Continuous (fun t : ℝ => (2:ℝ)^t) := by fun_prop (disch := norm_num)
  have hd : Tendsto d atTop (𝓝 0) := by
    have hw := (hc.continuousAt.tendsto.comp hq).sub (hc.continuousAt.tendsto.comp hp)
    rw [sub_self] at hw
    exact hw
  obtain ⟨k,hk,hb⟩ := pick_scale (d:=d)
    (fun i => sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (hl i))) hd
  let r := fun i => (2:ℝ)^k i * d i
  let f := fun i => (r i, wind k p i, wind k q i)
  have hcomp : IsCompact (Icc (1/4:ℝ) (1/2) ×ˢ (univ : Set ((ℕ → T) × (ℕ → T)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨a,x,y⟩,hab,φ,hφ,hf⟩ := hcomp.tendsto_subseq' (x:=f)
    (hb.frequently.mono fun i hi => ⟨hi,mem_univ _⟩)
  rw [nhds_prod_eq,nhds_prod_eq] at hf
  have hr : Tendsto (r ∘ φ) atTop (𝓝 a) := hf.fst
  have hx : Tendsto (wind (k ∘ φ) (p ∘ φ)) atTop (𝓝 x) := hf.snd.fst
  have hy : Tendsto (wind (k ∘ φ) (q ∘ φ)) atTop (𝓝 y) := hf.snd.snd
  have hφt := hφ.tendsto_atTop
  have xp := tower_wind (hk.comp hφt) (hp.comp hφt) (fun i => hpm (φ i)) hx
  have yp := tower_wind (hk.comp hφt) (hq.comp hφt) (fun i => hqm (φ i)) hy
  have htk : (t:T) ∈ K := closedK.mem_of_tendsto
    (cont_cast.continuousAt.tendsto.comp hp) (Eventually.of_forall hpm)
  refine ⟨htk,a,fun h => (t:T)+x h,fun h => (t:T)+y h, hab.1.1,hab.1.2,
    fun h => ⟨(xp h).1,(yp h).1,(xp h).2,(yp h).2,?_⟩⟩
  rw [add_sub_add_left_eq_sub]
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_pi_nhds.mp hy h).sub (tendsto_pi_nhds.mp hx h))
    (cont_cast.continuousAt.tendsto.comp (hr.div_const ((2:ℝ)^h)))
  filter_upwards [(hk.comp hφt).eventually (eventually_ge_atTop h)] with i hi
  change h ≤ k (φ i) at hi
  simp only [wind,Function.comp_apply,← AddCircle.coe_sub,r,d]
  congr 1
  rw [show (2:ℝ)^k (φ i) = 2^(k (φ i)-h) * 2^h by rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp
  
theorem reach_inner {n : ℕ} (hn : 0 < n) (h : (L ((n^2+1 : ℕ) : ℝ) : T) ∈ K) :
    Reach n := by
  obtain ⟨b,hb,hb'⟩ := near h
  have hn' : 2 ≤ n^2+1 := by nlinarith
  rw [towerL hn'] at hb'
  obtain ⟨hl,hu⟩ := abs_le.mp hb'
  have h1 : n^2 ≤ b := by
    exact_mod_cast (show (n:ℝ)^2 ≤ (b:ℝ) by push_cast at hl; linarith)
  have h2 : b ≤ n^2 + 2 := by
    exact_mod_cast (show (b:ℝ) ≤ (n:ℝ)^2 + 2 by push_cast at hu; linarith)
  have e : Nat.sqrt b = n := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith)))
    (Nat.le_sqrt.mpr (by simpa only [sq] using h1))
  exact e ▸ Reach.sqrt hb

end
end Knuth

theorem OMA.solution : OMA.R_oeis_a139004_R1.H1 := by
  exact ⟨Knuth.closedK, Knuth.nonemptyK, Knuth.k_center,
    Knuth.finiteNonempty Knuth.nonemptyK Knuth.closedK Knuth.k_hyp,
    fun _ hn hm => Knuth.reach_inner hn hm⟩

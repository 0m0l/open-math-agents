import OMAReductions.R_oeis_a139004_R1_H3_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48fffdffb04dedb15904d8c3ba5c2b57c397f51f/proofs/oeis-a139004.R1.H1.lean
-- Phase magnification by dzako and collaborators, H1, based on desk note 2469902.
namespace Knuth
open Filter Topology Set
abbrev T := AddCircle (1 : ℝ)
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

open OMA.R_oeis_a139004_R1_H3_R2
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

end
end Knuth

namespace Knuth
open Filter Topology Set

/-- Any sequence in the circle whose finite subset sums avoid a nonempty arc
has all its cluster points in a single finite subgroup. -/
lemma finite_cluster (x : ℕ → T) (p : T)
    (hf : ∀ s : Finset ℕ, p + ∑ i ∈ s, x i ∈ K) (gap : K ≠ univ) :
    ∃ m : ℕ, 0 < m ∧ Tendsto (fun n => m • x n) atTop (𝓝 0) := by
  let A : Set T := {y | MapClusterPt y atTop x}
  let B : Set T := {w | ∀ s : Finset ℕ, p + ∑ i ∈ s, x i + w ∈ K}
  have hs : ∀ w ∈ AddSubmonoid.closure A, w ∈ B := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction_right with
    | zero =>
      intro s
      simpa using hf s
    | add_right a ha b hb ih =>
      intro s
      have h : ∀ᶠ n in atTop, p + ∑ i ∈ s, x i + (a + x n) ∈ K := by
        filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
        have hn' : n ∉ s := fun h => hn.not_ge (Finset.le_sup (f:=id) h)
        have := ih (insert n s)
        rw [Finset.sum_insert hn'] at this
        convert this using 1
        abel
      have hb' : MapClusterPt b atTop x := hb
      obtain ⟨φ,hφ,ht⟩ := hb'.tendsto_subseq
      exact closedK.mem_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.add ht))
        (hφ.tendsto_atTop.eventually h)
  have nd : ¬ Dense (AddSubmonoid.closure A : Set T) := by
    intro hd
    apply gap
    refine Set.eq_univ_of_forall fun y => ?_
    have sub : (AddSubmonoid.closure A : Set T) ⊆ {z | p+z ∈ K} := by
      intro z hz
      simpa using hs z hz ∅
    have h := closure_minimal sub (closedK.preimage (continuous_const.add continuous_id)) (hd (y-p))
    change p+(y-p) ∈ K at h
    rwa [add_sub_cancel] at h
  rw [dense_addSubmonoidClosure_iff_addSubgroupClosure,AddCircle.dense_addSubgroup_iff_ne_zmultiples] at nd
  push Not at nd
  obtain ⟨a,ha,ha'⟩ := nd
  refine ⟨addOrderOf a,Nat.pos_of_ne_zero ha,?_⟩
  by_contra bad
  obtain ⟨U,hU,hbad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨V,hV,ho,hz⟩ := mem_nhds_iff.mp hU
  have hc : IsCompact {y : T | addOrderOf a • y ∉ V} :=
    (ho.isClosed_compl.preimage (continuous_const_smul (addOrderOf a))).isCompact
  obtain ⟨y,hy,hc'⟩ := hc.exists_mapClusterPt_of_frequently (f:=x)
    (hbad.mono fun _ h hv => h (hV hv))
  have hys : y ∈ AddSubgroup.closure A := AddSubgroup.subset_closure hc'
  rw [ha'] at hys
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hys
  apply hy
  rw [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]
  exact hz
end Knuth

namespace Knuth
open Set Filter Topology Real

/-- Derivative of the mantissa at the dyadic magnification scales. -/
theorem scale_limit (t d : ℝ) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * (2:ℝ)^(t+((2:ℝ)^n)⁻¹*d) -
      (2:ℝ)^n * (2:ℝ)^t) atTop (𝓝 (log 2 * d * (2:ℝ)^t)) := by
  have h : HasDerivAt (fun x : ℝ => (2:ℝ)^(t+x*d)) (log 2*d*(2:ℝ)^t) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add t).const_rpow
      (by norm_num : (0:ℝ)<2)
  have hs := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have he : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun n => (show 0 < ((2:ℝ)^n)⁻¹ by positivity)⟩
  simpa only [Function.comp_def, inv_inv, smul_eq_mul, zero_mul, zero_add, add_zero, mul_sub] using
    h.tendsto_slope_zero_right.comp he

/-- One translate works simultaneously for every displacement, with no
uniformity requirement on when each displacement becomes available. -/
theorem tangent_copy (t : ℝ) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    ∃ p : T, ∀ d : ℝ, (∀ᶠ n in atTop, ((t+((2:ℝ)^j n)⁻¹*d:ℝ):T) ∈ K) →
      p + ((log 2 * d * (2:ℝ)^t : ℝ):T) ∈ K := by
  let z (n : ℕ) := (((2:ℝ)^j n * (2:ℝ)^t : ℝ) : T)
  obtain ⟨w,φ,hφ,hw⟩ := CompactSpace.tendsto_subseq z
  refine ⟨(t:T) + w,?_⟩
  intro d hd
  let u (n : ℕ) := t+((2:ℝ)^j n)⁻¹*d
  have hu : Tendsto u atTop (𝓝 t) := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hj).inv_tendsto_atTop
    simpa only [u,Pi.inv_apply,zero_mul,add_zero,Function.comp_def] using (h.mul_const d).const_add t
  have hc := (OMA.R_oeis_a139004_R1_H3_R2.cont_cast.continuousAt.tendsto.comp
    ((scale_limit t d).comp (hj.comp hφ.tendsto_atTop)))
  have hlim : Tendsto (fun n => (((2:ℝ)^j (φ n)*(2:ℝ)^u (φ n) : ℝ) : T))
      atTop (𝓝 (w + ((log 2*d*(2:ℝ)^t : ℝ):T))) := by
    apply (hw.add hc).congr
    intro n
    simp only [Function.comp_apply, z, u, AddCircle.coe_sub, add_sub_cancel]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hd)
  have hshift : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => Nat.le_add_right n _) tendsto_id
  rw [add_assoc]
  exact mag (j:=fun n => j (φ (n+N))) (t:=fun n => u (φ (n+N)))
    ((hj.comp hφ.tendsto_atTop).comp hshift) ((hu.comp hφ.tendsto_atTop).comp hshift)
    (fun n => hN _ (Nat.le_add_left N n)) (hlim.comp hshift)
end Knuth

namespace Knuth
open Filter Topology Set Real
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

theorem geometric (p : T) (q : ℕ) (hq : 2 ≤ q) (a : ℝ) (ha : Irrational a)
    (hf : ∀ s : Finset ℕ, p + ∑ i ∈ s, (q^i : ℕ) • (a:T) ∈ K) : K = univ := by
  by_contra gap
  obtain ⟨m,hm,ht⟩ := finite_cluster (fun i => (q^i : ℕ) • (a:T)) p hf gap
  let u (i : ℕ) := m • ((q^i:ℕ) • (a:T))
  have ne (i : ℕ) : u i ≠ 0 := by
    intro h
    have hz : ((↑((m*q^i) • a) : T)) = 0 := by
      rw [AddCircle.coe_nsmul,mul_smul]
      exact h
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one] at hk
    have hqi : 0 < m*q^i := Nat.mul_pos hm (pow_pos (by omega) _)
    apply (irrational_iff_ne_rational a).mp ha k (↑(m*q^i) : ℤ) (by omega)
    rw [Int.cast_natCast,eq_div_iff (by positivity : ((m*q^i:ℕ):ℝ) ≠ 0),mul_comm]
    exact hk.symm
  have hlim : Tendsto (fun i => ‖u i‖) atTop (𝓝 0) := by simpa using ht.norm
  have hb : ∀ᶠ i in atTop, (q:ℝ)*‖u i‖ ≤ 1/2 := by
    have hl := hlim.const_mul (q:ℝ)
    rw [mul_zero] at hl
    exact hl.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have inc (i : ℕ) (hi : N ≤ i) : ‖u i‖ ≤ ‖u (i+1)‖ := by
    have he : u (i+1) = q • u i := by
      unfold u
      rw [pow_succ',mul_smul,smul_comm m q]
    rw [he,exactNorm96 _ _ (hN i hi)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (show 1 ≤ q by omega))
  have lo : ∀ i, N ≤ i → ‖u N‖ ≤ ‖u i‖ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (inc j hj)
  exact (norm_pos_iff.mpr (ne N)).not_ge
    (ge_of_tendsto hlim ((eventually_ge_atTop N).mono lo))
end Knuth

namespace Knuth
open Filter Topology Set Real
theorem cube_rule {t d : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (irr : Irrational (log 2 * d * (2:ℝ)^t))
    (pattern : ∀ s : Finset ℕ, ∀ᶠ n in atTop,
      ((t+((2:ℝ)^j n)⁻¹*(d * ∑ i ∈ s, (q:ℝ)^i) : ℝ):T) ∈ K) :
    K = univ := by
  obtain ⟨p,hp⟩ := tangent_copy t j hj
  apply geometric p q hq _ irr
  intro s
  have h := hp _ (pattern s)
  have he : log 2 * (d * ∑ i ∈ s, (q:ℝ)^i) * (2:ℝ)^t =
      ∑ i ∈ s, (q^i:ℕ) • (log 2*d*(2:ℝ)^t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul,Nat.cast_pow]
    ring
  rw [he] at h
  let f : ℝ →+ T := QuotientAddGroup.mk' _
  change p + f (∑ i ∈ s, (q^i:ℕ) • (log 2 * d * (2:ℝ)^t)) ∈ K at h
  rw [map_sum] at h
  simp only [map_nsmul] at h
  exact h
end Knuth

namespace Knuth
open Filter Topology Set Real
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


/-- Every finite subset of the binary digits at positions m,2m,... can be toggled. -/
theorem free_digits (t : ℝ) (m : ℕ) (hm : 0 < m)
    (h : ∀ n : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
      ((t + ((2:ℝ)^(m*n))⁻¹ * ∑ i ∈ s, ((2^m:ℕ):ℝ)^i : ℝ):T) ∈ K) :
    K = univ := by
  let q : ℕ := 2^m
  have hq : 2 ≤ q := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<2) hm)
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have red (a : ℝ) (hi : Irrational (log 2 * 1 * (2:ℝ)^a))
      (hc : ∀ n : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
        ((a+((2:ℝ)^(m*(n+1)))⁻¹*∑ i ∈ s, (q:ℝ)^i:ℝ):T) ∈ K) : K = univ := by
    apply cube_rule hq (fun n => m*(n+1)) (ht.comp
      (show Tendsto (fun n : ℕ => n+1) atTop atTop from tendsto_atTop_mono (f:=id)
        (fun n => Nat.le_succ n) tendsto_id)) hi
    intro s
    filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
    rw [one_mul]
    exact hc n s fun i hi => lt_of_le_of_lt (Finset.le_sup (f:=id) hi) hn
  by_cases ir : Irrational (log 2 * 1 * (2:ℝ)^t)
  · exact red t ir fun n s hs => h (n+1) s fun i hi => Nat.lt_succ_of_lt (hs i hi)
  obtain ⟨r,hr⟩ := (show ∃ r : ℚ, (r:ℝ) = log 2 * 1 * (2:ℝ)^t from not_not.mp ir)
  have hr0 : r ≠ 0 := Rat.cast_ne_zero.mp (show (r:ℝ) ≠ 0 by
    rw [hr]
    exact ne_of_gt (mul_pos (mul_pos (Real.log_pos (by norm_num)) one_pos) (by positivity)))
  have ir' : Irrational (log 2 * 1 * (2:ℝ)^(t + 1/(q:ℝ))) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),← mul_assoc,← hr]
    have hr' := irrationalPow96 (m:=1) (n:=q) (by decide) hq
    rw [Nat.cast_one] at hr'
    exact hr'.ratCast_mul hr0
  apply red _ ir'
  intro n s hs
  have hn : n ∉ s := fun hns => (hs n hns).false
  have hh := h (n+1) (insert n s) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · omega
    · exact Nat.lt_succ_of_lt (hs i h'))
  rw [Finset.sum_insert hn] at hh
  convert hh using 2
  unfold q
  simp only [pow_mul, Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp
  ring
end Knuth

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R2.H2 := by
  exact Knuth.free_digits

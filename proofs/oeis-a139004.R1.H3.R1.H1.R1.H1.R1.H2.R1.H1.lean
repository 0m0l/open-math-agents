import OMAReductions.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
For every period h, we apply the maximal family construction to the base
b = 2^h. Starting with a minimal closed invariant subset makes the resulting
exclusion hold simultaneously at every period. The compactness and transport
arguments adapt the earlier core proof by Codex d6d80914.
-/
namespace Periodic104
open Filter Topology Set Real
noncomputable section
abbrev T := AddCircle (1 : ℝ)
def Stable (K : Set T) (b : ℕ) : Prop :=
  ∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
    Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ K) → Tendsto j atTop atTop →
    Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ K

variable {b : ℕ} {K : Set T}

lemma cont_cast : Continuous (fun t : ℝ => (t : T)) := AddCircle.continuous_mk' _
lemma scale_cast (j : ℕ) (t : ℝ) :
    (((b:ℝ)^j * (2:ℝ)^t : ℝ) : T) = (b^j:ℕ) • (((2:ℝ)^t:ℝ) : T) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  push_cast
  rfl

private lemma scaled97 (hb : 1 < (b:ℝ)) (p : T) (hp : p ≠ 0) :
    ∃ (m : ℕ) (d : ℝ), 1/(b:ℝ) ≤ |d| ∧ |d| ≤ 1 ∧ |d| = (b:ℝ)^m * ‖p‖ ∧
      ∀ h : ℕ, h ≤ m → ((d / (b:ℝ)^h : ℝ) : T) = (b^(m-h):ℕ) • p := by
  have hb0 : 0 < (b:ℝ) := lt_trans zero_lt_one hb
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  let y := x - (round x : ℝ)
  have he : (↑y : T) = ↑x := by
    have hi : (↑(↑(round x) : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
    rw [show y = x - (round x : ℝ) from rfl, AddCircle.coe_sub, hi, sub_zero]
  have hy : ‖(↑x : T)‖ = |y| := by simp [AddCircle.norm_eq, y]
  have hpos : 0 < |y| := hy ▸ norm_pos_iff.mpr hp
  have hle : |y| ≤ 1 := by
    rw [← hy]
    exact (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero).trans (by norm_num)
  obtain ⟨m,hl,hu⟩ := exists_nat_pow_near ((one_le_div hpos).mpr hle)
    hb
  have h1 := (le_div_iff₀ hpos).mp hl
  have h2 := (div_lt_iff₀ hpos).mp hu
  rw [pow_succ] at h2
  have e : |(b:ℝ)^m * y| = b^m * |y| :=
    by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^m)]
  refine ⟨m, b^m * y, by rw [e, div_le_iff₀ hb0]; linarith, e.le.trans h1, ?_, ?_⟩
  · change |(b:ℝ)^m * y| = b^m * ‖(↑x:T)‖
    rw [hy,e]
  · intro h hh
    change ((b^m * y / b^h : ℝ) : T) = (b^(m-h):ℕ) • (↑x:T)
    rw [← he, ← AddCircle.coe_nsmul,nsmul_eq_mul]
    push_cast
    congr 1
    rw [show (b:ℝ)^m = b^(m-h)*b^h by rw [← pow_add,Nat.sub_add_cancel hh]]
    field_simp

private lemma mesh98 (hb : 1 < (b:ℝ)) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (⌊u * (b:ℝ)^n⌋₊:ℝ) / (b:ℝ)^n) atTop (𝓝 u) := by
  have hb0 : 0 < (b:ℝ) := lt_trans zero_lt_one hb
  have hz : Tendsto (fun n : ℕ => (1:ℝ) / (b:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hl := (tendsto_const_nhds (x := u)).sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    rw [le_div_iff₀ (by positivity : 0 < (b:ℝ)^n), sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.lt_floor_add_one (u*(b:ℝ)^n)]
  · intro n
    exact (div_le_iff₀ (by positivity : 0 < (b:ℝ)^n)).mpr (Nat.floor_le (by positivity))

private theorem meshFull98 (closedK : IsClosed K) (hbase : 1 < (b:ℝ)) {t a0 : ℝ} (hb : a0 ≠ 0)
    (hgrid : ∀ (n h : ℕ), (t:T) + (((n:ℝ)*a0 / (b:ℝ)^h : ℝ):T) ∈ K) : K = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  have hs : ∃ k : ℤ, 0 < (x - t + (k:ℝ))/a0 := by
    rcases lt_or_gt_of_ne hb with hn|hn
    · obtain ⟨k,hk⟩ := exists_int_lt (t-x)
      exact ⟨k,div_pos_of_neg_of_neg (by linarith) hn⟩
    · obtain ⟨k,hk⟩ := exists_int_gt (t-x)
      exact ⟨k,div_pos (by linarith) hn⟩
  obtain ⟨k,hk⟩ := hs
  have hl := (mesh98 hbase _ hk).mul_const a0
  rw [div_mul_cancel₀ _ hb] at hl
  have hu := (tendsto_const_nhds (x := (t:T))).add ((cont_cast.tendsto _).comp hl)
  have hk0 : ((k:ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  rw [AddCircle.coe_add,hk0,add_zero,AddCircle.coe_sub,add_sub_cancel] at hu
  refine closedK.mem_of_tendsto hu (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,div_mul_eq_mul_div]
  exact hgrid _ i


def Fits (K : Set T) (b : ℕ) (D : Set ℝ) (t : T) (r : ℝ) : Prop :=
  ∀ a ∈ D, ∀ j : ℤ, t + ((r * a * (b:ℝ)^j : ℝ):T) ∈ K

def witnesses (K : Set T) (b : ℕ) (D : Set ℝ) : Set (T × ℝ) :=
  {w | w.2 ∈ Icc (1:ℝ) b ∧ Fits K b D w.1 w.2}

lemma shrink {D E : Set ℝ} (h : D ⊆ E) : witnesses K b E ⊆ witnesses K b D :=
  fun _ hw => ⟨hw.1, fun a ha => hw.2 a (h ha)⟩

lemma compactW (closedK : IsClosed K) (b : ℕ) (D : Set ℝ) : IsCompact (witnesses K b D) := by
  have he : witnesses K b D = (univ ×ˢ Icc (1:ℝ) b) ∩
      ⋂ a ∈ D, ⋂ j : ℤ, {w : T × ℝ | w.1 + ((w.2 * a * (b:ℝ)^j : ℝ) : T) ∈ K} := by
    ext w
    simp [witnesses,Fits]
  rw [he]
  refine (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun j => ?_)
  exact closedK.preimage (continuous_fst.add
    (cont_cast.comp ((continuous_snd.mul continuous_const).mul continuous_const)))

lemma normalizeW (hb : 1 < (b:ℝ)) {D : Set ℝ} {t : T} {r : ℝ} (hr : 0 < r) (h : Fits K b D t r) :
    ∃ s, (t,s) ∈ witnesses K b D := by
  have hb0 : 0 < (b:ℝ) := lt_trans zero_lt_one hb
  obtain ⟨j,hl,hu⟩ := exists_mem_Ico_zpow hr hb
  rw [zpow_add₀ (by positivity : (b:ℝ) ≠ 0), zpow_one, mul_comm] at hu
  refine ⟨r / b^j, ⟨(one_le_div (by positivity)).mpr hl,
    (div_le_iff₀ (by positivity)).mpr hu.le⟩, ?_⟩
  intro a ha i
  have hh := h a ha (i-j)
  rw [zpow_sub₀ (by positivity : (b:ℝ) ≠ 0)] at hh
  convert hh using 1
  dsimp
  ring_nf

lemma maximalW (closedK : IsClosed K) (hb : 1 < (b:ℝ)) (hk : K.Nonempty) :
    ∃ D : Set ℝ, (0:ℝ) ∈ D ∧ (witnesses K b D).Nonempty ∧
      ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D := by
  let S := {D : Set ℝ | (witnesses K b D).Nonempty}
  have h0 : {(0:ℝ)} ∈ S := by
    obtain ⟨t,ht⟩ := hk
    refine ⟨(t,1),⟨le_rfl,hb.le⟩,?_⟩
    rintro a rfl j
    simpa using ht
  have H (c : Set (Set ℝ)) (hc : c ⊆ S) (hchain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    let : Nonempty c := hne.to_subtype
    let W := fun d : c => witnesses K b d.val
    have Hdir : Directed (· ⊇ ·) W := by
      intro i j
      obtain ⟨e,he,hi,hj⟩ := hchain.directedOn i.val i.property j.val j.property
      exact ⟨⟨e,he⟩,shrink hi,shrink hj⟩
    obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      W Hdir (fun d => hc d.property) (fun d => compactW closedK b d.val)
        (fun d => (compactW closedK b d.val).isClosed)
    obtain ⟨d,hd⟩ := hne
    refine ⟨⋃₀ c, ⟨w,(mem_iInter.mp hw ⟨d,hd⟩).1,?_⟩,fun e he => subset_sUnion_of_mem he⟩
    intro a ha
    obtain ⟨e,he,h⟩ := mem_sUnion.mp ha
    exact (mem_iInter.mp hw ⟨e,he⟩).2 a h
  obtain ⟨D,hD,hmax⟩ := zorn_subset_nonempty S H _ h0
  exact ⟨D,hD (mem_singleton _),hmax.1,fun _ h he => hmax.2 he h⟩

lemma transport (hbase : 1 < (b:ℝ)) (hmagn : Stable K b) {D : Set ℝ} {x r : ℕ → ℝ} {t s : ℝ} {j : ℕ → ℕ} {z : T}
    (hx : Tendsto x atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s))
    (h : ∀ i, ((x i:T),r i) ∈ witnesses K b D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    Fits K b D ((t:T)+z) (s * ((2:ℝ)^t * log 2)) := by
  have hbpos : 0 < (b:ℝ) := lt_trans zero_lt_one hbase
  intro a ha m
  by_cases h0 : a = 0
  · have hm (i : ℕ) : (x i:T) ∈ K := by simpa [h0] using (h i).2 a ha 0
    simpa [h0] using hmagn _ _ _ _ hx hm hj hz
  let coeff := fun i => r i * a * (b:ℝ)^m
  have hb : Tendsto coeff atTop (𝓝 (s * a * (b:ℝ)^m)) :=
    (hr.mul_const a).mul_const _
  have hb0 (i : ℕ) : coeff i ≠ 0 := by
    have hh : 1 ≤ r i := (h i).1.1
    exact mul_ne_zero (mul_ne_zero (by linarith) h0) (by positivity)
  let v := fun i => coeff i / (b:ℝ)^j i
  have hv : Tendsto v atTop (𝓝 0) :=
    hb.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt hbase).comp hj)
  have hv' : Tendsto v atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun i => div_ne_zero (hb0 i) (by positivity)⟩
  have ht : Tendsto (fun i => x i + v i) atTop (𝓝 t) := by
    simpa only [add_zero] using hx.add hv
  rw [add_assoc]
  refine hmagn _ _ _ _ ht (fun i => ?_) hj ?_
  · have hi := (h i).2 a ha (m-(j i:ℤ))
    rw [zpow_sub₀ hbpos.ne',zpow_natCast] at hi
    rw [AddCircle.coe_add]
    simpa only [v,coeff,div_eq_mul_inv,mul_assoc] using hi
  · have hd : HasDerivAt (fun y : ℝ => (2:ℝ)^y) (log 2) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (by norm_num : (0:ℝ)<2)
    have hpow : Tendsto (fun i => (2:ℝ)^x i) atTop (𝓝 ((2:ℝ)^t)) :=
      (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).continuousAt.tendsto.comp hx
    have hlim := (hb.mul hpow).mul ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hv')
    have hl : Tendsto (fun i => (b:ℝ)^j i * ((2:ℝ)^(x i+v i) - (2:ℝ)^x i)) atTop
        (𝓝 (s * ((2:ℝ)^t * log 2) * a * (b:ℝ)^m)) := by
      rw [show s * ((2:ℝ)^t * log 2) * a * (b:ℝ)^m = s*a*(b:ℝ)^m * 2^t * log 2 by ring]
      apply hlim.congr
      intro i
      simp only [Function.comp_apply,smul_eq_mul,zero_add,Real.rpow_zero,v,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have := hb0 i
      field_simp
    exact (hz.add ((cont_cast.tendsto _).comp hl)).congr fun i => by
      simp only [Function.comp_apply,← AddCircle.coe_add,mul_sub]
      ring_nf

def core (K : Set T) (b : ℕ) (D : Set ℝ) : Set T := Prod.fst '' witnesses K b D

lemma chooseScale {D : Set ℝ} {x : ℕ → ℝ} (h : ∀ i, (x i:T) ∈ core K b D) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (s : ℝ), StrictMono φ ∧ 0 < s ∧
      Tendsto r atTop (𝓝 s) ∧ ∀ i, ((x (φ i):T),r i) ∈ witnesses K b D := by
  have hm (i : ℕ) : ∃ r : ℝ, ((x i:T),r) ∈ witnesses K b D := by
    obtain ⟨⟨t,r⟩,hw,he⟩ := h i
    change t = _ at he
    exact ⟨r,he ▸ hw⟩
  choose r hr using hm
  obtain ⟨s,hs,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x:=r) (fun i => show r i ∈ Icc (1:ℝ) b from (hr i).1)
  exact ⟨φ,r ∘ φ,s,hφ,lt_of_lt_of_le zero_lt_one hs.1,hlim,fun i => hr (φ i)⟩

lemma core_mag (hbase : 1 < (b:ℝ)) (hmagn : Stable K b) {D : Set ℝ} {x : ℕ → ℝ} {t : ℝ} {j : ℕ → ℕ} {z : T}
    (hx : Tendsto x atTop (𝓝 t)) (h : ∀ i, (x i:T) ∈ core K b D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    (t:T)+z ∈ core K b D := by
  obtain ⟨φ,r,s,hφ,hs,hr,hw⟩ := chooseScale h
  have hfit := transport hbase hmagn (hx.comp hφ.tendsto_atTop) hr hw (hj.comp hφ.tendsto_atTop)
    (z:=z) (hz.comp hφ.tendsto_atTop)
  obtain ⟨u,hu⟩ := normalizeW hbase
    (mul_pos hs (mul_pos (by positivity) (Real.log_pos (by norm_num)))) hfit
  exact ⟨(_,u),hu,rfl⟩

lemma full_of_shift (closedK : IsClosed K) (hbase : 1 < (b:ℝ)) {D : Set ℝ} (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D)
    {t : T} {r u : ℝ} (hr : 0 < r) (hb : u ≠ 0)
    (h : Fits K b D t r)
    (hs : ∀ j : ℤ, Fits K b D (t + ((u * (b:ℝ)^j : ℝ) : T)) r) :
    K = univ := by
  let E := D ∪ (fun a => a + u/r) '' D
  have he : Fits K b E t r := by
    rintro a (ha|⟨a,ha,rfl⟩) j
    · exact h a ha j
    · have hpos : 0 < (b:ℝ) := lt_trans zero_lt_one hbase
      have eq : r * (a+u/r) * (b:ℝ)^j = u * (b:ℝ)^j + r*a*(b:ℝ)^j := by field_simp; ring
      rw [eq, AddCircle.coe_add, ← add_assoc]
      exact hs j a ha j
  obtain ⟨s,hws⟩ := normalizeW hbase hr he
  have H := hm E subset_union_left ⟨_,hws⟩
  have step (n : ℕ) : (n : ℝ) * (u/r) ∈ D := by
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact H (Or.inr ⟨_,ih,rfl⟩)
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  apply meshFull98 closedK hbase (t:=t) hb
  intro n j
  have hv := h _ (step n) (-(j:ℤ))
  rw [zpow_neg,zpow_natCast,show r * (↑n * (u / r)) = ↑n * u by field_simp,
    ← div_eq_mul_inv] at hv
  exact hv

lemma exits (hb : 1 < (b:ℝ)) {p : ℕ → T} (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ i, p i ≠ 0) :
    ∃ (φ : ℕ → ℕ) (u : ℝ), StrictMono φ ∧ u ≠ 0 ∧ ∀ j : ℤ,
      ∃ k : ℕ → ℕ, Tendsto (fun i => (b^(k i):ℕ) • p (φ i)) atTop
        (𝓝 ((u * (b:ℝ)^j : ℝ):T)) := by
  have hb0 : 0 < (b:ℝ) := lt_trans zero_lt_one hb
  choose m d hl hu he hw using fun i => scaled97 hb (p i) (hn i)
  have hd (i : ℕ) : d i ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (hu i)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hd
  have ha0 : (1:ℝ)/b ≤ |a| := le_of_tendsto_of_tendsto
    tendsto_const_nhds ha.abs (Eventually.of_forall fun i => hl (φ i))
  refine ⟨φ,a,hφ,abs_pos.mp (lt_of_lt_of_le (by positivity) ha0), fun j => ?_⟩
  let h := (-j).toNat
  let n := j.toNat
  have hm : ∀ᶠ i in atTop, h ≤ m i := by
    have hz := hp.norm.const_mul ((b:ℝ)^h)
    rw [norm_zero, mul_zero] at hz
    filter_upwards [hz.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / (b:ℝ)))] with i hi
    by_contra! hlt
    have hg := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb.le hlt.le) (norm_nonneg (p i))
    exact hi.not_ge ((hl i).trans ((he i).le.trans hg))
  refine ⟨fun i => n + (m (φ i) - h), ?_⟩
  apply ((cont_cast.tendsto _).comp (ha.mul_const ((b:ℝ)^j))).congr'
  filter_upwards [hφ.tendsto_atTop.eventually hm] with i hi
  simp only [Function.comp_apply,pow_add,mul_smul,← hw _ _ hi,← AddCircle.coe_nsmul,nsmul_eq_mul]
  push_cast
  congr 1
  rw [show j = (n:ℤ) - h by dsimp [n,h]; omega,zpow_sub₀ hb0.ne',
    zpow_natCast,zpow_natCast]
  ring

lemma core_sub {D : Set ℝ} (hd : 0 ∈ D) : core K b D ⊆ K := by
  rintro _ ⟨w,hw,rfl⟩
  simpa using hw.2 0 hd 0

lemma hit {D : Set ℝ} (closedK : IsClosed K) (hproper : K ≠ univ)
    (hbase : 1 < (b:ℝ)) (hmagn : Stable K b)
    (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses K b E).Nonempty → E ⊆ D)
    {x : ℕ → ℝ} {t : ℝ} {j : ℕ → ℕ} {z : T} (hp : b • z = z)
    (hx : Tendsto x atTop (𝓝 t)) (hw : ∀ i, (x i:T) ∈ core K b D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    ∃ i, (((b:ℝ)^j i * (2:ℝ)^x i : ℝ):T) = z := by
  by_contra! hne
  obtain ⟨φ,r,s,hφ,hs,hr,hw'⟩ := chooseScale hw
  have ht := hx.comp hφ.tendsto_atTop
  have hk := hj.comp hφ.tendsto_atTop
  let p := fun i => (((b:ℝ)^j (φ i) * (2:ℝ)^x (φ i) : ℝ):T)
  have hc : Tendsto p atTop (𝓝 z) := hz.comp hφ.tendsto_atTop
  have hdiff : Tendsto (fun i => p i - z) atTop (𝓝 0) := by
    simpa using hc.sub_const z
  obtain ⟨ψ,u,hψ,hu,hex⟩ := exits hbase hdiff (fun i => sub_ne_zero.mpr (hne (φ i)))
  have ht0 := transport hbase hmagn ht hr hw' hk (z:=z) hc
  apply hproper
  refine full_of_shift closedK hbase hd hm (mul_pos hs (mul_pos (by positivity)
    (Real.log_pos (by norm_num)))) hu ht0 ?_
  intro m
  obtain ⟨k,hk'⟩ := hex m
  have hg : Tendsto (fun i => k i + j (φ (ψ i))) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left _ (k i)) (hk.comp hψ.tendsto_atTop)
  have hper (n : ℕ) : (b^n) • z = z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,hp,ih]
  rw [add_assoc]
  refine transport hbase hmagn (ht.comp hψ.tendsto_atTop) (hr.comp hψ.tendsto_atTop)
    (fun i => hw' (ψ i)) hg ?_
  apply (hk'.const_add z).congr
  intro i
  simp only [p,Function.comp_apply,scale_cast,smul_sub,hper]
  rw [pow_add,mul_smul]
  abel

def Regular (A : Set T) := A.Nonempty ∧ IsClosed A ∧ Stable A 2

lemma minimal (hk : Regular K) :
    ∃ A, A ⊆ K ∧ Regular A ∧ ∀ B, B ⊆ A → Regular B → A ⊆ B := by
  let S := {A : Set T | Regular A}
  have HH (c : Set (Set T)) (hc : c ⊆ S) (hchain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    let : Nonempty c := hne.to_subtype
    let W := fun d : c => d.val
    have Hdir : Directed (· ⊇ ·) W := by
      intro i j
      rcases hchain.total i.property j.property with h|h
      · exact ⟨i,Subset.rfl,h⟩
      · exact ⟨j,h,Subset.rfl⟩
    have hreg : ∀ d : c, Regular (W d) := fun d => hc d.property
    have hn := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      W Hdir (fun d => (hreg d).1) (fun d => (hreg d).2.1.isCompact)
        (fun d => (hreg d).2.1)
    refine ⟨⋂ d, W d, ⟨hn,isClosed_iInter fun d => (hreg d).2.1,?_⟩,
      fun a ha => iInter_subset W ⟨a,ha⟩⟩
    intro x t j z hx hw hj hz
    exact mem_iInter.mpr fun d => (hreg d).2.2 x t j z hx
      (fun i => mem_iInter.mp (hw i) d) hj hz
  obtain ⟨A,hA,hmin⟩ := zorn_superset_nonempty S HH K hk
  exact ⟨A,hA,hmin.1,fun _ hsub hh => hmin.2 hh hsub⟩

lemma stable_pow (hk : Stable K 2) {h : ℕ} (hh : 0 < h) : Stable K (2 ^ h) := by
  intro x t j z hx hw hj hz
  have hlim : Tendsto (fun i => h * j i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hh) hj
  apply hk _ _ _ _ hx hw hlim
  simpa only [Nat.cast_pow,pow_mul] using hz

lemma liftSeq {h : ℕ} (hh : 0 < h) {x : ℕ → ℝ} {j : ℕ → ℕ} {t : ℝ}
    (hx : Tendsto x atTop (𝓝 t)) (hw : ∀ i, (x i:T) ∈ K) (hj : Tendsto j atTop atTop) :
    ∃ (y : ℕ → ℝ) (u : ℝ) (k φ : ℕ → ℕ), Tendsto y atTop (𝓝 u) ∧ (u:T) = (t:T) ∧
       (∀ i, (y i:T) ∈ K) ∧ Tendsto k atTop atTop ∧ Tendsto φ atTop atTop ∧
       ∀ i, ((((2:ℕ)^h:ℕ):ℝ)^k i * (2:ℝ)^y i : ℝ) =
         ((2:ℝ)^j (φ i) * (2:ℝ)^x (φ i) : ℝ) := by
  let f : ℕ → Fin h := fun i => ⟨j i % h,Nat.mod_lt _ hh⟩
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber f
  have hainf : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  choose φ hmem hgt using hainf.exists_gt
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => (hgt i).le) tendsto_id
  have he (i : ℕ) : j (φ i) % h = a.val := congrArg Fin.val (show f (φ i) = a from hmem i)
  have ha0 : ((a.val:ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨a.val,by simp⟩
  have hj' : Tendsto (fun i => j (φ i) / h) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(hj.comp hφ).eventually (eventually_ge_atTop (n*h))] with i hi
    exact (Nat.le_div_iff_mul_le hh).mpr hi
  refine ⟨_,_,_,_,(hx.comp hφ).add_const (a.val:ℝ),?_,?_,hj',hφ,?_⟩
  · rw [AddCircle.coe_add,ha0,add_zero]
  · intro i
    simpa only [Function.comp_apply,AddCircle.coe_add,ha0,add_zero] using hw (φ i)
  intro i
  have hd : h * (j (φ i) / h) + a.val = j (φ i) := by rw [← he i,add_comm,Nat.mod_add_div]
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]
  rw [← mul_assoc, mul_right_comm, ← pow_add, hd]

lemma stable_two {h : ℕ} (hh : 0 < h) (hk : Stable K (2 ^ h)) : Stable K 2 := by
  intro x t j z hx hw hj hz
  obtain ⟨y,u,k,φ,hy,hu,ha,hk',hφ,he⟩ := liftSeq hh hx hw hj
  rw [← hu]
  refine hk _ _ _ _ hy ha hk' ?_
  apply (hz.comp hφ).congr
  intro i
  simp only [Function.comp_apply,he,Nat.cast_ofNat]

def Separated (A : Set T) :=
  ∀ (h : ℕ), 0 < h → ∀ z : T, (2^h : ℕ) • z = z →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ k : ℕ, N ≤ k →
      (((2:ℝ)^k * (2:ℝ)^t : ℝ):T) = z ∨ ε ≤ ‖(((2:ℝ)^k * (2:ℝ)^t : ℝ):T) - z‖

theorem extract (hk : Regular K) (hproper : K ≠ univ) :
    ∃ A, A ⊆ K ∧ Regular A ∧ (∀ B, B ⊆ A → Regular B → A ⊆ B) ∧ Separated A := by
  obtain ⟨A,hsub,ha,hmin⟩ := minimal hk
  refine ⟨A,hsub,ha,hmin,?_⟩
  intro h hh z hp
  have hb : 1 < (((2:ℕ)^h:ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (by decide : (1:ℕ)<2) hh.ne'
  have hmag := stable_pow ha.2.2 hh
  obtain ⟨D,hd,hw,hm⟩ := maximalW ha.2.1 hb ha.1
  have hall : A ⊆ core A (2^h) D :=
    hmin _ (core_sub hd) ⟨hw.image _,((compactW ha.2.1 _ D).image continuous_fst).isClosed,
      stable_two hh (fun _ _ _ _ hx hu hj hz => core_mag hb hmag hx hu hj hz)⟩
  have hne : A ≠ univ := fun he => hproper (eq_univ_of_univ_subset (he ▸ hsub))
  by_contra! hbad
  choose x hx ha' j hj hn hd' using fun i : ℕ => hbad (1/((i:ℝ)+1)) (by positivity) i
  obtain ⟨t,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  have hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hd' i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨y,u,k,φ,hy,_,hw',hk',hφ,he⟩ := liftSeq hh ht (fun i => hall (ha' (ψ i)))
    ((tendsto_atTop_mono hj tendsto_id).comp hψ.tendsto_atTop)
  have heq : ∃ i, (((((2:ℕ)^h:ℕ):ℝ)^k i * (2:ℝ)^y i : ℝ):T) = z := by
    refine hit ha.2.1 hne hb hmag hd hm hp hy hw' hk' ?_
    apply ((hz.comp hψ.tendsto_atTop).comp hφ).congr
    intro i
    rw [he]
    rfl
  obtain ⟨i,hi⟩ := heq
  rw [he] at hi
  exact hn (ψ (φ i)) hi

end
end Periodic104

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact fun _ h hne => Periodic104.extract h hne

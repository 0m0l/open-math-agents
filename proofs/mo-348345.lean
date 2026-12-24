import OMAStatements.S_mo_348345
import Mathlib

open Filter Topology Set OMA.S_mo_348345
open scoped Pointwise

namespace CubeAC
noncomputable section

abbrev Q := HilbertCube
abbrev G := Q ≃ₜ Q
abbrev M := C(Q, Q)

-- Mathlib's capped geometric sum has convex segments of endpoint diameter.
local instance cubeMetric : MetricSpace Q := PiCountable.metricSpace
local instance groupTopology : TopologicalSpace G := compactOpenHomeo

def fw (g : G) : M := g

lemma emb : IsEmbedding fw :=
  ⟨⟨rfl⟩, fun _ _ h => Homeomorph.ext fun x => DFunLike.congr_fun h x⟩

lemma cfw : Continuous fw := emb.continuous

local instance topGroup : IsTopologicalGroup G where
  continuous_mul := emb.continuous_iff.mpr
    ((cfw.comp continuous_fst).compCM (cfw.comp continuous_snd))
  continuous_inv := by
    apply emb.continuous_iff.mpr
    apply ContinuousMap.continuous_compactOpen.mpr
    intro K hK U hU
    have e : {g : G | MapsTo (fw g⁻¹) K U} =
        fw ⁻¹' {f : M | MapsTo f Uᶜ Kᶜ} := by
      ext g
      change MapsTo g.symm K U ↔ MapsTo g Uᶜ Kᶜ
      constructor
      · intro h x hx hk
        exact hx (by simpa using h hk)
      · intro h x hx
        by_contra hu
        exact h hu (by simpa)
    rw [show {x : G | MapsTo ((fw ∘ Inv.inv) x) K U} = _ from e]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hU.isClosed_compl.isCompact
      hK.isClosed.isOpen_compl).preimage cfw

def both (g : G) := (fw g, fw g⁻¹)

lemma bothEmb : IsEmbedding both :=
  IsEmbedding.of_comp (cfw.prodMk (cfw.comp continuous_inv)) continuous_fst emb

lemma bothClosed : IsClosed (range both) := by
  have e : range both = {p : M × M | p.1.comp p.2 = ContinuousMap.id Q} ∩
      {p : M × M | p.2.comp p.1 = ContinuousMap.id Q} := by
    ext p
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨ContinuousMap.ext g.apply_symm_apply, ContinuousMap.ext g.symm_apply_apply⟩
    · rintro ⟨h, k⟩
      exact ⟨{ toFun := p.1
               invFun := p.2
               left_inv := fun x => DFunLike.congr_fun k x
               right_inv := fun x => DFunLike.congr_fun h x
               continuous_toFun := p.1.continuous
               continuous_invFun := p.2.continuous }, rfl⟩
  rw [e]
  exact (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

local instance groupMetric : MetricSpace G := bothEmb.comapMetricSpace both
local instance groupComplete : CompleteSpace G := by
  rw [completeSpace_iff_isComplete_range bothEmb.to_isometry.isUniformInducing]
  exact bothClosed.isComplete

lemma dle {f g : G} {r : ℝ} : dist f g ≤ r ↔
    (∀ x, dist (f x) (g x) ≤ r) ∧ (∀ x, dist (f.symm x) (g.symm x) ≤ r) := by
  change max (dist (fw f) (fw g)) (dist (fw f⁻¹) (fw g⁻¹)) ≤ r ↔ _
  rw [max_le_iff, ContinuousMap.dist_le_iff_of_nonempty, ContinuousMap.dist_le_iff_of_nonempty]
  rfl

lemma size_le {f : G} {r : ℝ} : dist f 1 ≤ r ↔ ∀ x, dist (f x) x ≤ r := by
  rw [dle]
  refine ⟨And.left, fun h => ⟨h, fun x => ?_⟩⟩
  change dist (f.symm x) x ≤ r
  rw [dist_comm]
  simpa using h (f.symm x)

lemma move_le (f : G) (x : Q) : dist (f x) x ≤ dist f 1 :=
  size_le.mp le_rfl x

def Supp (s : Set Q) (g : G) := ∀ ⦃x⦄, x ∉ s → g x = x

variable {s t : Set Q} {g h : G}

lemma Supp.mono (hg : Supp s g) (hst : s ⊆ t) : Supp t g :=
  fun _ hx => hg (mt (@hst _) hx)

lemma Supp.inv (hg : Supp s g) : Supp s g⁻¹ :=
  fun _ hx => g.symm_apply_eq.mpr (hg hx).symm

lemma Supp.mul (hg : Supp s g) (hh : Supp s h) : Supp s (g * h) := by
  intro x hx
  rw [Homeomorph.mul_apply, hh hx, hg hx]

lemma Supp.maps (hg : Supp s g) : MapsTo g s s := by
  intro x hx
  by_contra hn
  have e : g x = x := g.injective (hg hn)
  exact hn (e.symm ▸ hx)

lemma eq_inv {a b : G} (hb : Supp s b) (he : EqOn a b s) : EqOn (a⁻¹ : G) (b⁻¹ : G) s := by
  intro x hx
  apply a.symm_apply_eq.mpr
  rw [he (hb.inv.maps hx)]
  exact (b.apply_symm_apply x).symm

def Separated (u : ℕ → Set Q) := ∀ ⦃i j x⦄, x ∈ u i → x ∈ u j → i = j

lemma glue {u : ℕ → Set Q} (hd : Separated u) (a : ℕ → G)
    (ha : ∀ i, Supp (u i) (a i)) (ht : Tendsto a atTop (𝓝 1)) :
    ∃ F : G, Supp (⋃ i, u i) F ∧ ∀ i, EqOn F (a i) (u i) := by
  classical
  let f : Q → Q := fun x => if h : ∃ i, x ∈ u i then a h.choose x else x
  have onU (i) {x} (hx : x ∈ u i) : f x = a i x := by
    have hy : ∃ j, x ∈ u j := ⟨i, hx⟩
    simp only [f, dif_pos hy, hd hy.choose_spec hx]
  have offU {x} (hx : ¬∃ i, x ∈ u i) : f x = x := dif_neg hx
  have left (x y : Q) (e : f x = y) (i) (hy : y ∈ u i) : x = (a i).symm y := by
    subst y
    by_cases hx : ∃ j, x ∈ u j
    · obtain ⟨j,hj⟩ := hx
      rw [onU j hj] at hy ⊢
      rw [hd hy ((ha j).maps hj), Homeomorph.symm_apply_apply]
    · rw [offU hx] at hy
      exact (hx ⟨i,hy⟩).elim
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      by_cases h : ∃ i, f y ∈ u i
      · obtain ⟨i, hi⟩ := h
        exact (left x _ e i hi).trans (left y _ rfl i hi).symm
      have fix (z : Q) (hz : f z = f y) : f z = z := by
        apply offU
        rintro ⟨i,hi⟩
        apply h
        refine ⟨i, ?_⟩
        rw [← hz, onU i hi]
        exact (ha i).maps hi
      exact (fix x e).symm.trans (e.trans (fix y rfl))
    · intro y
      by_cases h : ∃ i, y ∈ u i
      · obtain ⟨i,hi⟩ := h
        exact ⟨(a i).symm y, (onU i ((ha i).inv.maps hi)).trans ((a i).apply_symm_apply y)⟩
      exact ⟨y, offU h⟩
  let b : ℕ → G := Nat.rec (motive := fun _ => G) 1 (fun i p => a i * p)
  have spec (n : ℕ) (x : Q) :
      b n x = if ∃ i < n, x ∈ u i then f x else x := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      change a n (b n x) = _
      rw [ih]
      by_cases h : ∃ i < n, x ∈ u i
      · obtain ⟨i, hi, hx⟩ := h
        rw [if_pos ⟨i, hi, hx⟩, if_pos ⟨i, Nat.lt_succ_of_lt hi, hx⟩, onU i hx]
        exact ha n (fun hn => hi.ne (hd ((ha i).maps hx) hn))
      rw [if_neg h]
      split
      · next he =>
          obtain ⟨i, hi, hx⟩ := he
          have e : i = n := by
            by_contra hn
            exact h ⟨i, by omega, hx⟩
          subst i
          exact (onU n hx).symm
      · next he => exact ha n (fun hn => he ⟨n, Nat.lt_succ_self _, hn⟩)
  have lim : TendstoUniformly (fun n => ⇑(b n)) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [spec]
    split
    · simpa using hε
    · next he =>
        by_cases h : ∃ i, x ∈ u i
        · obtain ⟨i,hi⟩ := h
          rw [onU i hi]
          exact (move_le _ _).trans_lt (hN i (hn.trans (le_of_not_gt fun h => he ⟨i,h,hi⟩)))
        simpa [offU h] using hε
  have hc : Continuous (Equiv.ofBijective f bij) :=
    lim.continuous (Eventually.of_forall fun n => (b n).continuous).frequently
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ hx => offU (mt mem_iUnion.mpr hx),
    fun i _ hx => onU i hx⟩

-- A colour class has all its left quotients in A. For a syndetic W use A = W².
structure Colours (A : Set G) where
  c : G → ℕ
  same : ∀ {g h}, c g = c h → g⁻¹ * h ∈ A

variable {A : Set G}

lemma Colours.large (C : Colours A) : closure A ∈ 𝓝 (1 : G) := by
  let D (i : ℕ) := {g | C.c g = i}
  obtain ⟨i, x, hx⟩ : ∃ i, (interior (closure (D i))).Nonempty := by
    apply nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure)
    exact eq_univ_iff_forall.mpr fun g => mem_iUnion.mpr ⟨C.c g, subset_closure rfl⟩
  obtain ⟨y, hy, hD⟩ := mem_closure_iff.mp (interior_subset hx) _
    isOpen_interior hx
  have hh : (fun g : G => y * g) ⁻¹' closure (D i) ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hy)
  refine mem_of_superset hh fun g hg => ?_
  have hsub : D i ⊆ (fun z => y⁻¹ * z) ⁻¹' closure A :=
    fun z hz => subset_closure (C.same ((show C.c y = i from hD).trans (show C.c z = i from hz).symm))
  have hmem := closure_minimal hsub (isClosed_closure.preimage (continuous_const.mul
    continuous_id)) (show y * g ∈ closure (D i) from hg)
  simpa only [mem_preimage, inv_mul_cancel_left] using hmem

def Realizes (A : Set G) (s t : Set Q) (d : ℝ) :=
  ∀ g : G, Supp s g → dist g 1 < d → ∃ a ∈ A, Supp t a ∧ EqOn a g s

lemma extract (C : Colours A) {u : ℕ → Set Q} (hd : Separated u)
    (hu : ∀ i, u i ⊆ t) : ∃ i, ∃ d > 0, Realizes A (u i) t d := by
  classical
  by_contra! bad
  unfold Realizes at bad
  push Not at bad
  choose a ha hs hf using fun i => bad i ((1/2 : ℝ)^i) (by positivity)
  let b (S : Set ℕ) (i : ℕ) : G := if i ∈ S then a i else 1
  have hb (S : Set ℕ) (i : ℕ) : Supp (u i) (b S i) := by
    unfold b
    split
    · exact ha i
    · exact fun _ _ => rfl
  have ht (S : Set ℕ) : Tendsto (b S) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
      (by norm_num)
    filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
    unfold b
    split
    · exact (hs i).trans hi
    · simpa using hε
  choose F hF hres using fun S => glue hd (b S) (hb S) (ht S)
  have supp (S) : Supp t (F S) := (hF S).mono (iUnion_subset hu)
  have sub (S T : Set ℕ) (he : C.c (F S) = C.c (F T)) : S ⊆ T := by
    intro i hi
    by_contra hn
    apply hf i ((F T)⁻¹ * F S) (C.same he.symm) ((supp T).inv.mul (supp S))
    intro x hx
    have hh : F S x = a i x := by simpa [b, hi] using hres S i hx
    have hk : F T (a i x) = a i x := by
      simpa [b, hn] using hres T i ((ha i).maps hx)
    rw [Homeomorph.mul_apply, hh]
    exact (F T).symm_apply_eq.mpr hk.symm
  exact Function.cantor_injective (fun S => C.c (F S)) fun S T he =>
    Set.Subset.antisymm (sub S T he) (sub T S he.symm)

def bracket (a b : G) := a * b * (b * a)⁻¹

lemma bracket_eq {a b : G} (hg : Supp s g) (hh : Supp s h)
    (ha : EqOn a g t) (hb : EqOn b h s) (hbt : Supp t b) (hst : s ⊆ t) :
    bracket a b = bracket g h := by
  have ha' : EqOn a g s := ha.mono hst
  have hia := eq_inv hg ha'
  have hib := eq_inv hh hb
  have hia' := eq_inv (hg.mono hst) ha
  have out {x} (hx : x ∉ s) : bracket g h x = x :=
    ((hg.mul hh).mul (hh.mul hg).inv) hx
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ s
  · have h1 := hh.inv.maps hx
    have h2 := hg.inv.maps h1
    have h3 := hh.maps h2
    unfold bracket
    rw [mul_inv_rev, mul_inv_rev]
    simp only [Homeomorph.mul_apply]
    rw [hib hx, hia h1, hb h2, ha' h3]
  rw [out hx]
  by_cases ht : x ∈ t
  · have hy := hbt.inv.maps ht
    have hn : b⁻¹ x ∉ s := by
      intro hmem
      have he := hb hmem
      have hm := hh.maps hmem
      rw [← he] at hm
      exact hx (by simpa using hm)
    have e : a⁻¹ (b⁻¹ x) = b⁻¹ x := (hia' hy).trans (hg.inv hn)
    unfold bracket
    rw [mul_inv_rev]
    simp only [Homeomorph.mul_apply]
    rw [e, Homeomorph.inv_apply, Homeomorph.apply_symm_apply, ha ht, hg hx]
  · have hn : a⁻¹ x ∉ t := by
      intro hm
      have hm' := (hg.mono hst).maps hm
      rw [← ha hm] at hm'
      exact ht (by simpa using hm')
    unfold bracket
    rw [mul_inv_rev]
    simp only [Homeomorph.mul_apply]
    rw [hbt.inv ht, hbt hn, Homeomorph.inv_apply, Homeomorph.apply_symm_apply]

def CommSmall (A : Set G) (s : Set Q) (d : ℝ) :=
  ∀ g h : G, Supp s g → Supp s h → dist g 1 < d → dist h 1 < d → bracket g h ∈ A ^ 4

lemma nested {s t u : Set Q} {d e : ℝ} (sym : ∀ a ∈ A, a⁻¹ ∈ A)
    (hst : s ⊆ t) (ht : Realizes A t u d) (hs : Realizes A s t e) :
    CommSmall A s (min d e) := by
  intro g h hg hh gd he
  obtain ⟨a, ha, -, ea⟩ := ht g (hg.mono hst) (lt_min_iff.mp gd).1
  obtain ⟨b, hb, bt, eb⟩ := hs h hh (lt_min_iff.mp he).2
  rw [← bracket_eq hg hh ea eb bt hst, bracket, mul_inv_rev,
    show A ^ 4 = (A * A) * (A * A) by rw [show 4 = 2 + 2 by rfl, pow_add, pow_two]]
  exact mul_mem_mul (mul_mem_mul ha hb) (mul_mem_mul (sym _ ha) (sym _ hb))

structure Shift (v K : Set Q) (d : ℝ) where
  S : G
  supp : Supp v S
  small : dist S 1 < d
  u : ℕ → Set Q
  start : u 0 = K
  step : ∀ n x, S x ∈ u (n + 1) ↔ x ∈ u n
  inside : ∀ n, u n ⊆ v
  sep : Separated u
  shrink : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x ∈ u n, ∀ y ∈ u n, dist x y ≤ r

def SmallOn (A : Set G) (K : Set Q) :=
  ∀ᶠ g in 𝓝 (1 : G), Supp K g → g ∈ A

lemma shift_small {v K : Set Q} {d : ℝ} (B : Shift v K d) (hc : CommSmall A v d) :
    SmallOn (A ^ 4) K := by
  let a : ℕ → G → G := Nat.rec (motive := fun _ => G → G) id fun _ b g => B.S * b g * B.S⁻¹
  have step (n : ℕ) (g : G) (x : Q) :
      a (n+1) g (B.S x) = B.S (a n g x) := by
    change B.S (a n g (B.S.symm (B.S x))) = _
    rw [Homeomorph.symm_apply_apply]
  have cont (n) : Continuous (a n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact (continuous_const.mul ih).mul continuous_const
  have one (n) : a n 1 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B.S * a n 1 * B.S⁻¹ = 1
      rw [ih, mul_one, mul_inv_cancel]
  have hd := dist_nonneg.trans_lt B.small
  have h2 := half_pos hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (B.shrink _ h2)
  have front : ∀ᶠ g in 𝓝 (1 : G), ∀ n ∈ Finset.range N, dist (a n g) 1 < d / 2 := by
    rw [eventually_all_finset]
    intro n _
    have ht := (cont n).tendsto 1
    rw [one] at ht
    exact Metric.tendsto_nhds.mp ht _ h2
  filter_upwards [front] with g hg hK
  have hg0 : Supp (B.u 0) g := by rw [B.start]; exact hK
  have supp (n) : Supp (B.u n) (a n g) := by
    induction n with
    | zero => rw [B.start]; exact hK
    | succ n ih =>
      intro x hx
      obtain ⟨y,rfl⟩ := B.S.surjective x
      rw [step, ih (mt (B.step n y).mpr hx)]
  have tail (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, dist (a n g) 1 ≤ r := by
    filter_upwards [B.shrink r hr] with n hn
    apply size_le.mpr
    intro x
    by_cases hx : x ∈ B.u n
    · exact hn _ ((supp n).maps hx) x hx
    · rw [supp n hx, dist_self]
      exact hr.le
  have ht : Tendsto (fun n => a n g) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tail _ (half_pos hε)] with n hn
    exact hn.trans_lt (half_lt_self hε)
  obtain ⟨F, hF, eq⟩ := glue B.sep _ supp ht
  have bound : dist F 1 ≤ d / 2 := by
    apply size_le.mpr
    intro x
    by_cases hx : x ∈ ⋃ i, B.u i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [eq i hi]
      by_cases lt : i < N
      · exact (move_le _ _).trans (hg _ (Finset.mem_range.mpr lt)).le
      exact hN i (le_of_not_gt lt) _ ((supp i).maps hi) _ hi
    rw [hF hx, dist_self]
    exact h2.le
  have e : F * B.S = g * (B.S * F) := by
    apply Homeomorph.ext
    intro x
    simp only [Homeomorph.mul_apply]
    by_cases hx : x ∈ ⋃ i, B.u i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [eq (i+1) ((B.step i x).mpr hi), step, eq i hi]
      symm
      apply hg0
      intro hz
      exact Nat.succ_ne_zero i (B.sep ((B.step i _).mpr ((supp i).maps hi)) hz)
    rw [hF hx]
    by_cases hy : B.S x ∈ B.u 0
    · exact eq 0 hy
    have hn : B.S x ∉ ⋃ i, B.u i := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      cases i with
      | zero => exact hy hi
      | succ i => exact hx (mem_iUnion.mpr ⟨i, (B.step i x).mp hi⟩)
    rw [hF hn, hg0 hy]
  have hh := hc F B.S (hF.mono (iUnion_subset B.inside)) B.supp
    (bound.trans_lt (half_lt_self hd)) B.small
  rwa [bracket, e, mul_inv_cancel_right] at hh

def Frag (s t : Set Q) :=
  ∀ N ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 (1 : G),
    ∃ l ∈ N, ∃ r ∈ N, Supp s l ∧ Supp t r ∧ g = l * r

def Places (O : Set G) (s K : Set Q) :=
  ∃ w ∈ O, ∀ᶠ a : G in 𝓝 w, MapsTo a s K

-- Geometric input. The two strip choices precede the choice of tolerance.
def Geometry :=
  ∀ O ∈ 𝓝 (1 : G), ∃ s t, Frag s t ∧
    ∃ u : ℕ → Set Q, Separated u ∧ ∀ i, ∃ v : ℕ → Set Q, Separated v ∧
      (∀ j, v j ⊆ u i) ∧ ∀ j, ∀ d > 0, ∃ K, Nonempty (Shift (v j) K d) ∧
        Places O s K ∧ Places O t K

lemma transfer {K : Set Q} (sym : ∀ a ∈ A, a⁻¹ ∈ A)
    (h : SmallOn (A ^ 4) K) (p : Places (closure A) s K) : SmallOn (A ^ 6) s := by
  obtain ⟨w, hw, hp⟩ := p
  obtain ⟨a, ha, hA⟩ := mem_closure_iff_nhds.mp hw {a : G | MapsTo a s K} hp
  have lim : Tendsto (fun g : G => a * g * a⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using! ((continuous_const.mul continuous_id).mul
      (continuous_const (y := a⁻¹)) : Continuous (fun g : G => a * g * a⁻¹)).tendsto 1
  unfold SmallOn at *
  filter_upwards [lim.eventually h] with g hg hs
  have hi : a * g * a⁻¹ ∈ A ^ 4 := by
    apply hg
    intro x hx
    have hn : a.symm x ∉ s := fun hh => hx (by simpa using (show MapsTo a s K from ha) hh)
    simp only [Homeomorph.mul_apply, Homeomorph.inv_apply, hs hn, Homeomorph.apply_symm_apply]
  have hh := Set.mul_mem_mul (Set.mul_mem_mul (sym _ hA) hi) hA
  rw [show A ^ 6 = A * A ^ 4 * A by rw [← pow_succ' A 4, ← pow_succ A 5]]
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh

lemma steinhaus (geo : Geometry) (C : Colours A) (sym : ∀ a ∈ A, a⁻¹ ∈ A) :
    A ^ 12 ∈ 𝓝 (1 : G) := by
  obtain ⟨s,t,fr,u,hd,hu⟩ := geo _ C.large
  obtain ⟨i, d, hd', hi⟩ := extract C hd (fun _ => subset_univ _)
  obtain ⟨v,hv,hsub,hk⟩ := hu i
  obtain ⟨j,e,he,hj⟩ := extract C hv hsub
  obtain ⟨K,⟨B⟩,ps,pt⟩ := hk j _ (lt_min hd' he)
  have small := shift_small B (nested sym (hsub j) hi hj)
  have ls := transfer sym small ps
  have rs := transfer sym small pt
  unfold SmallOn at ls rs
  change ∀ᶠ g in 𝓝 (1 : G), g ∈ A ^ 12
  filter_upwards [fr _ (ls.and rs)] with g hg
  obtain ⟨l,hl,r,hr,hls,hrt,rfl⟩ := hg
  rw [show 12 = 6 + 6 by rfl, pow_add]
  exact mul_mem_mul (hl.1 hls) (hr.2 hrt)

lemma shrink {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (n : ℕ) {U : Set H} (hU : U ∈ 𝓝 (1 : H)) : ∃ T ∈ 𝓝 (1 : H), T ^ n ⊆ U := by
  induction n generalizing U with
  | zero => exact ⟨univ, univ_mem, by simpa [← Set.singleton_one] using mem_of_mem_nhds hU⟩
  | succ n ih =>
    obtain ⟨V,ho,h1,hV⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨T, ht, h⟩ := ih (ho.mem_nhds h1)
    refine ⟨T ∩ V, inter_mem ht (ho.mem_nhds h1), ?_⟩
    rw [pow_succ]
    exact (mul_subset_mul ((pow_subset_pow_left inter_subset_left).trans h)
      inter_subset_right).trans hV

lemma finish (geo : Geometry) : type_of% @OMA.S_mo_348345.main := by
  intro H _ _ _ _ f
  change Continuous f
  apply continuous_of_tendsto_nhds_one f
  intro U hU
  change f ⁻¹' U ∈ 𝓝 (1 : G)
  obtain ⟨T, ht, hT⟩ := shrink 12 hU
  obtain ⟨V, hv, -, hs, hV⟩ := exists_closed_nhds_one_inv_eq_mul_subset ht
  let A := f ⁻¹' (V * V)
  have flip : ∀ x ∈ V, x⁻¹ ∈ V := fun x hx => by
    have he : x⁻¹ ∈ V⁻¹ := inv_mem_inv.mpr hx
    rwa [hs] at he
  have sym : ∀ a ∈ A, a⁻¹ ∈ A := by
    intro a ha
    change f a⁻¹ ∈ V * V
    obtain ⟨x,hx,y,hy,he⟩ := (show f a ∈ V * V from ha)
    rw [map_inv, ← he, mul_inv_rev]
    exact mul_mem_mul (flip _ hy) (flip _ hx)
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq H
  have cover (g : G) : ∃ n, (z n)⁻¹ * f g ∈ V := by
    apply hz.mem_nhds (x := f g) (s := {a : H | a⁻¹ * f g ∈ V})
    exact (continuous_id.inv.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hv)
  choose c hc using cover
  have C : Nonempty (Colours A) := by
    refine ⟨⟨c, ?_⟩⟩
    intro g h he
    change f (g⁻¹ * h) ∈ V * V
    have hh := Set.mul_mem_mul (flip _ (hc g)) (hc h)
    rw [he, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hh
    rwa [map_mul, map_inv]
  have sub : A ⊆ f ⁻¹' T := preimage_mono hV
  exact mem_of_superset (steinhaus geo C.some sym)
    ((pow_subset_pow_left sub).trans ((preimage_pow_subset f T 12).trans (preimage_mono hT)))

-- Paths in the cube and the alternating extension construction.
abbrev I := unitInterval
def base : Set Q := {x | x 0 = 0}

def seg (x y : Q) (t : I) : Q := fun i =>
  ⟨(1 - (t : ℝ)) * x i + (t : ℝ) * y i, by
    have ht := t.property
    have hx := (x i).property
    have hy := (y i).property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1)
    · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hy.2 ht.1)).trans (by linarith)⟩

@[simp] lemma seg_zero (x y : Q) : seg x y 0 = x := by
  funext i
  exact Subtype.ext (by simp [seg])

@[simp] lemma seg_one (x y : Q) : seg x y 1 = y := by
  funext i
  exact Subtype.ext (by simp [seg])

lemma seg_cont {X : Type} [TopologicalSpace X] {x y : X → Q} {t : X → I}
    (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun p => seg (x p) (y p) (t p)) := by
  apply continuous_pi
  intro i
  unfold seg
  apply Continuous.subtype_mk
  exact (continuous_const.sub ht.subtype_val).mul ((continuous_apply i).comp hx).subtype_val
    |>.add (ht.subtype_val.mul ((continuous_apply i).comp hy).subtype_val)

lemma seg_dist (x y : Q) (s t : I) : dist (seg x y s) (seg x y t) ≤ dist x y := by
  rw [PiCountable.dist_eq_tsum, PiCountable.dist_eq_tsum]
  refine (PiCountable.dist_summable (seg x y s) (seg x y t)).tsum_le_tsum ?_
    (PiCountable.dist_summable x y)
  intro i
  apply min_le_min le_rfl
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(1 - (s : ℝ)) * x i + (s : ℝ) * y i -
    ((1 - (t : ℝ)) * x i + (t : ℝ) * y i)| ≤ _
  have h : |(t : ℝ) - s| ≤ 1 := abs_le.mpr
    ⟨by linarith [t.property.1, s.property.2], by linarith [t.property.2, s.property.1]⟩
  rw [show (1 - (s : ℝ)) * x i + (s : ℝ) * y i -
    ((1 - (t : ℝ)) * x i + (t : ℝ) * y i) =
    ((t : ℝ) - s) * ((x i : ℝ) - y i) by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

-- It suffices to approximate paths issuing from the standard face.
def FaceMotion :=
  ∀ p : Q × I → Q, Continuous p → (∀ x ∈ base, p (x,0) = x) →
    ∀ ε : ℝ, 0 < ε → ∃ U : G, (∀ x ∈ base, dist (U x) (p (x,1)) < ε) ∧
      ∀ q, U q ≠ q → ∃ x ∈ base, ∃ s t : I,
        dist q (p (x,s)) < ε ∧ dist (U q) (p (x,t)) < ε

def Tracks (a b F : G) (d : ℝ) :=
  ∃ p : Q × I → Q, Continuous p ∧ ∀ x ∈ base,
    p (x,0) = F (a x) ∧ p (x,1) = b x ∧
    ∀ s t : I, dist (p (x,s)) (p (x,t)) ≤ 6*d ∧
      dist (F.symm (p (x,s))) (F.symm (p (x,t))) ≤ d

lemma chart_motion (motion : FaceMotion) (a J : G) (p : Q × I → Q)
    (hp : Continuous p) (hs : ∀ x ∈ base, p (x,0) = a x) {e : ℝ} (he : 0 < e) :
    ∃ L : G, (∀ x ∈ base, dist (L (a x)) (p (x,1)) < e) ∧
      ∀ q, L q ≠ q → ∃ x ∈ base, ∃ s t : I,
        dist q (p (x,s)) < e ∧ dist (L q) (p (x,t)) < e ∧
        dist (J q) (J (p (x,s))) < e ∧ dist (J (L q)) (J (p (x,t))) < e := by
  obtain ⟨r,hr,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.continuous) e he
  obtain ⟨r',hr',H'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (J.continuous.comp a.continuous)) e he
  obtain ⟨U,hu,hm⟩ := motion (a.symm ∘ p) (a.symm.continuous.comp hp)
    (fun x hx => by simp [hs x hx]) _ (lt_min hr hr')
  let L := a * U * a⁻¹
  have l (q : Q) : L (a q) = a (U q) := by simp [L]
  refine ⟨L, fun x hx => ?_, fun q hq => ?_⟩
  · rw [l]
    simpa using H (lt_min_iff.mp (hu x hx)).1
  · obtain ⟨z,rfl⟩ := a.surjective q
    rw [l] at hq ⊢
    obtain ⟨x,hx,s,t,hs',ht⟩ := hm z (fun h => hq (congrArg a h))
    refine ⟨x,hx,s,t,?_,?_,?_,?_⟩
    · simpa using H (lt_min_iff.mp hs').1
    · simpa using H (lt_min_iff.mp ht).1
    · simpa using H' (lt_min_iff.mp hs').2
    · simpa using H' (lt_min_iff.mp ht).2

def Room (E : Set Q) (b : G) (d : ℝ) :=
  ∀ x ∈ base, ∀ q, dist q (b x) < 7*d → q ∈ E

lemma improve (motion : FaceMotion) {a b F : G} {E : Set Q} {d : ℝ}
    (hd : 0 < d) (tr : Tracks a b F d) (hf : Supp E F) (room : Room E b d) :
    ∃ R : G, Tracks b a R (d/2) ∧ Supp E R ∧ dist F R⁻¹ ≤ 7*d := by
  obtain ⟨p,hp,h⟩ := tr
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.symm.continuous) (d/10) (by positivity)
  obtain ⟨L,hl,hm⟩ := chart_motion motion (F * a) F.symm p hp
    (fun x hx => (h x hx).1) (lt_min (show 0 < d/10 by positivity) hr)
  have bound (q) : dist q (L q) ≤ 7*d ∧
      dist (F.symm q) (F.symm (L q)) ≤ d + 2*(d/10) ∧ (L q ≠ q → q ∈ E) := by
    by_cases he : L q = q
    · rw [he, dist_self, dist_self]
      exact ⟨by positivity, by positivity, fun hn => (hn rfl).elim⟩
    obtain ⟨x,hx,s,t,h1,h2,h3,h4⟩ := hm q he
    have dh := (h x hx).2.2
    have k1 := (lt_min_iff.mp h1).1
    have k2 := (lt_min_iff.mp h2).1
    have k3 := (lt_min_iff.mp h3).1
    have k4 := (lt_min_iff.mp h4).1
    rw [dist_comm] at k2 k4
    refine ⟨(dist_triangle4 _ (p (x,s)) (p (x,t)) _).trans ?_,
      (dist_triangle4 _ (F.symm (p (x,s))) (F.symm (p (x,t))) _).trans ?_, fun _ => ?_⟩
    · linarith [(dh s t).1]
    · linarith [(dh s t).2]
    · apply room x hx
      rw [← (h x hx).2.1]
      exact (dist_triangle _ (p (x,s)) _).trans_lt (by linarith [(dh s 1).1])
  let M' := L * F
  have invbd (q : Q) : dist (F.symm q) (M'.symm q) ≤ d + 2*(d/10) := by
    change dist (F.symm q) (F.symm (L.symm q)) ≤ _
    rw [dist_comm]
    simpa using (bound (L.symm q)).2.1
  have hs : Supp E L := fun q hq => Classical.byContradiction fun hn => hq ((bound q).2.2 hn)
  refine ⟨M'⁻¹, ?_, (hs.mul hf).inv, ?_⟩
  · let z (x : Q) (t : I) := seg (b x) (M' (a x)) t
    refine ⟨fun u => M'.symm (z u.1 u.2), M'.symm.continuous.comp
      (seg_cont (b.continuous.comp continuous_fst)
        (M'.continuous.comp (a.continuous.comp continuous_fst)) continuous_snd), ?_⟩
    intro x hx
    refine ⟨by simp [z], by simp [z], fun s t => ?_⟩
    have ep : dist (b x) (M' (a x)) < min (d/10) r := by
      rw [dist_comm, ← (h x hx).2.1]
      exact hl x hx
    have ez := (seg_dist (b x) (M' (a x)) s t).trans_lt ep
    have ez' : dist (F.symm (z x s)) (F.symm (z x t)) < d/10 :=
      hr' (lt_min_iff.mp ez).2
    constructor
    · change dist (M'.symm (z x s)) (M'.symm (z x t)) ≤ _
      apply (dist_triangle4 _ (F.symm (z x s)) (F.symm (z x t)) _).trans
      rw [dist_comm (M'.symm _)]
      linarith [invbd (z x s), invbd (z x t)]
    · change dist (M' (M'.symm (z x s))) (M' (M'.symm (z x t))) ≤ _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      exact (lt_min_iff.mp ez).1.le.trans (by linarith)
  · rw [inv_inv, dle]
    exact ⟨fun x => (bound (F x)).1, fun x => (invbd x).trans (by linarith)⟩

lemma invDist (f g : G) : dist f⁻¹ g⁻¹ = dist f g := by
  change max (dist (fw f⁻¹) (fw g⁻¹)) (dist (fw (f⁻¹)⁻¹) (fw (g⁻¹)⁻¹)) =
    max (dist (fw f) (fw g)) (dist (fw f⁻¹) (fw g⁻¹))
  rw [inv_inv, inv_inv, max_comm]

lemma two_steps (motion : FaceMotion) {a b F : G} {E : Set Q} {d : ℝ}
    (hd : 0 < d) (tr : Tracks a b F d) (hf : Supp E F)
    (ra : Room E a d) (rb : Room E b d) :
    ∃ R : G, Tracks a b R (d/4) ∧ Supp E R ∧ dist F R ≤ 21*d/2 := by
  obtain ⟨U,hu,su,du⟩ := improve motion hd tr hf rb
  have ra' : Room E a (d/2) := fun x hx q hq => ra x hx q (by linarith)
  obtain ⟨V,hv,sv,dv⟩ := improve motion (half_pos hd) hu su ra'
  rw [show d/2/2 = d/4 by ring] at hv
  refine ⟨V, hv, sv, (dist_triangle _ U⁻¹ _).trans ?_⟩
  rw [← invDist U V⁻¹, inv_inv] at dv
  linarith

theorem extend (motion : FaceMotion) {a b : G} {E : Set Q} {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ base, dist (a x) (b x) ≤ d) (ra : Room E a d) (rb : Room E b d) :
    ∃ F : G, Supp E F ∧ dist F 1 ≤ 14*d ∧ ∀ x ∈ base, F (a x) = b x := by
  let r (n : ℕ) := d * (1/4 : ℝ)^n
  have pos (n) : 0 < r n := by unfold r; positivity
  have le (n) : r n ≤ d := mul_le_of_le_one_right hd.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  let X (n : ℕ) := {F : G // Tracks a b F (r n) ∧ Supp E F}
  have init : Tracks a b 1 (r 0) := by
    refine ⟨fun u => seg (a u.1) (b u.1) u.2,
      seg_cont (a.continuous.comp continuous_fst) (b.continuous.comp continuous_fst)
        continuous_snd, fun x hx => ⟨seg_zero _ _, seg_one _ _, fun s t => ?_⟩⟩
    have hh := (seg_dist (a x) (b x) s t).trans (h x hx)
    have hz : r 0 = d := by simp [r]
    rw [hz]
    exact ⟨hh.trans (by linarith), hh⟩
  have step (n : ℕ) (f : X n) : ∃ g : X (n+1), dist f.val g.val ≤ 21*r n/2 := by
    obtain ⟨g,hg,sg,dg⟩ := two_steps motion (pos n) f.property.1 f.property.2
      (fun x hx q hq => ra x hx q (by linarith [le n]))
      (fun x hx q hq => rb x hx q (by linarith [le n]))
    have eq : r (n+1) = r n/4 := by unfold r; rw [pow_succ]; ring
    exact ⟨⟨g, eq.symm ▸ hg, sg⟩, dg⟩
  choose nextF hnext using step
  let z : ∀ n, X n := Nat.rec (motive := X) ⟨1, init, fun _ _ => rfl⟩ nextF
  let u (n : ℕ) := (z n).val
  have delta (n) : dist (u n) (u (n+1)) ≤ (21*d/2) * (1/4 : ℝ)^n := by
    have eq : (21*d/2) * (1/4 : ℝ)^n = 21*r n/2 := by unfold r; ring
    rw [eq]
    exact hnext n (z n)
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) delta)
  have eval (x : Q) : Tendsto (fun n => u n x) atTop (𝓝 (F x)) :=
    (((continuous_eval_const x).comp cfw).tendsto F).comp hF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    exact tendsto_nhds_unique (eval x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((z n).property.2 hx).symm))
  · have est := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) delta hF
    rw [dist_comm]
    change dist (u 0) F ≤ _
    exact est.trans (le_of_eq (by ring))
  · intro x hx
    have lim : Tendsto (fun n => 6*r n) atTop (𝓝 0) := by
      simpa [r] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1/4 by norm_num) (by norm_num)).const_mul d).const_mul 6
    apply dist_le_zero.mp
    apply le_of_tendsto_of_tendsto' ((eval (a x)).dist (tendsto_const_nhds (x := b x))) lim
    intro n
    obtain ⟨p, -, hp⟩ := (z n).property.1
    obtain ⟨h0,h1,ht⟩ := hp x hx
    have bd := (ht 0 1).1
    rw [h0,h1] at bd
    exact bd

structure Slab (s t : Set Q) where
  e : C(Q,Q)
  r : C(Q,Q)
  re : Function.LeftInverse r e
  sub : range e ⊆ s
  c : G
  bd : frontier (range e) ⊆ (e ∘ c) '' base
  low : Set Q
  op : IsOpen low
  eq : ∀ x ∈ low, e x = x
  near : ∃ d > 0, Room lowᶜ c d
  bot : closure tᶜ ⊆ low

lemma paste (B : Slab s t) (f : G) (fix : ∀ x ∈ base, f (B.c x) = B.c x) :
    ∃ l : G, Supp (range B.e) l ∧ ∀ x, l (B.e x) = B.e (f x) := by
  classical
  let P (g : G) (x : Q) := if x ∈ range B.e then B.e (g (B.r x)) else x
  have inside (g : G) (x) : P g (B.e x) = B.e (g x) := by
    simp only [P, if_pos (mem_range_self x), B.re x]
  have off (g : G) (x) (hx : x ∉ range B.e) : P g x = x := if_neg hx
  have cancel (g : G) (x) : P g⁻¹ (P g x) = x := by
    by_cases hx : x ∈ range B.e
    · obtain ⟨y,rfl⟩ := hx
      rw [inside, inside, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
    rw [off _ _ hx, off _ _ hx]
  let e : Q ≃ Q := ⟨P f, P f⁻¹, cancel f, fun x => by simpa using cancel f⁻¹ x⟩
  have hc : Continuous e := by
    change Continuous (P f)
    apply Continuous.if _ (B.e.continuous.comp (f.continuous.comp B.r.continuous)) continuous_id
    intro x hx
    obtain ⟨y,hy,rfl⟩ := B.bd hx
    simp only [Function.comp_apply, id_eq, B.re (B.c y), fix _ hy]
  exact ⟨hc.homeoOfEquivCompactToT2, fun x hx => off f x hx, inside f⟩

lemma fragment (motion : FaceMotion) (B : Slab s t) : Frag s t := by
  intro N hN
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨δ,hδ,modu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous B.e.continuous) (ε/3) (by positivity)
  obtain ⟨b,hb,rb⟩ := B.near
  let d := min (b/2) (δ/16)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have db : d ≤ b/2 := min_le_left _ _
  have dδ : d ≤ δ/16 := min_le_right _ _
  have low : ∀ᶠ g : G in 𝓝 (1 : G), MapsTo g (closure tᶜ) B.low :=
    (cfw.tendsto 1).eventually (ContinuousMap.eventually_mapsTo
      isClosed_closure.isCompact B.op (f := fw 1) B.bot)
  filter_upwards [low, Metric.ball_mem_nhds (1 : G) hd,
    Metric.ball_mem_nhds (1 : G) (show 0 < ε/3 by positivity)] with g hg gd ge
  change dist g 1 < d at gd
  change dist g 1 < ε/3 at ge
  have err (x : Q) : dist ((g * B.c) x) (B.c x) ≤ d := (move_le g _).trans gd.le
  have ra : Room B.lowᶜ (g * B.c) d := by
    intro x hx q hq
    apply rb x hx q
    exact (dist_triangle _ ((g * B.c) x) _).trans_lt (by linarith [err x])
  obtain ⟨F,hF,size,Fg⟩ := extend motion hd (fun x _ => err x) ra
    (fun x hx q hq => rb x hx q (by linarith))
  obtain ⟨l,hl,el⟩ := paste B (F * g) Fg
  have ll : dist l 1 ≤ ε/3 := by
    apply size_le.mpr
    intro x
    by_cases hx : x ∈ range B.e
    · obtain ⟨y,rfl⟩ := hx
      rw [el, Homeomorph.mul_apply]
      exact (modu ((dist_triangle _ (g y) _).trans_lt (by
        linarith [move_le F (g y), move_le g y]))).le
    rw [hl hx, dist_self]
    positivity
  refine ⟨l, sub (show dist l 1 < ε by linarith), l⁻¹ * g, sub ?_, hl.mono B.sub, ?_,
    (mul_inv_cancel_left _ _).symm⟩
  · have est : dist (l⁻¹ * g) 1 ≤ ε/3 + ε/3 := by
      apply size_le.mpr
      intro x
      have inv : dist l⁻¹ 1 ≤ ε/3 := by simpa using (invDist l 1).le.trans ll
      exact (dist_triangle _ (g x) _).trans (add_le_add
        ((move_le l⁻¹ _).trans inv) ((move_le g _).trans ge.le))
    exact est.trans_lt (by linarith)
  · intro x hx
    have h0 := B.bot (subset_closure (show x ∈ tᶜ from hx))
    have h1 := hg (subset_closure (show x ∈ tᶜ from hx))
    have eq := el x
    have no : g x ∉ B.lowᶜ := fun hh => hh h1
    rw [B.eq x h0, Homeomorph.mul_apply, hF no, B.eq _ h1] at eq
    exact l.symm_apply_eq.mpr eq.symm

def TailOnly (n : ℕ) (g : G) := ∀ x, ∀ i < n, g x i = x i

lemma tail_bound (n : ℕ) (x y : Q) (h : ∀ i < n, x i = y i) :
    dist x y ≤ ∑' k : ℕ, (1/2 : ℝ) ^ (k+n) := by
  rw [PiCountable.dist_eq_tsum, ← (PiCountable.dist_summable x y).sum_add_tsum_nat_add n]
  rw [Finset.sum_eq_zero, zero_add]
  · refine ((summable_nat_add_iff n).mpr (PiCountable.dist_summable x y)).tsum_le_tsum ?_
      ((summable_nat_add_iff n).mpr summable_geometric_two)
    intro i
    simpa only [one_div, Encodable.encode_nat] using
      (min_le_left ((2⁻¹ : ℝ) ^ (i+n)) (dist (x (i+n)) (y (i+n))))
  · intro i hi
    rw [h i (Finset.mem_range.mp hi), dist_self, min_eq_right (by positivity)]

lemma tail_open {O : Set G} (ho : O ∈ 𝓝 1) :
    ∃ n, ∀ g : G, TailOnly n g → g ∈ O := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨n,hn⟩ := ((tendsto_sum_nat_add (fun k => (1/2 : ℝ)^k)).eventually
    (gt_mem_nhds hε)).exists
  exact ⟨n, fun g hg => h ((size_le.mpr (fun x => tail_bound n _ _ (hg x))).trans_lt hn)⟩

def Fit (n : ℕ) (s K : Set Q) :=
  IsCompact s ∧ ∃ g : G, TailOnly n g ∧ MapsTo g s (interior K)

lemma place {O : Set G} {n : ℕ} {K : Set Q} (ho : ∀ g, TailOnly n g → g ∈ O)
    (h : Fit n s K) : Places O s K := by
  obtain ⟨hs,g,hg,hk⟩ := h
  refine ⟨g, ho _ hg, ?_⟩
  filter_upwards [(cfw.tendsto g).eventually
    (ContinuousMap.eventually_mapsTo hs isOpen_interior (f := fw g) hk)] with a ha
  exact ha.mono_right interior_subset

def Layout :=
  ∀ n : ℕ, ∃ s t, Nonempty (Slab s t) ∧
    ∃ u : ℕ → Set Q, Separated u ∧ ∀ i, ∃ v : ℕ → Set Q, Separated v ∧
      (∀ j, v j ⊆ u i) ∧ ∀ j, ∀ d > 0, ∃ K, Nonempty (Shift (v j) K d) ∧
        Fit n s K ∧ Fit n t K

lemma assemble (motion : FaceMotion) (layout : Layout) : Geometry := by
  intro O hO
  obtain ⟨n,hn⟩ := tail_open hO
  obtain ⟨s,t,⟨sl⟩,u,sep,h⟩ := layout n
  refine ⟨s,t,fragment motion sl,u,sep,fun i => ?_⟩
  obtain ⟨v,hv,sub,hk⟩ := h i
  refine ⟨v,hv,sub,fun j d hd => ?_⟩
  obtain ⟨K,sh,h1,h2⟩ := hk j d hd
  exact ⟨K,sh,place hn h1,place hn h2⟩

def coord (n : ℕ) (x : Q) : ℝ := x n

lemma ccoord (n : ℕ) : Continuous (coord n) :=
  (continuous_apply n).subtype_val

def sideL (n : ℕ) := {x | coord n x ≤ 3/4}
def sideR (n : ℕ) := {x | 1/4 ≤ coord n x}

def squeeze : C(I,I) where
  toFun x := ⟨min (x : ℝ) ((x : ℝ)/2 + 1/4), le_min x.property.1 (by linarith [x.property.1]),
    (min_le_left _ _).trans x.property.2⟩
  continuous_toFun := by fun_prop

def unsqueeze : C(I,I) where
  toFun x := ⟨min 1 (max (x : ℝ) (2*(x : ℝ)-1/2)), le_min zero_le_one
    (x.property.1.trans (le_max_left _ _)), min_le_left _ _⟩
  continuous_toFun := by fun_prop

lemma unsq_sq (x : I) : unsqueeze (squeeze x) = x := by
  apply Subtype.ext
  change min 1 (max (min (x : ℝ) ((x : ℝ)/2+1/4)) (2*min (x : ℝ) ((x : ℝ)/2+1/4)-1/2)) = _
  rcases le_total (x : ℝ) (1/2) with h|h
  · rw [min_eq_left (show (x : ℝ) ≤ (x : ℝ)/2 + 1/4 by linarith),
      max_eq_left (by linarith), min_eq_right x.property.2]
  rw [min_eq_right (show (x : ℝ)/2 + 1/4 ≤ x by linarith),
    max_eq_right (by linarith), min_eq_right (by linarith [x.property.2])]
  ring

lemma sq_unsq (x : I) (h : (x : ℝ) ≤ 3/4) : squeeze (unsqueeze x) = x := by
  apply Subtype.ext
  change min (min 1 (max (x : ℝ) (2*(x : ℝ)-1/2))) (min 1 (max (x : ℝ) (2*(x : ℝ)-1/2))/2+1/4) = _
  rw [min_eq_right (show max (x : ℝ) (2*(x : ℝ)-1/2) ≤ 1 from max_le x.property.2 (by linarith))]
  rcases le_total (x : ℝ) (1/2) with hx|hx
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  ring

def atCoord (n : ℕ) (f : C(I,I)) : M :=
  ⟨fun x => Function.update x n (f (x n)), continuous_id.update n
    (f.continuous.comp (continuous_apply n))⟩

lemma atCoord_at (n : ℕ) (f : C(I,I)) (x : Q) : atCoord n f x n = f (x n) :=
  Function.update_self ..

lemma atCoord_cancel (n : ℕ) (f g : C(I,I)) (x : Q) (h : f (g (x n)) = x n) :
    atCoord n f (atCoord n g x) = x := by
  change Function.update (Function.update x n (g (x n))) n (f (atCoord n g x n)) = x
  rw [atCoord_at, h, Function.update_idem, Function.update_eq_self]

def turn (n : ℕ) : G :=
  (Homeomorph.piCongrRight (fun _ : ℕ => unitInterval.symmHomeomorph)).trans
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) (Equiv.swap 0 n))

lemma turn_at (n : ℕ) (x : Q) : turn n x n = unitInterval.symm (x 0) := by
  have e := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : ℕ => I) (Equiv.swap 0 n)
    ((Homeomorph.piCongrRight (fun _ : ℕ => unitInterval.symmHomeomorph)) x) 0
  rw [Equiv.swap_apply_left] at e
  exact e

def standardSlab (n : ℕ) : Slab (sideL n) (sideR n) := by
  have ran : range (atCoord n squeeze) = sideL n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (atCoord n squeeze y n : ℝ) ≤ 3/4
      rw [atCoord_at]
      exact (min_le_right (y n : ℝ) ((y n : ℝ)/2 + 1/4)).trans (by linarith [(y n).property.2])
    · intro h
      exact ⟨atCoord n unsqueeze x, atCoord_cancel _ _ _ _ (sq_unsq _ h)⟩
  have top (x) (hx : x ∈ base) : coord n (turn n x) = 1 := by
    change x 0 = 0 at hx
    simp [coord,turn_at,hx]
  refine ⟨atCoord n squeeze, atCoord n unsqueeze, fun x => atCoord_cancel _ _ _ _ (unsq_sq _),
    ran.subset, turn n, ?_, {x | coord n x < 1/2}, isOpen_lt (ccoord n) continuous_const,
    ?_, ?_, ?_⟩
  · intro y hy
    rw [ran] at hy
    have he : coord n y = 3/4 := frontier_le_subset_eq (ccoord n) continuous_const hy
    let z := atCoord n unsqueeze y
    have hz : z n = 1 := by
      unfold z
      rw [atCoord_at]
      apply Subtype.ext
      change min 1 (max (coord n y) (2 * coord n y - 1/2)) = 1
      rw [he]
      norm_num
    obtain ⟨x,hx⟩ := (turn n).surjective z
    refine ⟨x, ?_, ?_⟩
    · rw [← hx, turn_at] at hz
      change x 0 = 0
      simpa using congrArg unitInterval.symm hz
    · rw [Function.comp_apply, hx]
      exact atCoord_cancel _ _ _ _ (sq_unsq _ he.le)
  · intro x hx
    change coord n x < 1/2 at hx
    change Function.update x n (squeeze (x n)) = x
    apply Function.update_eq_self_iff.mpr
    apply Subtype.ext
    change min (coord n x) (coord n x/2+1/4) = coord n x
    exact min_eq_left (by linarith)
  · obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (ccoord n)) (1/2) (by norm_num)
    refine ⟨r/7, by positivity, fun x hx q hq => ?_⟩
    have h := hu (show dist q (turn n x) < r by linarith)
    rw [Real.dist_eq, top x hx, abs_lt] at h
    change ¬ coord n q < 1/2
    linarith [h.1]
  · have h : (sideR n)ᶜ ⊆ {x | coord n x ≤ 1/4} := fun x hx =>
      (lt_of_not_ge (show ¬1/4 ≤ coord n x from hx)).le
    exact (closure_minimal h (isClosed_le (ccoord n) continuous_const)).trans
      (fun x hx => lt_of_le_of_lt hx (by norm_num : (1 : ℝ)/4 < 1/2))

def Window (n : ℕ) (a b : ℝ) := {x | a < coord n x ∧ coord n x < b}

def ShiftAndFit :=
  ∀ n : ℕ, ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∀ d : ℝ, 0 < d →
    ∃ K, Nonempty (Shift (Window n a b) K d) ∧ Fit n (sideL n) K ∧ Fit n (sideR n) K

lemma windows (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ u : ℕ → Set Q, Separated u ∧ ∀ i, u i ⊆ Window n a b ∧
      ∃ l r, a < l ∧ l < r ∧ r < b ∧ u i = Window n l r := by
  let x (i : ℕ) := a + (b-a)*(1/2 : ℝ)^(i+1)
  have anti : StrictAnti x := by
    apply strictAnti_nat_of_succ_lt
    intro i
    unfold x
    rw [pow_succ _ (i+1)]
    have h : 0 < (b-a)*(1/2 : ℝ)^(i+1) := mul_pos (sub_pos.mpr hab) (by positivity)
    linarith
  have low (i : ℕ) : a < x i := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) (by positivity))
  have high (i : ℕ) : x i < b := (anti.antitone (Nat.zero_le i)).trans_lt
    (by unfold x; norm_num; linarith)
  refine ⟨fun i => Window n (x (i+1)) (x i), ?_, fun i => ⟨?_,x (i+1),x i,low _,
    anti (Nat.lt_succ_self i),high _,rfl⟩⟩
  · intro i j p hi hj
    change x (i+1) < coord n p ∧ coord n p < x i at hi
    change x (j+1) < coord n p ∧ coord n p < x j at hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((anti.antitone (Nat.succ_le_of_lt h)).not_gt (hi.1.trans hj.2)).elim
    · exact h
    · exact ((anti.antitone (Nat.succ_le_of_lt h)).not_gt (hj.1.trans hi.2)).elim
  · intro p hp
    exact ⟨(low _).trans hp.1, hp.2.trans (high _)⟩

lemma layout_of_shift (hs : ShiftAndFit) : Layout := by
  intro n
  obtain ⟨u,hu,hi⟩ := windows n (show (0 : ℝ) < 1 by norm_num)
  refine ⟨sideL n,sideR n,⟨standardSlab n⟩,u,hu,fun i => ?_⟩
  obtain ⟨a,b,ha,hab,hb,e⟩ := (hi i).2
  obtain ⟨v,hv,hj⟩ := windows n hab
  rw [e]
  refine ⟨v,hv,fun j => (hj j).1,fun j d hd => ?_⟩
  obtain ⟨l,r,hl,hlr,hr,e'⟩ := (hj j).2
  rw [e']
  exact hs n l r (ha.trans hl) hlr (hr.trans hb) d hd

lemma prefix_bound (n : ℕ) (x y : Q) {δ : ℝ}
    (h : ∀ i < n, dist (x i) (y i) ≤ δ) :
    dist x y ≤ n*δ + ∑' k : ℕ, (1/2 : ℝ) ^ (k+n) := by
  rw [PiCountable.dist_eq_tsum, ← (PiCountable.dist_summable x y).sum_add_tsum_nat_add n]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, δ := Finset.sum_le_sum fun i hi =>
          (min_le_right _ _).trans (h i (Finset.mem_range.mp hi))
      _ = _ := by simp
  · refine ((summable_nat_add_iff n).mpr (PiCountable.dist_summable x y)).tsum_le_tsum ?_
      ((summable_nat_add_iff n).mpr summable_geometric_two)
    intro i
    simpa only [one_div, Encodable.encode_nat] using
      (min_le_left ((2⁻¹ : ℝ) ^ (i+n)) (dist (x (i+n)) (y (i+n))))

lemma prefix_test {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Q,
      (∀ i < n, dist (x i) (y i) ≤ δ) → dist x y ≤ r := by
  obtain ⟨n,hn⟩ := ((tendsto_sum_nat_add (fun k => (1/2 : ℝ)^k)).eventually
    (gt_mem_nhds (half_pos hr))).exists
  let δ := r/2/(n+1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨n,δ,hd,fun x y h => (prefix_bound n x y h).trans ?_⟩
  have hδ : (n+1 : ℝ) * δ = r/2 := mul_div_cancel₀ _ (by positivity)
  linarith

lemma shift_of_sets {d : ℝ} {v : Set Q} (S : G) (sv : Supp v S)
    (small : dist S 1 < d) (u : ℕ → Set Q) (sep : Separated u)
    (inside : ∀ n, u n ⊆ v) (step : ∀ n, MapsTo S (u n) (u (n+1)))
    (shrink : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x ∈ u n, ∀ y ∈ u n, dist (x i) (y i) ≤ ε) : Nonempty (Shift v (u 0) d) := by
  let w : ℕ → Set Q := Nat.rec (motive := fun _ => Set Q) (u 0) (fun _ t => S '' t)
  have sub (i) : w i ⊆ u i := by
    induction i with
    | zero => exact Subset.rfl
    | succ i ih =>
      rintro _ ⟨x,hx,rfl⟩
      exact step i (ih hx)
  refine ⟨⟨S,sv,small,w,rfl,?_,fun n => (sub n).trans (inside n),
    fun i j _ hi hj => sep (sub i hi) (sub j hj), ?_⟩⟩
  · intro i x
    change S x ∈ S '' w i ↔ _
    exact S.injective.mem_set_image
  · intro ε hε
    obtain ⟨m,δ,hδ,hm⟩ := prefix_test hε
    have H : ∀ᶠ n in atTop, ∀ i ∈ Finset.range m,
        ∀ x ∈ u n, ∀ y ∈ u n, dist (x i) (y i) ≤ δ :=
      (eventually_all_finset _).mpr fun i _ => shrink i δ hδ
    filter_upwards [H] with n hn x hx y hy
    exact hm x y fun i hi => hn i (Finset.mem_range.mpr hi) x (sub n hx) y (sub n hy)

namespace Track

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gate (r : ℝ) (c x : E) : ℝ := max 0 (1 - dist x c / r)

def bump (r : ℝ) (c v x : E) : E := x + gate r c x • v

omit [NormedSpace ℝ E] in
lemma gate_mem {r : ℝ} (hr : 0 < r) (c x : E) : gate r c x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hr.le))⟩

omit [NormedSpace ℝ E] in
lemma gate_diff {r : ℝ} (hr : 0 < r) (c x y : E) :
    |gate r c x - gate r c y| * r ≤ dist x y := by
  rw [← le_div_iff₀ hr]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
  exact max_le (div_nonneg dist_nonneg hr.le)
    (div_le_div_of_nonneg_right (by
      rw [dist_comm x y]
      exact abs_dist_sub_le _ _ _) hr.le)

lemma bump_bij {r : ℝ} (c v : E) (hv : ‖v‖ < r) : Function.Bijective (bump r c v) := by
  have hr := (norm_nonneg v).trans_lt hv
  constructor
  · intro x y e
    have he : x - y = (gate r c y - gate r c x) • v := by
      rw [sub_smul]
      unfold bump at e
      rw [sub_eq_sub_iff_add_eq_add]
      first | exact e | exact e.trans (add_comm _ _)
    have d : dist y x = |gate r c y - gate r c x| * ‖v‖ := by
      rw [dist_comm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    by_cases h : gate r c y - gate r c x = 0
    · rw [h, zero_smul] at he
      exact sub_eq_zero.mp he
    exact ((gate_diff hr c y x).not_gt
      (d.trans_lt (mul_lt_mul_of_pos_left hv (abs_pos.mpr h)))).elim
  · intro y
    let f (t : ℝ) := gate r c (y - t • v) - t
    have hc : Continuous f := by unfold f gate; fun_prop
    have hl : 0 ≤ f 0 := sub_nonneg.mpr (gate_mem hr c _).1
    have hu : f 1 ≤ 0 := sub_nonpos.mpr (gate_mem hr c _).2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨hu,hl⟩)
    refine ⟨y - t • v, ?_⟩
    rw [bump, sub_eq_zero.mp ht, sub_add_cancel]

end Track

-- A projection with a continuous replacement operation.
structure Block (X : Type) [TopologicalSpace X] where
  get : Q → X
  put : Q → X → Q
  cget : Continuous get
  cput : Continuous (Function.uncurry put)
  gp : ∀ x v, get (put x v) = v
  pg : ∀ x, put x (get x) = x
  pp : ∀ x v w, put (put x v) w = put x w

namespace Block

variable {X : Type} [TopologicalSpace X] (P : Block X)

lemma put_cont {Y : Type} [TopologicalSpace Y] {x : Y → Q} {y : Y → X}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun z => P.put (x z) (y z) :=
  P.cput.comp (hx.prodMk hy)

lemma realize (f : Q → X) (hc : Continuous f)
    (hb : ∀ x, Function.Bijective (fun v => f (P.put x v))) :
    ∃ g : G, ∀ x, g x = P.put x (f x) := by
  let F (x : Q) := P.put x (f x)
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      have h' : P.put x (P.get y) = y := by
        rw [← P.pp x (f x), show P.put x (f x) = P.put y (f y) from h, P.pp, P.pg]
      have e : f x = f y := by
        have he := congrArg P.get h
        simpa only [F,P.gp] using he
      have he : P.get x = P.get y := (hb x).1
        (show f (P.put x (P.get x)) = f (P.put x (P.get y)) by rw [P.pg, h', e])
      rw [← P.pg x, he, h']
    · intro y
      obtain ⟨v,hv⟩ := (hb y).2 (P.get y)
      exact ⟨P.put y v, by change f (P.put y v) = _ at hv; unfold F; rw [hv,P.pp,P.pg]⟩
  have hc' : Continuous (Equiv.ofBijective F hF) := P.put_cont continuous_id hc
  exact ⟨hc'.homeoOfEquivCompactToT2, fun _ => rfl⟩

end Block

def pair (i j : ℕ) (h : i ≠ j) : Block (I × I) where
  get x := (x i, x j)
  put x v := Function.update (Function.update x i v.1) j v.2
  cget := (continuous_apply _).prodMk (continuous_apply _)
  cput := (continuous_fst.update i continuous_snd.fst).update j continuous_snd.snd
  gp := fun x v => by simp [Function.update_of_ne h]
  pg := fun x => by simp
  pp := fun x v w => by
    funext k
    by_cases hk : k = j
    · subst k; simp
    by_cases hi : k = i
    · subst k; simp [Function.update_of_ne h]
    simp [Function.update_of_ne hk, Function.update_of_ne hi]

lemma pair_out {i j k : ℕ} (h : i ≠ j) (x : Q) (v : I × I) (hi : k ≠ i) (hj : k ≠ j) :
    (pair i j h).put x v k = x k := by
  simp [pair, Function.update_of_ne hi, Function.update_of_ne hj]

def headBlock (n : ℕ) : Block (Fin n → I) where
  get x i := x i
  put x v i := if h : i < n then v ⟨i,h⟩ else x i
  cget := continuous_pi fun _ => continuous_apply _
  cput := by
    apply continuous_pi
    intro i
    change Continuous (fun p : Q × (Fin n → I) => if h : i < n then p.2 ⟨i,h⟩ else p.1 i)
    by_cases h : i < n
    · simpa only [Function.comp_def, dif_pos h] using
        (continuous_apply (⟨i,h⟩ : Fin n)).comp
          (continuous_snd : Continuous (Prod.snd : Q × (Fin n → I) → _))
    · simpa only [Function.comp_def, dif_neg h] using
        (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Q × (Fin n → I) → _))
  gp := fun _ v => by funext i; simp
  pg := fun x => by funext i; by_cases h : i < n <;> simp [h]
  pp := fun x v w => by funext i; by_cases h : i < n <;> simp [h]

lemma headBlock_out {i n : ℕ} (hi : n ≤ i) (x : Q) (v : Fin n → I) :
    (headBlock n).put x v i = x i := dif_neg (not_lt.mpr hi)

namespace Track

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bump_fix {c v x : E} {r : ℝ} (hr : 0 < r) (h : r ≤ dist x c) :
    bump r c v x = x := by
  have h' : 1 - dist x c / r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa))
  simp [bump,gate,max_eq_left h']

lemma bump_moved {c v x : E} {r : ℝ} (hv : ‖v‖ < r) (h : bump r c v x ≠ x) :
    dist x c < r ∧ dist (bump r c v x) c < r := by
  have hr := (norm_nonneg v).trans_lt hv
  constructor
  · exact lt_of_not_ge fun hn => h (bump_fix hr hn)
  · exact lt_of_not_ge fun hn => h ((bump_bij c v hv).1 (bump_fix hr hn))

def Acc (γ : Q × I → E) (r : ℝ) (t : I) :=
  ∃ R : Q × E → E, Continuous R ∧ ∀ z : Q,
    Function.Bijective (fun x => R (z,x)) ∧ R (z, γ (z,0)) = γ (z,t) ∧
    ∀ x, R (z,x) ≠ x → (∃ s, dist x (γ (z,s)) < r) ∧ (∃ u, dist (R (z,x)) (γ (z,u)) < r)

lemma advance {γ : Q × I → E} {r : ℝ} (hc : Continuous γ) {t u : I}
    (hd : ∀ z, dist (γ (z,u)) (γ (z,t)) < r) (ht : Acc γ r t) : Acc γ r u := by
  obtain ⟨R,hR,H⟩ := ht
  let v (z : Q) := γ (z,u) - γ (z,t)
  let B (z : Q) := bump r (γ (z,t)) (v z)
  have hv (z) : ‖v z‖ < r := by simpa only [dist_eq_norm, v] using hd z
  refine ⟨fun p => B p.1 (R p), ?_, fun z => ?_⟩
  · have hr := (norm_nonneg _).trans_lt (hv 0)
    unfold B bump gate v
    fun_prop (disch := positivity)
  obtain ⟨bij,eq,mov⟩ := H z
  dsimp only
  refine ⟨(bump_bij (γ (z,t)) (v z) (hv z)).comp bij, ?_, fun x he => ?_⟩
  · rw [eq]
    simp [B,bump,gate,v]
  by_cases h : B z (R (z,x)) = R (z,x)
  · rw [h] at he ⊢
    exact mov x he
  have near := bump_moved (c := γ (z,t)) (x := R (z,x)) (hv z) h
  refine ⟨?_,t,near.2⟩
  by_cases hx : R (z,x) = x
  · exact ⟨t, by rw [← hx]; exact near.1⟩
  exact (mov x hx).1

lemma track {γ : Q × I → E} {r : ℝ} (hc : Continuous γ) (hr : 0 < r) : Acc γ r 1 := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) r hr
  have step (t u : I) (hu : dist u t < δ) (ht : Acc γ r t) : Acc γ r u := by
    apply advance hc _ ht
    intro z
    exact h (by simpa [Prod.dist_eq,max_eq_right dist_nonneg] using hu)
  have cl : IsClopen {t | Acc γ r t} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro t ht
      exact ⟨δ,hδ,fun u hu h' => ht (step u t ((dist_comm t u).trans_lt hu) h')⟩
    · apply Metric.isOpen_iff.mpr
      intro t ht
      exact ⟨δ,hδ,fun u hu => step t u hu ht⟩
  have init : Acc γ r 0 :=
    ⟨Prod.snd, continuous_snd, fun _ => ⟨Function.bijective_id,rfl,fun _ he => (he rfl).elim⟩⟩
  exact Set.eq_univ_iff_forall.mp (cl.eq_univ ⟨0,init⟩) 1

end Track

namespace Track

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Box (n : ℕ) := Fin n → I
variable {n : ℕ}

def realVec (x : Box n) : Vec n := fun i => x i

lemma vec_inj : Function.Injective (realVec (n := n)) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

lemma vec_cont : Continuous (realVec (n := n)) :=
  continuous_pi fun i => (continuous_apply i).subtype_val

lemma vec_dist (x y : Box n) : dist (realVec x) (realVec y) = dist x y := by
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y i
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist (realVec x) (realVec y) i

def compressed (r : ℝ) (x : Q) : Vec n := fun i => r+(1-2*r)*coord i x

lemma compressed_cont (r : ℝ) : Continuous (compressed (n := n) r) :=
  continuous_pi fun i => continuous_const.add (continuous_const.mul (ccoord i))

lemma cin {r : ℝ} (hr : r < 1/2) (x : Q) (i : Fin n) :
    r ≤ compressed r x i ∧ compressed r x i ≤ 1-r ∧
      |compressed r x i - coord i x| ≤ |r| := by
  have h : coord i x ∈ Icc (0 : ℝ) 1 := (x i).property
  have lo := mul_nonneg (show 0 ≤ 1-2*r by linarith) h.1
  have hi := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 1-2*r by linarith)
  unfold compressed
  refine ⟨by linarith,by linarith,?_⟩
  rw [show r+(1-2*r)*coord i x - coord i x = r*(1-2*coord i x) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [h.2],by linarith [h.1]⟩)

lemma near_mem {r : ℝ} (hr : r < 1/2) {x : Q} {v : Vec n}
    (h : dist v (compressed r x) < r) : ∃ y : Box n, realVec y = v := by
  have hi (i : Fin n) : v i ∈ Icc (0 : ℝ) 1 := by
    have hd := (dist_le_pi_dist _ _ i).trans_lt h
    rw [Real.dist_eq,abs_lt] at hd
    obtain ⟨l,u,-⟩ := cin hr x i
    exact ⟨by linarith [hd.1],by linarith [hd.2]⟩
  exact ⟨fun i => ⟨_,hi i⟩,rfl⟩

lemma near_point {r ε : ℝ} (hr : r < 1/2) (pos : 0 < r)
    (bd : ∀ x y : Q, (∀ i < n, dist (x i) (y i) ≤ 2*r) → dist x y ≤ ε)
    {x y : Q} (h : dist (realVec ((headBlock n).get x)) (compressed r y) < r) :
    dist x y ≤ ε := by
  apply bd
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  have h1 := (dist_le_pi_dist _ _ j).trans_lt h
  have h2 := (cin hr y j).2.2
  rw [abs_of_pos pos] at h2
  change dist (coord j x) (coord j y) ≤ _
  apply (dist_triangle _ (compressed r y j) _).trans
  exact (add_le_add h1.le (show dist (compressed r y j) (coord j y) ≤ r by
    rwa [Real.dist_eq])).trans (by linarith)

def flat (x : Q) : Q := Function.update x 0 0
lemma flat_base (x : Q) : flat x ∈ base := Function.update_self ..
lemma flat_eq {x : Q} (hx : x ∈ base) : flat x = x :=
  Function.update_eq_self_iff.mpr (show x 0 = 0 from hx).symm

-- Lift real tracking to cube-valued tracking, by checking both sides of the moved-set bound.
lemma box_track {r : ℝ} (hr : r < 1/2) (pos : 0 < r) (n : ℕ)
    {p : Q × I → Q} (hp : Continuous p) :
    ∃ R : Q × Box n → Box n, Continuous R ∧ ∀ z : Q,
      Function.Bijective (fun v => R (z,v)) ∧
      (∀ v, realVec v = compressed r (p (flat z,0)) →
        realVec (R (z,v)) = compressed r (p (flat z,1))) ∧
      ∀ v, R (z,v) ≠ v →
        (∃ s, dist (realVec v) (compressed r (p (flat z,s))) < r) ∧
        (∃ t, dist (realVec (R (z,v))) (compressed r (p (flat z,t))) < r) := by
  let γ : Q × I → Vec n := fun a => compressed r (p (flat a.1,a.2))
  have hc : Continuous γ := (compressed_cont _).comp
    (hp.comp ((continuous_fst.update 0 continuous_const).prodMk continuous_snd))
  obtain ⟨F,hF,H⟩ := track hc pos
  have lands (z : Q) (v : Box n) : ∃ w, realVec w = F (z,realVec v) := by
    by_cases e : F (z,realVec v) = realVec v
    · exact ⟨v,e.symm⟩
    obtain ⟨t,ht⟩ := ((H z).2.2 _ e).2
    exact near_mem hr ht
  choose R hR using lands
  refine ⟨fun a => R a.1 a.2,?_,fun z => ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_induced_rng.mpr
    change Continuous (fun a : Q × Box n => realVec (R a.1 a.2) i)
    simp_rw [hR]
    exact (continuous_apply i).comp (hF.comp
      (continuous_fst.prodMk (vec_cont.comp continuous_snd)))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro v w e
    apply vec_inj
    apply (H z).1.1
    change F (z, realVec v) = F (z, realVec w)
    change R z v = R z w at e
    rw [← hR,← hR,e]
  · intro w
    obtain ⟨u,hu⟩ := (H z).1.2 (realVec w)
    change F (z,u) = realVec w at hu
    have old : ∃ v, realVec v = u := by
      by_cases e : F (z,u) = u
      · exact ⟨w,hu.symm.trans e⟩
      obtain ⟨s,hs⟩ := ((H z).2.2 _ e).1
      exact near_mem hr hs
    obtain ⟨v,rfl⟩ := old
    exact ⟨v, vec_inj ((hR z v).trans hu)⟩
  · intro v e
    rw [hR,e]
    exact (H z).2.1
  · intro v e
    have h := (H z).2.2 (realVec v) (fun h => e (vec_inj ((hR z v).trans h)))
    rw [hR]
    exact h

def Encoding :=
  ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 0 < n → ∀ (r : ℝ), 0 < r → r < 1/4 →
    (∀ x y : Q, (∀ i < n, dist (x i) (y i) ≤ 3*r) → dist x y ≤ ε) →
    ∀ δ : ℝ, 0 < δ → ∃ (D : C(Q,Q)) (T : G),
      (∀ x v, D ((headBlock n).put x v) = D x) ∧
      (∀ q, dist (T q) q ≤ ε) ∧
      (∀ q, T q ≠ q → ∃ x ∈ base, dist q x ≤ ε) ∧
      ∀ x ∈ base, dist (D (T x)) x < δ ∧
        dist (realVec ((headBlock n).get (T x))) (compressed r x) < δ

lemma motion_of_encoding (enc : Encoding) : FaceMotion := by
  intro p hp init ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨m,d,hd,hb⟩ := prefix_test h
  let n := m+1
  let r := min (1/8 : ℝ) (d/4)
  have pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr : r < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have dr : r ≤ d/4 := min_le_right _ _
  have bd (x y : Q) (hh : ∀ i < n, dist (x i) (y i) ≤ 3*r) : dist x y ≤ ε/3 :=
    hb x y fun i hi => (hh i (Nat.lt_succ_of_lt hi)).trans (by linarith)
  have hr' : r < 1/2 := by linarith
  have near {x y : Q} (he : dist (realVec ((headBlock n).get x)) (compressed r y) < r) :
      dist x y ≤ ε/3 := near_point hr' pos
        (fun x y hh => bd x y fun i hi => (hh i hi).trans (by linarith)) he
  obtain ⟨R,hR,H⟩ := box_track hr' pos n hp
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hR) r pos
  obtain ⟨D,T,inv,small,off,code⟩ := enc _ h n (Nat.succ_pos _) r pos hr bd δ hδ
  let P := headBlock n
  obtain ⟨L,hl⟩ := P.realize (fun q => R (D q,P.get q))
    (hR.comp (D.continuous.prodMk P.cget)) (by
      intro q
      change Function.Bijective (fun v => R (D (P.put q v), P.get (P.put q v)))
      have hD : ∀ v, D (P.put q v) = D q := inv q
      simp_rw [hD,P.gp]
      exact (H (D q)).1)
  have readL (q) : P.get (L q) = R (D q,P.get q) := by rw [hl,P.gp]
  refine ⟨L*T, fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨v,hv⟩ := near_mem hr' (x := x) (v := compressed (n := n) r x)
      (by rw [dist_self]; exact pos)
    have ideal : realVec (R (x,v)) = compressed r (p (x,1)) := by
      have eq := (H x).2.1 v (by rwa [flat_eq hx,init x hx])
      rwa [flat_eq hx] at eq
    obtain ⟨h1,h2⟩ := code x hx
    rw [← hv,vec_dist] at h2
    have eq : dist (D (T x),P.get (T x)) (x,v) < δ :=
      by rw [Prod.dist_eq]; exact max_lt h1 h2
    have e : dist (realVec (P.get (L (T x)))) (compressed r (p (x,1))) < r := by
      rw [readL, ← ideal, vec_dist]
      exact hu eq
    exact (near e).trans_lt (by linarith)
  · rw [Homeomorph.mul_apply] at hq ⊢
    by_cases eq : L (T q) = T q
    · rw [eq] at hq ⊢
      obtain ⟨x,hx,he⟩ := off q hq
      refine ⟨x,hx,0,0,?_,?_⟩
      · rw [init x hx]; linarith
      · rw [init x hx]
        exact (dist_triangle _ q _).trans_lt (by linarith [small q])
    have moved : R (D (T q),P.get (T q)) ≠ P.get (T q) := by
      intro he
      apply eq
      rw [hl, he, P.pg]
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := (H (D (T q))).2.2 _ moved
    rw [← readL] at ht
    refine ⟨flat (D (T q)),flat_base _,s,t,?_,(near ht).trans_lt (by linarith)⟩
    apply (dist_triangle _ (T q) _).trans_lt
    rw [dist_comm q]
    linarith [near hs,small q]

end Track

-- Cone from the top midpoint. Work in coordinates (-1 ≤ X ≤ 1, 0 ≤ Z ≤ 1)
-- where Z is depth measured from the top. No division by radius is needed.
namespace Square

def radius (X Z : ℝ) := max (max (-X) X) Z
def arc (X Z : ℝ) := (X + radius X Z)/2 + max (X-Z) 0 - max (-X-Z) 0
def mid (r w : ℝ) := min (max w 0) r
def hor (r w : ℝ) := 2*mid r w - r
def dep (r w : ℝ) := r - max (-w) 0 - max (w-r) 0

lemma left (r w : ℝ) (hr : 0 ≤ r) (hw : w ≤ 0) :
    hor r w = -r ∧ dep r w = r+w := by
  simp only [hor, mid, dep, max_eq_right hw, min_eq_left hr, max_eq_left (neg_nonneg.mpr hw),
    max_eq_right (sub_nonpos.mpr (hw.trans hr))]
  constructor <;> ring

lemma bottom (r w : ℝ) (h : 0 ≤ w) (hw : w ≤ r) :
    hor r w = 2*w-r ∧ dep r w = r := by
  simp [hor, mid, dep, max_eq_left h, min_eq_left hw, max_eq_right (neg_nonpos.mpr h),
    max_eq_right (sub_nonpos.mpr hw)]

lemma right (r w : ℝ) (hr : 0 ≤ r) (hw : r ≤ w) :
    hor r w = r ∧ dep r w = 2*r-w := by
  simp only [hor, mid, dep, max_eq_left (hr.trans hw), min_eq_right hw,
    max_eq_right (neg_nonpos.mpr (hr.trans hw)), max_eq_left (sub_nonneg.mpr hw)]
  constructor <;> ring

lemma readL (r z : ℝ) (hz : 0 ≤ z) (hr : z ≤ r) :
    radius (-r) z = r ∧ arc (-r) z = z-r := by
  have h : radius (-r) z = r := by
    unfold radius
    rw [neg_neg, max_eq_left (show -r ≤ r by linarith), max_eq_left hr]
  refine ⟨h, ?_⟩
  unfold arc
  rw [h, neg_neg, max_eq_right (show -r-z ≤ 0 by linarith), max_eq_left (sub_nonneg.mpr hr)]
  ring

lemma readB (X z : ℝ) (hl : -X ≤ z) (hr : X ≤ z) :
    radius X z = z ∧ arc X z = (X+z)/2 := by
  have h : radius X z = z := max_eq_right (max_le hl hr)
  refine ⟨h, ?_⟩
  simp [arc, h, max_eq_right (sub_nonpos.mpr hl), max_eq_right (sub_nonpos.mpr hr)]

lemma readR (r z : ℝ) (hz : 0 ≤ z) (hr : z ≤ r) :
    radius r z = r ∧ arc r z = 2*r-z := by
  have h : radius r z = r := by
    unfold radius
    rw [max_eq_right (show -r ≤ r by linarith), max_eq_left hr]
  refine ⟨h, ?_⟩
  unfold arc
  rw [h, max_eq_left (sub_nonneg.mpr hr), max_eq_right (show -r-z ≤ 0 by linarith)]
  ring

lemma read (X z : ℝ) (hz : 0 ≤ z) :
    arc X z ∈ Icc (-radius X z) (2*radius X z) ∧
    hor (radius X z) (arc X z) = X ∧ dep (radius X z) (arc X z) = z := by
  rcases le_total z (-X) with h|h
  · have e := readL (-X) z hz h
    rw [neg_neg] at e
    rw [e.1,e.2]
    obtain ⟨a,b⟩ := left (-X) (z - -X) (by linarith) (by linarith)
    rw [a,b,mem_Icc]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  rcases le_total X z with k|k
  · obtain ⟨a,b⟩ := readB X z h k
    rw [a,b]
    obtain ⟨c,d⟩ := bottom z ((X+z)/2) (by linarith) (by linarith)
    rw [c,d,mem_Icc]
    refine ⟨⟨?_,?_⟩,?_,rfl⟩ <;> linarith
  obtain ⟨a,b⟩ := readR X z hz k
  rw [a,b]
  obtain ⟨c,d⟩ := right X (2*X-z) (by linarith) (by linarith)
  rw [c,d,mem_Icc]
  refine ⟨⟨?_,?_⟩,rfl,?_⟩ <;> linarith

lemma write (r w : ℝ) (hr : 0 ≤ r) (hw : w ∈ Icc (-r) (2*r)) :
    hor r w ∈ Icc (-r) r ∧ dep r w ∈ Icc 0 r ∧
    radius (hor r w) (dep r w) = r ∧ arc (hor r w) (dep r w) = w := by
  obtain ⟨h₁,h₂⟩ := hw
  rcases le_total w 0 with h|h
  · obtain ⟨a,b⟩ := left r w hr h
    rw [a,b]
    obtain ⟨u,v⟩ := readL r (r+w) (by linarith) (by linarith)
    rw [u,v,mem_Icc,mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl,?_⟩ <;> linarith
  rcases le_total w r with k|k
  · obtain ⟨a,b⟩ := bottom r w h k
    rw [a,b]
    obtain ⟨u,v⟩ := readB (2*w-r) r (by linarith) (by linarith)
    rw [u,v,mem_Icc,mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl,?_⟩ <;> linarith
  obtain ⟨a,b⟩ := right r w hr k
  rw [a,b]
  obtain ⟨u,v⟩ := readR r (2*r-w) (by linarith) (by linarith)
  rw [u,v,mem_Icc,mem_Icc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl,?_⟩ <;> linarith

def pl (a b r w : ℝ) :=
  a*r - (a+1)*max (-w) 0 + (b-a)*mid r w + (2-b)*max (w-r) 0

structure Good (a b : ℝ) : Prop where
  lo : -1 < a
  lt : a < b
  hi : b < 2

lemma split_w (r w : ℝ) (hr : 0 ≤ r) :
    w = mid r w + max (w-r) 0 - max (-w) 0 := by
  unfold mid
  rcases le_total w 0 with h|h
  · rw [max_eq_right h, min_eq_left hr, max_eq_left (neg_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr (h.trans hr))]
    ring
  rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  rcases le_total w r with k|k
  · rw [min_eq_left k, max_eq_right (sub_nonpos.mpr k)]
    ring
  rw [min_eq_right k, max_eq_left (sub_nonneg.mpr k)]
  ring

lemma mono {a b r : ℝ} (good : Good a b) (hr : 0 ≤ r) : StrictMono (pl a b r) := by
  intro x y h
  have h1 : max (-y) 0 ≤ max (-x) 0 := max_le_max (neg_le_neg h.le) le_rfl
  have h2 : mid r x ≤ mid r y := min_le_min (max_le_max h.le le_rfl) le_rfl
  have h3 : max (x-r) 0 ≤ max (y-r) 0 := max_le_max (sub_le_sub h.le (le_refl r)) le_rfl
  have p : 0 < a+1 := by linarith [good.lo]
  have q := sub_pos.mpr good.lt
  have u := sub_pos.mpr good.hi
  have h1' := mul_le_mul_of_nonneg_left h1 p.le
  have h2' := mul_le_mul_of_nonneg_left h2 q.le
  have h3' := mul_le_mul_of_nonneg_left h3 u.le
  unfold pl
  rcases h1.eq_or_lt with e|e
  · rcases h2.eq_or_lt with f|f
    · have k := lt_of_le_of_ne h3 (by
        intro he
        linarith [split_w r x hr, split_w r y hr])
      linarith [mul_lt_mul_of_pos_left k u]
    · linarith [mul_lt_mul_of_pos_left f q]
  · linarith [mul_lt_mul_of_pos_left e p]

lemma ends (a b r : ℝ) (hr : 0 ≤ r) :
    pl a b r (-r) = -r ∧ pl a b r (2*r) = 2*r := by
  unfold pl mid
  constructor
  · rw [neg_neg, max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), min_eq_left hr,
      max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (show -(2*r) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 2*r by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring

lemma onto (a b r : ℝ) (hr : 0 ≤ r) :
    Icc (-r) (2*r) ⊆ pl a b r '' Icc (-r) (2*r) := by
  have hc : Continuous (pl a b r) := by unfold pl mid; fun_prop
  have e := intermediate_value_Icc (show -r ≤ 2*r by linarith) hc.continuousOn
  rwa [(ends a b r hr).1, (ends a b r hr).2] at e

def move (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := radius p.1 p.2
  let w := pl a b r (arc p.1 p.2)
  (hor r w, dep r w)

def box := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma bounds {p : ℝ × ℝ} (hp : p ∈ box) : radius p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨hp.2.1.trans (le_max_right _ _),
   max_le (max_le (by linarith [hp.1.1]) hp.1.2) hp.2.2⟩

lemma info {a b : ℝ} (good : Good a b) {p : ℝ × ℝ} (hp : p ∈ box) :
    move a b p ∈ box ∧
    radius (move a b p).1 (move a b p).2 = radius p.1 p.2 ∧
    arc (move a b p).1 (move a b p).2 = pl a b (radius p.1 p.2) (arc p.1 p.2) := by
  obtain ⟨hr,h1⟩ := bounds hp
  obtain ⟨hw,-⟩ := read p.1 p.2 hp.2.1
  obtain ⟨l,u⟩ := ends a b _ hr
  have hw' := (mono good hr).monotone
  obtain ⟨x,z,e⟩ := write _ _ hr (show pl a b (radius p.1 p.2) (arc p.1 p.2) ∈
      Icc (-radius p.1 p.2) (2*radius p.1 p.2) from
      ⟨l.ge.trans (hw' hw.1), (hw' hw.2).trans u.le⟩)
  exact ⟨⟨⟨(neg_le_neg h1).trans x.1, x.2.trans h1⟩, z.1, z.2.trans h1⟩,e⟩

lemma unique {p q : ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (hr : radius p.1 p.2 = radius q.1 q.2) (hw : arc p.1 p.2 = arc q.1 q.2) : p = q := by
  obtain ⟨-,hx,hz⟩ := read p.1 p.2 hp.2.1
  obtain ⟨-,hx',hz'⟩ := read q.1 q.2 hq.2.1
  rw [hr,hw] at hx hz
  exact Prod.ext (hx.symm.trans hx') (hz.symm.trans hz')

lemma bij {a b : ℝ} (good : Good a b) : BijOn (move a b) box box := by
  refine ⟨fun p hp => (info good hp).1, ?_, ?_⟩
  · intro p hp q hq e
    obtain ⟨-,hr,hw⟩ := info good hp
    obtain ⟨-,hr',hw'⟩ := info good hq
    rw [e,hr'] at hr
    rw [e,hw',hr] at hw
    exact unique hp hq hr.symm ((mono good (bounds hp).1).injective hw.symm)
  · intro p hp
    obtain ⟨h,h'⟩ := bounds hp
    obtain ⟨w,hw,e⟩ := onto a b _ h (read p.1 p.2 hp.2.1).1
    obtain ⟨x,z,hr,ha⟩ := write _ w h hw
    let q := (hor (radius p.1 p.2) w, dep (radius p.1 p.2) w)
    have hq : q ∈ box := ⟨⟨(neg_le_neg h').trans x.1, x.2.trans h'⟩,z.1,z.2.trans h'⟩
    obtain ⟨hm,hmr,hma⟩ := info good hq
    refine ⟨q,hq,unique hm hp (hmr.trans hr) ?_⟩
    change radius q.1 q.2 = _ at hr
    change arc q.1 q.2 = _ at ha
    rw [hma,hr,ha,e]

lemma top (a b X : ℝ) : move a b (X,0) = (X,0) := by
  rcases le_total X 0 with hx|hx
  · have h := readL (-X) 0 le_rfl (by linarith)
    rw [neg_neg,zero_sub] at h
    have e := ends a b (-X) (by linarith)
    change (hor (radius X 0) (pl a b (radius X 0) (arc X 0)),
      dep (radius X 0) (pl a b (radius X 0) (arc X 0))) = _
    rw [h.1,h.2,e.1]
    obtain ⟨u,v⟩ := left (-X) (- -X) (by linarith) (by linarith)
    rw [u,v,neg_neg,neg_add_cancel]
  obtain ⟨u,v⟩ := readR X 0 le_rfl hx
  rw [sub_zero] at v
  change (hor (radius X 0) (pl a b (radius X 0) (arc X 0)),
    dep (radius X 0) (pl a b (radius X 0) (arc X 0))) = _
  rw [u,v,(ends a b X hx).2]
  obtain ⟨i,j⟩ := right X (2*X) hx (by linarith)
  rw [i,j,sub_self]

lemma edge (a b x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    move a b (2*x-1,1) = (hor 1 (a+(b-a)*x), dep 1 (a+(b-a)*x)) := by
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨u,v⟩ := readB (2*x-1) 1 (by linarith) (by linarith)
  have e : pl a b 1 x = a+(b-a)*x := by
    simp [pl,mid,max_eq_left hl,min_eq_left hr,max_eq_right (neg_nonpos.mpr hl),
      max_eq_right (sub_nonpos.mpr hr)]
  simp only [move,u,v,show (2*x-1+1)/2 = x by ring,e]

lemma move_cont {X : Type} [TopologicalSpace X] {a b : X → ℝ} {p : X → ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p) :
    Continuous (fun x => move (a x) (b x) (p x)) := by
  have hr : Continuous (fun x => radius (p x).1 (p x).2) := by unfold radius; fun_prop
  have hw : Continuous (fun x => arc (p x).1 (p x).2) := by unfold arc; fun_prop
  have hpl : Continuous (fun x => pl (a x) (b x) (radius (p x).1 (p x).2)
      (arc (p x).1 (p x).2)) := by unfold pl mid; fun_prop
  exact ((continuous_const.mul ((hpl.max continuous_const).min hr)).sub hr).prodMk
    ((hr.sub (hpl.neg.max continuous_const)).sub ((hpl.sub hr).max continuous_const))

abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

lemma clip_val {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : (clip x : ℝ) = x := by
  rw [clip, projIcc_of_mem _ h]

def encode (c : ℝ) (x : I × I) : ℝ × ℝ := (2*(x.1 : ℝ)-1, 1-(x.2 : ℝ)/c)
def decode (c : ℝ) (x : ℝ × ℝ) : I × I := (clip ((x.1+1)/2), clip (c*(1-x.2)))

variable {c a b : ℝ}

lemma encode_mem (hc : 0 < c) {p : I × I} (hp : (p.2 : ℝ) ≤ c) : encode c p ∈ box := by
  have h := div_le_one_of_le₀ hp hc.le
  have hn := div_nonneg p.2.property.1 hc.le
  unfold box encode
  exact ⟨⟨by dsimp; linarith [p.1.property.1], by dsimp; linarith [p.1.property.2]⟩,
    sub_nonneg.mpr h, sub_le_self _ hn⟩

lemma decode_info (hc : 0 < c) (hc' : c ≤ 1) {q : ℝ × ℝ} (hq : q ∈ box) :
    ((decode c q).1 : ℝ) = (q.1+1)/2 ∧ ((decode c q).2 : ℝ) = c*(1-q.2) ∧
    ((decode c q).2 : ℝ) ≤ c ∧ encode c (decode c q) = q := by
  have h : c*(1-q.2) ≤ c := mul_le_of_le_one_right hc.le (sub_le_self _ hq.2.1)
  have hx : ((decode c q).1 : ℝ) = (q.1+1)/2 :=
    clip_val ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hy : ((decode c q).2 : ℝ) = c*(1-q.2) :=
    clip_val ⟨mul_nonneg hc.le (sub_nonneg.mpr hq.2.2), h.trans hc'⟩
  refine ⟨hx, hy, hy.le.trans h, ?_⟩
  unfold encode
  rw [hx,hy,mul_div_cancel_left₀ _ hc.ne']
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

lemma decode_encode (hc : 0 < c) (p : I × I) : decode c (encode c p) = p := by
  have e : c*(1-(1-(p.2 : ℝ)/c)) = (p.2 : ℝ) := by field_simp; ring
  simp only [decode,encode,show (2*(p.1 : ℝ)-1+1)/2 = (p.1 : ℝ) by ring, e]
  exact Prod.ext (Subtype.ext (clip_val p.1.property)) (Subtype.ext (clip_val p.2.property))

def strip (a b c : ℝ) (p : I × I) :=
  if (p.2 : ℝ) ≤ c then decode c (move a b (encode c p)) else p

lemma strip_in (good : Good a b) (hc : 0 < c) (hc' : c ≤ 1) {p : I × I}
    (hp : (p.2 : ℝ) ≤ c) : ((strip a b c p).2 : ℝ) ≤ c ∧
      encode c (strip a b c p) = move a b (encode c p) := by
  rw [strip, if_pos hp]
  exact (decode_info hc hc' (info good (encode_mem hc hp)).1).2.2

lemma strip_bij (good : Good a b) (hc : 0 < c) (hc' : c ≤ 1) :
    Function.Bijective (strip a b c) := by
  constructor
  · intro p q he
    by_cases hp : (p.2 : ℝ) ≤ c
    · have h := strip_in good hc hc' hp
      rw [he] at h
      have hq : (q.2 : ℝ) ≤ c := by
        by_contra hn
        exact hn (by simpa [strip, hn] using h.1)
      rw [(strip_in good hc hc' hq).2] at h
      have e := (bij good).injOn (encode_mem hc hp) (encode_mem hc hq) h.2.symm
      simpa only [decode_encode hc] using congrArg (decode c) e
    · rw [strip, if_neg hp] at he
      by_cases hq : (q.2 : ℝ) ≤ c
      · exact (hp (by rw [he]; exact (strip_in good hc hc' hq).1)).elim
      simpa [strip, hq] using he
  · intro p
    by_cases hp : (p.2 : ℝ) ≤ c
    · obtain ⟨q,hq,e⟩ := (bij good).surjOn (encode_mem hc hp)
      obtain ⟨h1,h2⟩ := (decode_info hc hc' hq).2.2
      exact ⟨decode c q, by rw [strip, if_pos h1,h2,e,decode_encode hc]⟩
    exact ⟨p, if_neg hp⟩

lemma strip_cont {Y : Type} [TopologicalSpace Y] {a b : Y → ℝ} {p : Y → I × I}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p) (hc : 0 < c) :
    Continuous (fun y => strip (a y) (b y) c (p y)) := by
  have he : Continuous (fun y => encode c (p y)) := by unfold encode; fun_prop
  have hd : Continuous (decode c) := by unfold decode clip; fun_prop
  apply (hd.comp (move_cont ha hb he)).if_le hp hp.snd.subtype_val continuous_const
  intro y hy
  change ((p y).2 : ℝ) = c at hy
  have e : move (a y) (b y) (encode c (p y)) = encode c (p y) := by
    unfold encode
    rw [hy, div_self hc.ne', sub_self, top]
  exact (congrArg (decode c) e).trans (decode_encode hc _)

end Square

namespace Square

lemma pl_bound {r w a b d : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (-r) (2*r))
    (ha : |a| ≤ d) (hb : |b-1| ≤ d) : |pl a b r w - w| ≤ d := by
  let u := r - max (-w) 0 - mid r w
  let v := mid r w - max (w-r) 0
  have hn : 0 ≤ u ∧ 0 ≤ v := by
    unfold u v mid
    obtain ⟨l,h⟩ := hw
    obtain ⟨h₁,h₂⟩ := hr
    rcases le_total w 0 with e|e
    · rw [max_eq_right e, min_eq_left h₁, max_eq_left (neg_nonneg.mpr e),
        max_eq_right (sub_nonpos.mpr (e.trans h₁))]
      constructor <;> linarith
    rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)]
    rcases le_total w r with f|f
    · rw [min_eq_left f,max_eq_right (sub_nonpos.mpr f)]
      constructor <;> linarith
    rw [min_eq_right f,max_eq_left (sub_nonneg.mpr f)]
    constructor <;> linarith
  have huv : u+v ≤ 1 := by
    unfold u v
    linarith [hr.2,le_max_right (-w) 0,le_max_right (w-r) 0]
  have e : pl a b r w - w = a*u+(b-1)*v := by
    unfold pl u v
    linear_combination -(split_w r w hr.1)
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg hn.2]
  exact (add_le_add (mul_le_mul_of_nonneg_right ha hn.1)
    (mul_le_mul_of_nonneg_right hb hn.2)).trans
    (by rw [← mul_add]; exact mul_le_of_le_one_right ((abs_nonneg _).trans ha) huv)

lemma move_diff {a b d : ℝ} (ha : |a| ≤ d) (hb : |b-1| ≤ d)
    {p : ℝ × ℝ} (hp : p ∈ box) : |(move a b p).1 - p.1| ≤ 2*d := by
  let r := radius p.1 p.2
  let w := arc p.1 p.2
  let w' := pl a b r w
  obtain ⟨hw,hx,-⟩ := read p.1 p.2 hp.2.1
  have h : |mid r w' - mid r w| ≤ d :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      ((abs_max_sub_max_le_abs _ _ _).trans (pl_bound (bounds hp) hw ha hb))
      (by rw [sub_self,abs_zero]; exact (abs_nonneg _).trans ha))
  change |hor r w' - p.1| ≤ _
  have e : hor r w' - p.1 = 2*(mid r w'-mid r w) := by
    change 2*mid r w-r = p.1 at hx
    unfold hor
    linarith
  rw [e,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma strip_diff {a b c d : ℝ} (good : Good a b) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : |a| ≤ d) (hb : |b-1| ≤ d) (p : I × I) :
    dist (strip a b c p).1 p.1 ≤ d := by
  by_cases hp : (p.2 : ℝ) ≤ c
  · have e := (strip_in good hc hc' hp).2
    have h := move_diff ha hb (encode_mem hc hp)
    rw [← e] at h
    change |2*((strip a b c p).1 : ℝ)-1-(2*(p.1 : ℝ)-1)| ≤ _ at h
    rw [Subtype.dist_eq, Real.dist_eq,abs_le]
    rw [abs_le] at h
    constructor <;> linarith [h.1,h.2]
  rw [strip, if_neg hp, dist_self]
  exact (abs_nonneg _).trans ha

lemma strip_edge {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) {a b : ℝ} (good : Good a b)
    (x : I) :
    ((strip a b c (x,0)).1 : ℝ) = (hor 1 (a+(b-a)*x)+1)/2 ∧
    ((strip a b c (x,0)).2 : ℝ) = c*(1-dep 1 (a+(b-a)*x)) := by
  have h : (((x,(0 : I)) : I × I).2 : ℝ) ≤ c := hc.le
  obtain ⟨h1,h2,-⟩ := decode_info hc hc' (info good (encode_mem hc h)).1
  have e : encode c (x,0) = (2*(x : ℝ)-1,1) := by simp [encode]
  rw [e,edge a b _ x.property] at h1 h2
  rw [strip,if_pos h,e,edge a b _ x.property]
  exact ⟨h1,h2⟩

lemma strip_bottom {a b c : ℝ} (good : Good a b) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (x : I) :
    ((strip a b c (x,0)).1 : ℝ) = a+(b-a)*x ∧ (strip a b c (x,0)).2 = 0 := by
  obtain ⟨u,v⟩ := strip_edge hc hc' good x
  have h := sub_nonneg.mpr good.lt.le
  obtain ⟨e,f⟩ := bottom 1 (a+(b-a)*x)
    (add_nonneg ha (mul_nonneg h x.property.1))
    (by linarith [mul_le_mul_of_nonneg_left x.property.2 h])
  rw [e] at u
  rw [f] at v
  exact ⟨by linarith, Subtype.ext (by change ((strip a b c (x,0)).2 : ℝ) = 0; linarith)⟩

end Square

def Low (c : ℝ) (g : G) :=
  (∀ x, c < coord 0 x → g x = x) ∧
  (∀ x, coord 0 x ≤ c → coord 0 (g x) ≤ c)

lemma Low.mul {c : ℝ} (hf : Low c g) (hg : Low c h) : Low c (g*h) := by
  constructor
  · intro x hx
    rw [Homeomorph.mul_apply,hg.1 x hx,hf.1 x hx]
  exact fun x hx => hf.2 _ (hg.2 x hx)

lemma tile {i : ℕ} (hi : i ≠ 0) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    {a b : Q → ℝ} (ha : Continuous a) (hb : Continuous b)
    (good : ∀ q, Square.Good (a q) (b q))
    (indep : ∀ q v, a ((pair i 0 hi).put q v) = a q ∧ b ((pair i 0 hi).put q v) = b q) :
    ∃ g : G, Low c g ∧ (∀ q j, j ≠ 0 → j ≠ i → g q j = q j) ∧
      ∀ q, (g q i,g q 0) = Square.strip (a q) (b q) c (q i,q 0) := by
  let P := pair i 0 hi
  obtain ⟨g,hg⟩ := P.realize (fun x => Square.strip (a x) (b x) c (P.get x))
    (Square.strip_cont ha hb P.cget hc) (by
      intro x
      have e (v) := (indep x v).1
      have f (v) := (indep x v).2
      change ∀ v, a (P.put x v) = a x at e
      change ∀ v, b (P.put x v) = b x at f
      simp_rw [e,f,P.gp]
      exact Square.strip_bij (good x) hc hc')
  have eq (x) : P.get (g x) = Square.strip (a x) (b x) c (P.get x) := by rw [hg,P.gp]
  refine ⟨g, ⟨?_,?_⟩, ?_, eq⟩
  · intro x hx
    have h : ¬((P.get x).2 : ℝ) ≤ c := not_le.mpr hx
    rw [hg, Square.strip, if_neg h, P.pg]
  · intro x hx
    change ((P.get (g x)).2 : ℝ) ≤ c
    rw [eq]
    exact (Square.strip_in (good x) hc hc' (p := P.get x) hx).1
  · intro x j hj hji
    rw [hg]
    exact pair_out hi x _ hji hj

-- Independent horizontal instructions preserve the common bottom.
lemma tile_many (s : Finset ℕ) (c : ℝ) (R : ℕ → Q → I → Prop)
    (D : ℕ → I → I → Prop)
    (stable : ∀ i ∈ s, ∀ x y : Q, (∀ j, j ≠ 0 → j ∉ s → x j = y j) →
      x i = y i → ∀ v, R i x v → R i y v)
    (each : ∀ i ∈ s, i ≠ 0 ∧ ∃ g : G, Low c g ∧
      (∀ x j, j ≠ 0 → j ≠ i → g x j = x j) ∧ (∀ x, D i (x i) (g x i)) ∧
      ∀ x ∈ base, g x ∈ base ∧ R i x (g x i)) :
    ∃ g : G, Low c g ∧ (∀ x j, j ≠ 0 → j ∉ s → g x j = x j) ∧
      (∀ x i, i ∈ s → D i (x i) (g x i)) ∧ (∀ x ∈ base, g x ∈ base ∧
        ∀ i ∈ s, R i x (g x i)) := by
  classical
  suffices H : ∀ t : Finset ℕ, t ⊆ s → ∃ g : G, Low c g ∧
      (∀ x j, j ≠ 0 → j ∉ t → g x j = x j) ∧
      (∀ x i, i ∈ t → D i (x i) (g x i)) ∧ (∀ x ∈ base, g x ∈ base ∧
        ∀ i ∈ t, R i x (g x i)) from H s (Finset.Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1,⟨fun _ _ => rfl, fun _ h => h⟩,fun _ _ _ _ => rfl, ?_, ?_⟩
    · simp
    · exact fun _ hx => ⟨hx,by simp⟩
  | @insert i t hi ih =>
    intro sub
    have ins : i ∈ s := sub (Finset.mem_insert_self _ _)
    have st : t ⊆ s := fun _ h => sub (Finset.mem_insert_of_mem h)
    obtain ⟨g,hg,off,distg,bot⟩ := ih st
    obtain ⟨ne,f,hf,out,distf,bf⟩ := each i ins
    refine ⟨f*g,hf.mul hg,?_,?_,?_⟩
    · intro x j hj hn
      simp only [Finset.mem_insert,not_or] at hn
      rw [Homeomorph.mul_apply,out _ _ hj hn.1,off _ _ hj hn.2]
    · intro x j hj
      rw [Homeomorph.mul_apply]
      by_cases h : j = i
      · subst j
        exact (show D i (x i) (f (g x) i) by
          have hh := distf (g x)
          rwa [off x i ne hi] at hh)
      have k := (Finset.mem_insert.mp hj).resolve_left h
      rw [out _ _ (each j (st k)).1 h]
      exact distg x j k
    · intro x hx
      obtain ⟨hx',gR⟩ := bot x hx
      obtain ⟨hx'',fR⟩ := bf _ hx'
      refine ⟨hx'',fun j hj => ?_⟩
      rw [Homeomorph.mul_apply]
      by_cases h : j = i
      · subst j
        exact stable _ ins (g x) x (fun j hj hn => off _ _ hj (mt (@st j) hn))
          (off x i ne hi) _ fR
      have k := (Finset.mem_insert.mp hj).resolve_left h
      rw [out _ _ (each j (st k)).1 h]
      exact gR j k

namespace Track
open Square

def coded (N : ℕ) (q : Q) : Q :=
  fun i => if i = 0 then 0 else clip (3*coord (N+i) q - 1)

lemma coded_cont (N : ℕ) : Continuous (coded N) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [coded,if_pos hi]
    exact continuous_const
  simp only [coded,if_neg hi]
  unfold clip coord
  fun_prop

lemma coded_err {x : I} {v η : ℝ} (h : |v-((x : ℝ)+1)/3| ≤ η) :
    dist (clip (3*v-1)) x ≤ 3*η := by
  have hx : (x : ℝ) ∈ Icc (0 : ℝ) 1 := x.property
  have he : |3*v-1-(x : ℝ)| ≤ 3*η := by
    rw [show 3*v-1-(x : ℝ) = 3*(v-((x : ℝ)+1)/3) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h0 := (abs_nonneg _).trans he
  rw [Subtype.dist_eq, Real.dist_eq]
  calc
    _ = |(clip (3*v-1) : ℝ) - (clip x : ℝ)| := by rw [clip_val hx]
    _ ≤ _ := by
      unfold clip
      rw [coe_projIcc, coe_projIcc]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ he))) <;>
        simpa only [sub_self, abs_zero] using h0

lemma memorize {N M : ℕ} (hm : M ≤ N) {c η : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (he : 0 < η) (he' : η < 1/4) :
    ∃ g : G, Low c g ∧ (∀ x j, j ≠ 0 → j ∉ Finset.Ico (N+1) (N+M+1) → g x j = x j) ∧
      ∀ x ∈ base, g x ∈ base ∧ ∀ i, 0 < i → i ≤ M →
        |coord (N+i) (g x) - (coord i x + 1)/3| ≤ η := by
  let s := Finset.Ico (N+1) (N+M+1)
  let m (j : ℕ) (x : Q) := (coord (j-N) x + 1)/3
  let R (j : ℕ) (x : Q) (v : I) := |(v : ℝ) - m j x| ≤ η
  have idx (j) (hj : j ∈ s) : N < j ∧ j ≤ N+M := by
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hj
    omega
  have stable : ∀ j ∈ s, ∀ x y : Q, (∀ k, k ≠ 0 → k ∉ s → x k = y k) →
      x j = y j → ∀ v, R j x v → R j y v := by
    intro j hj x y same _ v hv
    obtain ⟨l,u⟩ := idx j hj
    have h := same (j-N) (by omega) (fun hs => by have := idx _ hs; omega)
    simpa only [R,m,coord,h] using hv
  have each (j) (hj : j ∈ s) : j ≠ 0 ∧ ∃ g : G, Low c g ∧
      (∀ x k, k ≠ 0 → k ≠ j → g x k = x k) ∧
      (∀ _x : Q, True) ∧ ∀ x ∈ base, g x ∈ base ∧ R j x (g x j) := by
    obtain ⟨l,u⟩ := idx j hj
    have hj0 : j ≠ 0 := by omega
    have cm : Continuous (m j) := ((ccoord _).add continuous_const).div_const _
    have interval (x) : 1/3 ≤ m j x ∧ m j x ≤ 2/3 := by
      have hx : coord (j-N) x ∈ Icc (0 : ℝ) 1 := (x (j-N)).property
      unfold m
      constructor <;> linarith [hx.1,hx.2]
    have good (x) : Good (m j x-η) (m j x+η) := by
      obtain ⟨h1,h2⟩ := interval x
      constructor <;> linarith
    have indep (x) (v : I × I) : m j ((pair j 0 hj0).put x v) = m j x := by
      unfold m coord
      rw [pair_out hj0 x v (by omega) (by omega)]
    obtain ⟨g,hg,ho,hb⟩ := tile hj0 hc hc' (cm.sub continuous_const)
      (cm.add continuous_const) good (fun x v => by simp [indep])
    refine ⟨hj0,g,hg,ho,fun _ => trivial,fun x hx => ?_⟩
    have eq := hb x
    change x 0 = 0 at hx
    rw [hx] at eq
    obtain ⟨h1,h2⟩ := interval x
    have hs := strip_bottom (good x) hc hc' (by linarith) (by linarith) (x j)
    change (g x j, g x 0) = strip (m j x - η) (m j x + η) c (x j, 0) at eq
    rw [← eq] at hs
    refine ⟨hs.2, ?_⟩
    have hval : coord j (g x) = m j x-η+(m j x+η-(m j x-η))*(x j : ℝ) := hs.1
    change |coord j (g x) - m j x| ≤ η
    rw [hval,abs_le]
    have h3 := mul_nonneg he.le (x j).property.1
    have h4 := mul_le_mul_of_nonneg_left (x j).property.2 he.le
    constructor <;> linarith
  obtain ⟨g,hg,ho,-,hR⟩ := tile_many s c R (fun _ _ _ => True) stable each
  refine ⟨g,hg,ho,fun x hx => ⟨(hR x hx).1,fun i hi hm' => ?_⟩⟩
  have hj : N+i ∈ s := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  simpa only [R,m,coord,Nat.add_sub_cancel_left] using (hR x hx).2 _ hj

lemma compress_low (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1/4) :
    ∃ g : G, Low (3*r) g ∧ (∀ x j, j ≠ 0 → n ≤ j → g x j = x j) ∧
      (∀ x j, 0 < j → j < n → dist (g x j) (x j) ≤ r) ∧
      ∀ x ∈ base, g x ∈ base ∧ ∀ j, 0 < j → j < n →
        coord j (g x) = r+(1-2*r)*coord j x := by
  let s := Finset.Ico 1 n
  let R (j : ℕ) (x : Q) (v : I) := (v : ℝ) = r+(1-2*r)*coord j x
  have stable : ∀ j ∈ s, ∀ x y : Q, (∀ k, k ≠ 0 → k ∉ s → x k = y k) →
      x j = y j → ∀ v, R j x v → R j y v := by
    intro j _ x y _ same v hv
    simpa only [R,coord,same] using hv
  have each (j) (hj : j ∈ s) : j ≠ 0 ∧ ∃ g : G, Low (3*r) g ∧
      (∀ x k, k ≠ 0 → k ≠ j → g x k = x k) ∧
      (∀ x, dist (g x j) (x j) ≤ r) ∧ ∀ x ∈ base, g x ∈ base ∧ R j x (g x j) := by
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hj).1
    have good : Good r (1-r) := by constructor <;> linarith
    have hc : 0 < 3*r := by positivity
    have hc' : 3*r ≤ 1 := by linarith
    obtain ⟨g,hg,ho,hb⟩ := tile hj0 hc hc' continuous_const continuous_const
      (fun _ => good) (fun _ _ => ⟨rfl,rfl⟩)
    refine ⟨hj0,g,hg,ho,fun x => ?_,fun x hx => ?_⟩
    · have hd := strip_diff good hc hc' (abs_of_pos hr).le
        (by rw [abs_le]; constructor <;> linarith) (x j,x 0)
      rwa [← hb x] at hd
    · have eq := hb x
      change x 0 = 0 at hx
      rw [hx] at eq
      have hs := strip_bottom good hc hc' hr.le (by linarith) (x j)
      rw [← eq, show 1-r-r = 1-2*r by ring] at hs
      exact ⟨hs.2,hs.1⟩
  obtain ⟨g,hg,ho,hd,hR⟩ := tile_many s (3*r) R (fun _ u v => dist v u ≤ r) stable each
  refine ⟨g,hg,fun x j hj hn => ho x j hj ?_, fun x j hj hn => hd x j
    (Finset.mem_Ico.mpr ⟨hj,hn⟩),fun x hx =>
      ⟨(hR x hx).1, fun j hj hn => (hR x hx).2 j (Finset.mem_Ico.mpr ⟨hj,hn⟩)⟩⟩
  exact fun he => hn.not_gt (Finset.mem_Ico.mp he).2

lemma lift_low (j : ℕ) (hj : 0 < j) {r δ : ℝ} (hr : 0 < r) (hr' : r < 1/4)
    (hδ : 0 < δ) :
    ∃ g : G, Low (3*r) g ∧ (∀ x k, k ≠ 0 → k ≠ j → g x k = x k) ∧
      ∀ x ∈ base, |coord 0 (g x)-r| < δ := by
  let η := min (1/6 : ℝ) (δ/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hδ)
  have hi : η ≤ 1/6 := min_le_left _ _
  have hηδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let a := -1/3-η
  let b := -1/3+η
  have good : Good a b := by unfold a b; constructor <;> linarith
  have hc : 0 < 3*r := by positivity
  have hc' : 3*r ≤ 1 := by linarith
  obtain ⟨g,hg,ho,hb⟩ := tile hj.ne' hc hc' continuous_const continuous_const
    (fun _ => good) (fun _ _ => ⟨rfl,rfl⟩)
  refine ⟨g,hg,ho,fun x hx => ?_⟩
  have eq := hb x
  change x 0 = 0 at hx
  rw [hx] at eq
  let w := a+(b-a)*(x j : ℝ)
  have h1 : a ≤ w := le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr good.lt.le) (x j).property.1)
  have h2 : w ≤ b := by
    unfold w
    linarith [mul_le_mul_of_nonneg_left (x j).property.2 (sub_nonneg.mpr good.lt.le)]
  have h3 : w ≤ 0 := h2.trans (by unfold b; linarith)
  have e := (strip_edge hc hc' good (x j)).2
  rw [← eq, (Square.left 1 w zero_le_one h3).2] at e
  change coord 0 (g x) = 3*r*(1-(1+w)) at e
  rw [e,show 3*r*(1-(1+w))-r = -(3*r)*(w+1/3) by ring,abs_mul,abs_neg,abs_of_pos hc]
  have he : |w+1/3| ≤ η := by
    unfold a at h1
    unfold b at h2
    rw [abs_le]
    constructor <;> linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans_lt (he.trans_lt hηδ)

lemma encoding : Encoding := by
  intro ε _ n hn r hr hr' bd δ hδ
  obtain ⟨M,d,hd,H⟩ := prefix_test (half_pos hδ)
  let N := n+M
  let j := N+M+1
  have hN : M ≤ N := by unfold N; omega
  have hNn : n ≤ N := by unfold N; omega
  have jn : N < j := by unfold j; omega
  let η := min (1/8 : ℝ) (d/3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hc : 0 < 3*r := by positivity
  obtain ⟨A,hA,oa,ba⟩ := memorize hN hc (by linarith) hη hη'
  obtain ⟨B,hB,ob,db,bb⟩ := compress_low n hr hr'
  obtain ⟨C,hC,oc,bc⟩ := lift_low j (by omega) hr hr' hδ
  let T := C*(B*A)
  have low : Low (3*r) T := hC.mul (hB.mul hA)
  have eq (x) (i : ℕ) (hi : 0 < i) (hin : i < n) : T x i = B (A x) i := by
    exact oc _ i hi.ne' (by omega)
  have sa (x) (i : ℕ) (hi : 0 < i) (hin : i < n) : A x i = x i :=
    oa x i hi.ne' (fun h => by have := (Finset.mem_Ico.mp h).1; omega)
  refine ⟨⟨coded N, coded_cont _⟩,T,?_,?_,?_,?_⟩
  · intro x v
    funext i
    change coded N ((headBlock n).put x v) i = coded N x i
    unfold coded coord
    rw [headBlock_out (show n ≤ N+i by omega)]
  · intro x
    apply bd
    intro i hi
    by_cases h : i = 0
    · subst i
      rcases lt_or_ge (3*r) (coord 0 x) with h|h
      · rw [low.1 x h,dist_self]
        exact hc.le
      rw [Subtype.dist_eq, Real.dist_eq,abs_le]
      change -(3*r) ≤ coord 0 (T x) - coord 0 x ∧ coord 0 (T x) - coord 0 x ≤ 3*r
      have p : 0 ≤ coord 0 x := (x 0).property.1
      have q : 0 ≤ coord 0 (T x) := (T x 0).property.1
      constructor <;> linarith [low.2 x h]
    have ip := Nat.pos_of_ne_zero h
    rw [eq x i ip hi]
    have he := db (A x) i ip hi
    rw [sa x i ip hi] at he
    exact he.trans (by linarith)
  · intro x hx
    refine ⟨flat x,flat_base _,bd x _ (fun i _ => ?_)⟩
    by_cases h : i = 0
    · subst i
      have h0 : coord 0 x ≤ 3*r := le_of_not_gt fun ht => hx (low.1 _ ht)
      have hf : flat x 0 = 0 := flat_base x
      rw [hf,Subtype.dist_eq,Real.dist_eq,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,
        abs_of_nonneg (x 0).property.1]
      exact h0
    simp only [flat,Function.update_of_ne h,dist_self]
    exact hc.le
  · intro x hx
    obtain ⟨ax,err⟩ := ba x hx
    obtain ⟨bx,low_eq⟩ := bb _ ax
    constructor
    · apply lt_of_le_of_lt _ (half_lt_self hδ)
      apply H
      intro i hi
      change dist (coded N (T x) i) (x i) ≤ d
      by_cases zi : i = 0
      · subst i
        change x 0 = 0 at hx
        simpa [coded,hx] using hd.le
      have hmem : T x (N+i) = A x (N+i) := by
        change C (B (A x)) (N+i) = _
        rw [oc _ _ (by omega) (by unfold j; omega),ob _ _ (by omega) (by omega)]
      rw [coded,if_neg zi,coord,hmem]
      exact (coded_err (err i (Nat.pos_of_ne_zero zi) hi.le)).trans
        (by linarith [show η ≤ d/3 from min_le_right _ _])
    · apply (dist_pi_lt_iff hδ).mpr
      intro i
      rw [Real.dist_eq]
      change |coord i (T x)-(r+(1-2*r)*coord i x)| < δ
      by_cases hi : (i : ℕ) = 0
      · have h0 : coord 0 x = 0 := by
          change x 0 = 0 at hx
          simp [coord,hx]
        rw [hi,h0,mul_zero,add_zero]
        exact bc _ bx
      have ip := Nat.pos_of_ne_zero hi
      have he : coord i (T x) = coord i (B (A x)) := congrArg Subtype.val (eq x i ip i.isLt)
      have ha : coord i (A x) = coord i x := congrArg Subtype.val (sa x i ip i.isLt)
      rw [he,low_eq i ip i.isLt,ha,sub_self,abs_zero]
      exact hδ

end Track

namespace Line

lemma mono_max {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => max (f x) (g x)) := fun _ _ h =>
  max_lt ((hf h).trans_le (le_max_left _ _)) ((hg h).trans_le (le_max_right _ _))

lemma mono_min {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => min (f x) (g x)) := fun _ _ h =>
  lt_min ((min_le_left _ _).trans_lt (hf h)) ((min_le_right _ _).trans_lt (hg h))

lemma interval_bij {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f)
    (h0 : f 0 = 0) (h1 : f 1 = 1) :
    Function.Bijective (fun t : I => Square.clip (f t)) ∧
    ∀ t : I, (Square.clip (f t) : ℝ) = f t := by
  have h (t : I) : (Square.clip (f t) : ℝ) = f t :=
    Square.clip_val ⟨h0.ge.trans (hm.monotone t.property.1),
      (hm.monotone t.property.2).trans h1.le⟩
  refine ⟨⟨fun x y e => ?_,fun y => ?_⟩,h⟩
  · exact Subtype.ext (hm.injective ((h x).symm.trans ((congrArg Subtype.val e).trans (h y))))
  · have hy : (y : ℝ) ∈ Icc (f 0) (f 1) := by rw [h0,h1]; exact y.property
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hy
    exact ⟨⟨t,ht⟩,Subtype.ext ((h ⟨t,ht⟩).trans e)⟩

def tent (a l r b x : ℝ) := Square.clip (min ((x-a)/(l-a)) ((b-x)/(b-r)))

lemma tent_cont (a l r b : ℝ) : Continuous (tent a l r b) := by
  unfold tent Square.clip
  fun_prop

lemma tent_one {a l r b x : ℝ} (ha : a < l) (hb : r < b) (h : x ∈ Icc l r) :
    tent a l r b x = 1 := by
  have k : 1 ≤ min ((x-a)/(l-a)) ((b-x)/(b-r)) :=
    le_min ((le_div_iff₀ (by linarith)).mpr (by linarith [h.1]))
      ((le_div_iff₀ (by linarith)).mpr (by linarith [h.2]))
  apply Subtype.ext
  change max (0 : ℝ) (min 1 _) = 1
  rw [min_eq_left k,max_eq_right zero_le_one]

lemma tent_zero {a l r b x : ℝ} (ha : a < l) (hb : r < b) (h : x ∉ Ioo a b) :
    tent a l r b x = 0 := by
  have k : min ((x-a)/(l-a)) ((b-x)/(b-r)) ≤ 0 := by
    by_cases e : a < x
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_gt (fun hx => h ⟨e,hx⟩))) (by linarith))
    exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt e)) (by linarith))
  apply Subtype.ext
  change max (0 : ℝ) (min 1 _) = 0
  rw [max_eq_left ((min_le_right _ _).trans k)]

def slide (p L x : ℝ) := max x (min ((x+p)/2) ((3*x-p+2*L)/2))

lemma slide_strict (p L : ℝ) : StrictMono (slide p L) := by
  unfold slide
  apply mono_max strictMono_id
  apply mono_min
  · intro x y h; linarith
  · intro x y h; linarith

lemma slide_off {p L x : ℝ} (hx : x ∉ Ioo (p-2*L) p) : slide p L x = x := by
  apply max_eq_left
  by_cases h : x < p
  · have he : x ≤ p-2*L := le_of_not_gt fun ht => hx ⟨ht,h⟩
    exact (min_le_right _ _).trans (by linarith)
  exact (min_le_left _ _).trans (by linarith)

lemma slide_on {p L x : ℝ} (hx : x ∈ Icc (p-L) p) : slide p L x = (x+p)/2 := by
  unfold slide
  rw [min_eq_left (show (x+p)/2 ≤ (3*x-p+2*L)/2 by linarith [hx.1]),
    max_eq_right (by linarith [hx.2])]

def lower (β x : ℝ) := max ((1-β)*x) ((2-β)*x-(1-β))

def damp (β : ℝ) (t : I) (x : ℝ) := (1-(t : ℝ))*x+(t : ℝ)*lower β x

lemma damp_strict {β : ℝ} (h : β < 1) (t : I) : StrictMono (damp β t) := by
  have hm : StrictMono (lower β) := by
    unfold lower
    apply mono_max (strictMono_mul_left_of_pos (show 0 < 1-β by linarith))
    intro x y e
    linarith [mul_lt_mul_of_pos_left e (show 0 < 2-β by linarith)]
  intro x y e
  unfold damp
  rcases t.property.1.eq_or_lt with k|k
  · simp [← k,e]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left e.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (hm e) k)

lemma damp_bij {β : ℝ} (h0 : 0 < β) (h : β < 1) (t : I) :
    Function.Bijective (fun x : I => Square.clip (damp β t x)) ∧
    ∀ x : I, (Square.clip (damp β t x) : ℝ) = damp β t x := by
  apply interval_bij (by unfold damp lower; fun_prop) (damp_strict h t)
  · unfold damp lower
    rw [max_eq_left (by linarith)]
    ring
  · unfold damp lower
    rw [max_eq_right (by linarith)]
    ring

lemma damp_bounds {β : ℝ} (hβ : 0 < β) (h : β < 1) (t x : I) :
    (x : ℝ) - β ≤ damp β t x ∧ damp β t x ≤ x := by
  have h1 : (x : ℝ) - β ≤ lower β x :=
    le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left x.property.2 hβ.le])
  have h2 : lower β x ≤ x := max_le (by linarith [mul_nonneg hβ.le x.property.1])
    (by linarith [mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr h.le)])
  unfold damp
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 t.property.1,
      mul_le_mul_of_nonneg_left t.property.2 hβ.le]
  · linarith [mul_le_mul_of_nonneg_left h2 t.property.1]

lemma damp_on {β : ℝ} (x : I) (hx : (x : ℝ) ≤ 1-β) :
    damp β 1 x = (1-β)*(x : ℝ) := by
  unfold damp lower
  rw [max_eq_left (by linarith)]
  simp

end Line

lemma along (n : ℕ) (f : I → I → I) (hf : Continuous (Function.uncurry f))
    (bij : ∀ t, Function.Bijective (f t)) :
    ∃ g : G, (∀ x, g x n = x n) ∧ ∀ x i, i ≠ n → g x i = f (x n) (x i) := by
  let F (x : Q) (i : ℕ) := if i = n then x i else f (x n) (x i)
  have atn (x) : F x n = x n := if_pos rfl
  have away (x i) (hi : i ≠ n) : F x i = f (x n) (x i) := if_neg hi
  have b : Function.Bijective F := by
    constructor
    · intro x y e
      have h := congrFun e n
      rw [atn,atn] at h
      funext i
      by_cases hi : i = n
      · subst i; exact h
      have he := congrFun e i
      rw [away x _ hi,away y _ hi,h] at he
      exact (bij _).1 he
    · intro y
      choose x hx using fun i => (bij (y n)).2 (y i)
      let z := Function.update x n (y n)
      have hn : z n = y n := Function.update_self ..
      refine ⟨z,?_⟩
      funext i
      by_cases hi : i = n
      · rw [hi,atn,hn]
      rw [away _ _ hi,hn,show z i = x i from Function.update_of_ne hi _ _,hx]
  have hc : Continuous (Equiv.ofBijective F b) := by
    change Continuous F
    apply continuous_pi
    intro i
    by_cases h : i = n
    · subst i
      simp_rw [atn]
      exact continuous_apply _
    simp_rw [away _ _ h]
    exact hf.comp ((continuous_apply n : Continuous (fun x : Q => x n)).prodMk (continuous_apply i))
  exact ⟨hc.homeoOfEquivCompactToT2,atn,away⟩

lemma single (n : ℕ) (f : I → I) (hf : Continuous f) (bij : Function.Bijective f) :
    ∃ g : G, (∀ x, g x n = f (x n)) ∧ ∀ x i, i ≠ n → g x i = x i := by
  let e := (show Continuous (Equiv.ofBijective f bij) from hf).homeoOfEquivCompactToT2
  let g : G := Homeomorph.piCongrRight (fun i : ℕ => if i = n then e else Homeomorph.refl I)
  have applyg (x : Q) (i : ℕ) : g x i = (if i = n then e else Homeomorph.refl I) (x i) := rfl
  refine ⟨g,fun x => ?_,fun x i h => ?_⟩
  · exact (applyg x n).trans (congrArg (fun u : I ≃ₜ I => u (x n)) (if_pos rfl))
  · exact (applyg x i).trans (congrArg (fun u : I ≃ₜ I => u (x i)) (if_neg h))

namespace Square

lemma contract_pl {r w α : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (-r) (2*r))
    (hα : 0 ≤ α) (ha : α ≤ 1) :
    pl 0 (1-α) r w ≤ w ∧ w-pl 0 (1-α) r w ≤ α ∧
    max (-pl 0 (1-α) r w) 0 = max (-w) 0 := by
  let v := mid r w - max (w-r) 0
  have h : 0 ≤ v ∧ v ≤ max w 0 ∧ v ≤ 1 := by
    unfold v mid
    refine ⟨?_, (sub_le_self _ (le_max_right _ _)).trans (min_le_left _ _),
      (sub_le_self _ (le_max_right _ _)).trans ((min_le_right _ _).trans hr.2)⟩
    rw [sub_nonneg]
    exact max_le (le_min (by linarith [le_max_left w 0,hr.1]) (by linarith [hw.2]))
      (le_min (le_max_right _ _) hr.1)
  have e : pl 0 (1-α) r w = w-α*v := by
    unfold pl v
    linear_combination -(split_w r w hr.1)
  rw [e]
  refine ⟨sub_le_self _ (mul_nonneg hα h.1), ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact mul_le_of_le_one_right hα h.2.2
  rcases le_total w 0 with hw'|hw'
  · have hv : v = 0 := le_antisymm (h.2.1.trans (max_eq_right hw').le) h.1
    rw [hv,mul_zero,sub_zero]
  have hn : 0 ≤ w-α*v := sub_nonneg.mpr
    ((mul_le_of_le_one_left h.1 ha).trans (h.2.1.trans (max_eq_left hw').le))
  rw [max_eq_right (neg_nonpos.mpr hn),max_eq_right (neg_nonpos.mpr hw')]

lemma depth_gain {p : ℝ × ℝ} (hp : p ∈ box) {α : ℝ} (h : 0 ≤ α) (ha : α ≤ 1) :
    p.2 ≤ (move 0 (1-α) p).2 ∧ (move 0 (1-α) p).2 - p.2 ≤ α := by
  let r := radius p.1 p.2
  let w := arc p.1 p.2
  let w' := pl 0 (1-α) r w
  obtain ⟨hw,-,hz⟩ := read p.1 p.2 hp.2.1
  obtain ⟨hl,hu,eq⟩ := contract_pl (bounds hp) hw h ha
  change dep r w = p.2 at hz
  change p.2 ≤ dep r w' ∧ dep r w' - p.2 ≤ α
  change w' ≤ w at hl
  change w-w' ≤ α at hu
  change max (-w') 0 = max (-w) 0 at eq
  unfold dep at hz ⊢
  rw [eq]
  constructor
  · linarith [max_le_max (sub_le_sub hl (le_refl r)) (le_refl (0 : ℝ))]
  · have k := max_sub_max_le_max (w-r) 0 (w'-r) 0
    have e : max (w-r-(w'-r)) (0-0) ≤ α := max_le (by linarith) (by linarith)
    linarith

lemma strip_gain {p : I × I} {β c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1/8) (t : I) :
    ((strip 0 (1-2*β*t) c p).2 : ℝ) ≤ p.2 ∧
      (p.2 : ℝ) - (strip 0 (1-2*β*t) c p).2 ≤ 2*β*c := by
  by_cases hp : (p.2 : ℝ) ≤ c
  · have h := mul_nonneg (show 0 ≤ 2*β by positivity) t.property.1
    have k : 2*β*(t : ℝ) ≤ 2*β := mul_le_of_le_one_right (by positivity) t.property.2
    have good : Good 0 (1-2*β*t) := by constructor <;> linarith
    have hq := encode_mem hc hp
    have he := (decode_info hc hc' (info good hq).1).2.1
    obtain ⟨l,u⟩ := depth_gain hq h (by linarith)
    change 1-(p.2 : ℝ)/c ≤ _ at l
    change _ - (1-(p.2 : ℝ)/c) ≤ _ at u
    rw [strip,if_pos hp,he]
    have eq : c*((p.2 : ℝ)/c) = (p.2 : ℝ) := mul_div_cancel₀ _ hc.ne'
    constructor
    · linarith [mul_le_mul_of_nonneg_left l hc.le]
    · linarith [mul_le_mul_of_nonneg_left (u.trans k) hc.le]
  rw [strip,if_neg hp,sub_self]
  exact ⟨le_rfl, by positivity⟩

lemma inside {p : ℝ × ℝ} (hp : p ∈ box) {β : ℝ} (h : 0 < β) (h' : β < 1/8)
    (hz : 1-β/2 ≤ p.2) : ((move 0 (1-2*β) p).1 + 1)/2 ≤ 1-β := by
  let r := radius p.1 p.2
  let w := arc p.1 p.2
  have h1 : 1-β/2 ≤ r := hz.trans (le_max_right _ _)
  have h2 : r ≤ 1 := (bounds hp).2
  have h3 : max (w-r) 0 ≤ β/2 := by
    have he := (read p.1 p.2 hp.2.1).2.2
    change r - max (-w) 0 - max (w-r) 0 = p.2 at he
    linarith [le_max_right (-w) 0]
  have h4 : pl 0 (1-2*β) r w ≤ (1-β)*r := by
    have H : (1-2*β)*mid r w ≤ (1-2*β)*r :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    unfold pl
    linarith [le_max_right (-w) (0 : ℝ), mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+2*β by linarith),
      mul_le_mul_of_nonneg_left h1 h.le, mul_lt_mul_of_pos_left h' h]
  have h5 : mid r (pl 0 (1-2*β) r w) ≤ (1-β)*r :=
    (min_le_left _ _).trans (max_le h4 (mul_nonneg (by linarith) (by linarith)))
  change (2*mid r (pl 0 (1-2*β) r w)-r+1)/2 ≤ _
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-2*β by linarith)]

lemma strip_inside {p : I × I} {β c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : 0 < β) (h' : β < 1/8) (thin : (p.2 : ℝ) ≤ β/2*c) :
    ((strip 0 (1-2*β) c p).1 : ℝ) ≤ 1-β := by
  have hp : (p.2 : ℝ) ≤ c := thin.trans (mul_le_of_le_one_left hc.le (by linarith))
  have good : Good 0 (1-2*β) := by constructor <;> linarith
  have hq := encode_mem hc hp
  rw [strip,if_pos hp,(decode_info hc hc' (info good hq).1).1]
  exact inside hq h h' (sub_le_sub (le_refl _) ((div_le_iff₀ hc).mpr thin))

end Square

def startSet (n : ℕ) (l r d : ℝ) :=
  {x : Q | coord n x ∈ Icc l r ∧ coord (n+1) x ≤ d}

lemma pair_map {i j : ℕ} (h : i ≠ j) (F : I × I → I × I) (hc : Continuous F)
    (hb : Function.Bijective F) :
    ∃ g : G, (∀ x, (g x i,g x j) = F (x i,x j)) ∧
      ∀ x k, k ≠ i → k ≠ j → g x k = x k := by
  let P := pair i j h
  obtain ⟨g,hg⟩ := P.realize (F ∘ P.get) (hc.comp P.cget)
    (fun x => by simpa only [Function.comp_apply,P.gp] using hb)
  refine ⟨g,fun x => ?_,fun x k hi hj => ?_⟩
  · change P.get (g x) = F (P.get x)
    simp only [hg,P.gp,Function.comp_apply]
  · rw [hg]
    exact pair_out h x _ hi hj

lemma fitting_edge {l r d : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1) (hd : 0 < d) :
    ∃ (F : I × I → I × I), Continuous F ∧ Function.Bijective F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x y : I, (y : ℝ) < δ →
        ((F (x,y)).2 : ℝ) ∈ Ioo l r ∧ ((F (x,y)).1 : ℝ) < d := by
  let a := -(2*r+l)/3
  let b := -(r+2*l)/3
  have good : Square.Good a b := by unfold a b; constructor <;> linarith
  let F := Square.strip a b 1
  have hc : Continuous F :=
    Square.strip_cont continuous_const continuous_const continuous_id zero_lt_one
  let U := {q : I × I | ((F q).2 : ℝ) ∈ Ioo l r ∧ ((F q).1 : ℝ) < d}
  have ho : IsOpen U := (isOpen_Ioo.preimage hc.snd.subtype_val).inter
    (isOpen_lt hc.fst.subtype_val continuous_const)
  have hsub : (univ : Set I) ×ˢ ({0} : Set I) ⊆ U := by
    rintro ⟨x,y⟩ ⟨-,hy⟩
    change y = 0 at hy
    subst y
    let w := a+(b-a)*(x : ℝ)
    have low : a ≤ w := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr good.lt.le) x.property.1)
    have high : w ≤ b := by
      unfold w
      linarith [mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr good.lt.le)]
    have h : w ≤ 0 := high.trans (by unfold b; linarith)
    have e := Square.strip_edge zero_lt_one le_rfl good x
    rw [(Square.left 1 w zero_le_one h).1,(Square.left 1 w zero_le_one h).2] at e
    change ((F (x,0)).2 : ℝ) ∈ Ioo l r ∧ ((F (x,0)).1 : ℝ) < d
    change ((F (x,0)).1 : ℝ) = (-1+1)/2 ∧ ((F (x,0)).2 : ℝ) = 1*(1-(1+w)) at e
    unfold a at low
    unfold b at high
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [e.1,e.2]
  obtain ⟨V,W,-,hw,hV,hW,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho hsub
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton 0)))
  refine ⟨F,hc,Square.strip_bij good zero_lt_one le_rfl,δ,hδ,fun x y hy =>
    h (show (x,y) ∈ V ×ˢ W from ⟨hV (mem_univ x),hs ?_⟩)⟩
  change |(y : ℝ) - 0| < δ
  rw [sub_zero,abs_of_nonneg y.property.1]
  exact hy

lemma shrink_end {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : I → I, Continuous f ∧ Function.Bijective f ∧ ∀ t : I, (t : ℝ) ≤ 3/4 →
      (f t : ℝ) < δ := by
  let b := min (1/2 : ℝ) (δ/2)
  have hb : 0 < b := lt_min (by norm_num) (half_pos hδ)
  have hb' : b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have bd : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let f (x : ℝ) := max (b*x) ((4-3*b)*x-3*(1-b))
  have hc : Continuous f := by unfold f; fun_prop
  have hm : StrictMono f := by
    unfold f
    apply Line.mono_max (strictMono_mul_left_of_pos hb)
    intro x y e
    linarith [mul_lt_mul_of_pos_left e (show 0 < 4-3*b by linarith)]
  have h0 : f 0 = 0 := by
    unfold f
    rw [max_eq_left (by linarith),mul_zero]
  have h1 : f 1 = 1 := by
    unfold f
    rw [max_eq_right (by linarith)]
    ring
  obtain ⟨bij,eq⟩ := Line.interval_bij hc hm h0 h1
  refine ⟨_,?_,bij,fun t ht => ?_⟩
  · unfold Square.clip
    fun_prop
  rw [eq]
  unfold f
  apply max_lt
  · exact (mul_le_of_le_one_right hb.le t.property.2).trans_lt bd
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4-3*b by linarith)]

lemma fit_strip (n : ℕ) {l r d : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1) (hd : 0 < d) :
    Fit n (sideL n) (startSet n l r d) ∧ Fit n (sideR n) (startSet n l r d) := by
  obtain ⟨F,hc,hb,δ,hδ,hf⟩ := fitting_edge hl hlr hr hd
  obtain ⟨B,eq,off⟩ := pair_map (Nat.succ_ne_self n) F hc hb
  obtain ⟨f,cf,bf,small⟩ := shrink_end hδ
  have aux (s : Set Q) (hs : IsCompact s) (u : I → I) (cu : Continuous u)
      (bu : Function.Bijective u) (low : ∀ x ∈ s, (u (x n) : ℝ) ≤ 3/4) :
      Fit n s (startSet n l r d) := by
    obtain ⟨A,hA,oa⟩ := single n (f ∘ u) (cf.comp cu) (bf.comp bu)
    refine ⟨hs,B*A,fun x i hi => ?_,fun x hx => ?_⟩
    · rw [Homeomorph.mul_apply,off _ _ (by omega) hi.ne,oa _ _ hi.ne]
    have ho : IsOpen {q | coord n q ∈ Ioo l r ∧ coord (n+1) q < d} :=
      (isOpen_Ioo.preimage (ccoord n)).inter (isOpen_lt (ccoord _) continuous_const)
    have hsub : {q | coord n q ∈ Ioo l r ∧ coord (n+1) q < d} ⊆ startSet n l r d :=
      fun q h => ⟨Ioo_subset_Icc_self h.1,h.2.le⟩
    apply interior_maximal hsub ho
    have e := hf (A x (n+1)) (A x n) (by rw [hA]; exact small _ (low x hx))
    rw [← eq (A x)] at e
    exact e
  refine ⟨aux _ (isClosed_le (ccoord n) continuous_const).isCompact id continuous_id
    Function.bijective_id (fun _ hx => hx), aux _ (isClosed_le continuous_const
      (ccoord n)).isCompact unitInterval.symm unitInterval.continuous_symm
      unitInterval.symm_bijective ?_⟩
  intro x hx
  change 1/4 ≤ coord n x at hx
  change 1-coord n x ≤ 3/4
  linarith

-- A base interval with a moving sequence of disjoint closed subintervals.
structure Rail (n : ℕ) (a b η : ℝ) where
  l : ℕ → ℝ
  r : ℕ → ℝ
  pos : 0 < l 0
  len : l 0 < r 0
  top : r 0 < 1
  u : ℕ → Set Q
  sep : Separated u
  sub : ∀ j, u j ⊆ Window n a b
  incl : ∀ j x, coord n x ∈ Icc (l j) (r j) → x ∈ u j
  narrow : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, r j - l j ≤ ε
  t : ℕ → I → I
  ct : ∀ j, Continuous (t j)
  active : ∀ j x, coord n x ∈ Icc (l j) (r j) → t j (x n) = 1
  idle : ∀ j x, x ∉ u j → t j (x n) = 0
  τ : I → I
  cτ : Continuous τ
  on_all : ∀ j x, x ∈ u j → τ (x n) = 1
  off_all : ∀ x, x ∉ Window n a b → τ (x n) = 0
  B : G
  sb : Supp (Window n a b) B
  db : ∀ x, dist (B x n) (x n) ≤ η
  base : ∀ x y, coord n x = coord n y → coord n (B x) = coord n (B y)
  same : ∀ x i, i ≠ n → B x i = x i
  moves : ∀ j x, coord n x ∈ Icc (l j) (r j) → coord n (B x) ∈ Icc (l (j+1)) (r (j+1))

lemma make_rail (n : ℕ) {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hη : 0 < η) : Nonempty (Rail n a b η) := by
  let p := (a+b)/2
  let L := min ((b-a)/8) (η/4)
  have hL : 0 < L := lt_min (by linarith) (by linarith)
  have la : L ≤ (b-a)/8 := min_le_left _ _
  have le : L ≤ η/4 := min_le_right _ _
  have pl : a < p-2*L := by unfold p; linarith
  have pr : p+L < b := by unfold p; linarith
  let w (j : ℕ) := L*(1/2 : ℝ)^j
  have wp (j) : 0 < w j := by unfold w; positivity
  have step (j) : w (j+1) = w j/2 := by unfold w; rw [pow_succ]; ring
  have anti : StrictAnti w := strictAnti_nat_of_succ_lt (fun j => by rw [step]; linarith [wp j])
  have bound (j) : w j ≤ L := by simpa [w] using anti.antitone (Nat.zero_le j)
  let u (j : ℕ) := Window n (p-w j) (p-w (j+1))
  let l (j : ℕ) := p - 7/8*w j
  let r (j : ℕ) := p - 3/4*w j
  have first (j) : p-w j < l j := by unfold l; linarith [wp j]
  have last (j) : r j < p-w (j+1) := by unfold r; rw [step]; linarith [wp j]
  have smaller (j x) (hx : x ∈ u j) : coord n x ∈ Icc (p-L) p := by
    change p-w j < coord n x ∧ coord n x < p-w (j+1) at hx
    exact ⟨by linarith [hx.1,bound j],by linarith [hx.2,wp (j+1)]⟩
  have sub (j) : u j ⊆ Window n a b := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := smaller j x hx
    exact ⟨by linarith, by linarith⟩
  have incl (j x) (hx : coord n x ∈ Icc (l j) (r j)) : x ∈ u j :=
    ⟨(first j).trans_le hx.1,hx.2.trans_lt (last j)⟩
  let f := Line.slide p L
  have fc : Continuous f := by unfold f Line.slide; fun_prop
  have h0 : f 0 = 0 := Line.slide_off (fun h => by linarith [h.1])
  have h1 : f 1 = 1 := Line.slide_off (fun h => by linarith [h.2])
  obtain ⟨bij,eq⟩ := Line.interval_bij fc (Line.slide_strict p L) h0 h1
  obtain ⟨B,be,bs⟩ := single n (fun x : I => Square.clip (f x)) (by unfold Square.clip; fun_prop) bij
  have app (x) : coord n (B x) = f (coord n x) := by
    unfold coord
    rw [be,eq]
  have mo : StrictMono f := Line.slide_strict p L
  let t (j : ℕ) (x : I) := Line.tent (p-w j) (l j) (r j) (p-w (j+1)) x
  let τ (x : I) := Line.tent a (p-L) p b x
  have al : a < p-L := by linarith
  have br : p < b := by linarith
  refine ⟨⟨l,r,?_,?_,?_,u,?_,sub,incl,?_,t,fun j =>
    (Line.tent_cont _ _ _ _).comp continuous_subtype_val,
    fun j x hx => Line.tent_one (first j) (last j) hx,
    fun j x hx => Line.tent_zero (first j) (last j) hx,τ,
    (Line.tent_cont _ _ _ _).comp continuous_subtype_val,
    fun j x hx => Line.tent_one al br (smaller j x hx),
    fun x hx => Line.tent_zero al br hx,B,?_,?_,?_,bs,?_⟩⟩
  · linarith [first 0,bound 0]
  · unfold l r
    linarith [wp 0]
  · exact (last 0).trans ((sub_lt_self _ (wp _)).trans (br.trans hb))
  · intro i j x hi hj
    change p-w i < coord n x ∧ coord n x < p-w (i+1) at hi
    change p-w j < coord n x ∧ coord n x < p-w (j+1) at hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((sub_le_sub (le_refl p) (anti.antitone (show i+1 ≤ j from h))).not_gt
        (hj.1.trans hi.2)).elim
    · exact h
    · exact ((sub_le_sub (le_refl p) (anti.antitone (show j+1 ≤ i from h))).not_gt
        (hi.1.trans hj.2)).elim
  · intro ε hε
    have hw : Tendsto w atTop (𝓝 0) := by
      simpa [w] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).const_mul L
    filter_upwards [hw.eventually (gt_mem_nhds hε)] with j hj
    unfold l r
    linarith [wp j]
  · intro x hx
    funext i
    by_cases h : i = n
    · subst i
      have hout : coord n x ∉ Ioo (p-2*L) p := fun hi =>
        hx ⟨pl.trans hi.1, hi.2.trans br⟩
      exact Subtype.ext ((app x).trans (Line.slide_off hout))
    exact bs _ _ h
  · intro x
    change dist (coord n (B x)) (coord n x) ≤ _
    rw [app,Real.dist_eq]
    by_cases hx : coord n x ∈ Ioo (p-2*L) p
    · have h₁ : f (p-2*L) = p-2*L := Line.slide_off (fun h => lt_irrefl _ h.1)
      have h₂ : f p = p := Line.slide_off (fun h => lt_irrefl _ h.2)
      rw [abs_le]
      constructor <;> linarith [mo hx.1,mo hx.2,hx.1,hx.2]
    change |Line.slide p L _ - _| ≤ _
    rw [Line.slide_off hx,sub_self,abs_zero]
    exact hη.le
  · intro x y he
    rw [app,app,he]
  · intro j x hx
    rw [app]
    unfold f
    rw [Line.slide_on (smaller j x (incl j x hx))]
    obtain ⟨hl,hr⟩ := hx
    unfold l at hl ⊢
    unfold r at hr ⊢
    rw [step]
    constructor <;> linarith

lemma Square.strip_id {c : ℝ} (hc : 0 < c) (x : I × I) : Square.strip 0 1 c x = x := by
  by_cases h : (x.2 : ℝ) ≤ c
  · rw [Square.strip,if_pos h]
    have hp := Square.encode_mem hc h
    generalize hy : Square.encode c x = y at hp ⊢
    have e : Square.move 0 1 y = y := by
      have hr := (Square.bounds hp).1
      have hw (w) : Square.pl 0 1 (Square.radius y.1 y.2) w = w := by
        unfold Square.pl
        linear_combination -(Square.split_w _ w hr)
      obtain ⟨-,hx,hz⟩ := Square.read y.1 y.2 hp.2.1
      simp only [Square.move,hw,hx,hz]
    rw [e,← hy,Square.decode_encode hc]
  rw [Square.strip,if_neg h]

namespace Rail

variable {n : ℕ} {a b η β : ℝ} (D : Rail n a b η)

def panel (j : ℕ) := {x | coord n x ∈ Icc (D.l j) (D.r j)}

def Applies (β : ℝ) (j : ℕ) (g : G) :=
  Supp (D.u j) g ∧
  (∀ x i, i ≠ j → i ≠ n+1 → g x i = x i) ∧
  (∀ x, g x n = x n) ∧
  (∀ x, coord (n+1) (g x) ≤ coord (n+1) x ∧
    coord (n+1) x - coord (n+1) (g x) ≤ 2*β*(1-β)^j) ∧
  (∀ x, dist (g x j) (x j) ≤ 2*β) ∧
  (j ≠ n → j ≠ n+1 → ∀ x ∈ D.panel j, coord (n+1) x ≤ β/2*(1-β)^j →
    coord j (g x) ≤ 1-β)

lemma step_map (hβ : 0 < β) (h : β < 1/8) (j : ℕ) : ∃ g : G, D.Applies β j g := by
  have hc : 0 < (1-β)^j := pow_pos (by linarith) _
  have hc' : (1-β)^j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  by_cases special : j = n ∨ j = n+1
  · refine ⟨1,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ => rfl,
      fun x => ⟨le_rfl,?_⟩,fun x => ?_,fun h1 h2 => (special.elim h1 h2).elim⟩
    · rw [Homeomorph.one_apply,sub_self]
      positivity
    · rw [Homeomorph.one_apply,dist_self]
      positivity
  obtain ⟨hn,hj⟩ := not_or.mp special
  let c := (1-β)^j
  let t (x : Q) := D.t j (x n)
  let f (x : Q) := 1-2*β*(t x : ℝ)
  let P := pair j (n+1) hj
  have cf : Continuous f := continuous_const.sub
    (continuous_const.mul ((D.ct j).comp (continuous_apply n)).subtype_val)
  have good (x) : Square.Good 0 (f x) := by
    have hi := mul_le_of_le_one_right (show 0 ≤ 2*β by positivity) (t x).property.2
    have lo := mul_nonneg (show 0 ≤ 2*β by positivity) (t x).property.1
    unfold f
    constructor <;> linarith
  obtain ⟨g,hg⟩ := P.realize (fun x => Square.strip 0 (f x) c (P.get x))
    (Square.strip_cont continuous_const cf P.cget hc) (by
      intro x
      have e (v) : f (P.put x v) = f x := by
        unfold f t P
        rw [pair_out hj x v (Ne.symm hn) (Nat.ne_of_lt (Nat.lt_succ_self _))]
      simp_rw [e,P.gp]
      exact Square.strip_bij (good x) hc hc')
  have eq (x) : (g x j,g x (n+1)) = Square.strip 0 (f x) c (x j,x (n+1)) := by
    change P.get (g x) = Square.strip 0 (f x) c (P.get x)
    rw [hg,P.gp]
  have out (x i) (hi : i ≠ j) (hi' : i ≠ n+1) : g x i = x i := by
    rw [hg]
    exact pair_out hj x _ hi hi'
  refine ⟨g,?_,out,fun x => out x _ (Ne.symm hn) (by omega),?_,?_,?_⟩
  · intro x hx
    have ht : t x = 0 := D.idle j x hx
    have hf : f x = 1 := by simp [f,ht]
    rw [hg,hf,Square.strip_id hc,P.pg]
  · intro x
    have hs := Square.strip_gain (p := (x j,x (n+1))) hc hc' hβ h (t x)
    rw [← eq x] at hs
    exact hs
  · intro x
    have hb : |f x-1| ≤ 2*β := by
      rw [abs_le]
      have hi := mul_le_of_le_one_right (show 0 ≤ 2*β by positivity) (t x).property.2
      have lo := mul_nonneg (show 0 ≤ 2*β by positivity) (t x).property.1
      unfold f
      constructor <;> linarith
    have hs := Square.strip_diff (good x) hc hc' (by rw [abs_zero]; positivity) hb (x j,x (n+1))
    rw [← eq x] at hs
    exact hs
  · intro _ _ x hx hy
    have ht : t x = 1 := D.active j x hx
    have hf : f x = 1-2*β := by simp [f,ht]
    have e := eq x
    rw [hf] at e
    have hs := Square.strip_inside (p := (x j,x (n+1))) hc hc' hβ h hy
    rw [← e] at hs
    exact hs

lemma step_dist {g : G} {j : ℕ} (hg : D.Applies β j g) (x : Q) (i : ℕ)
    (hi : i ≠ j) (hβ : 0 < β) (h : β < 1/8) :
    dist (g x i) (x i) ≤ 2*β*(1-β)^j := by
  by_cases k : i = n+1
  · subst i
    obtain ⟨hl,hu⟩ := hg.2.2.2.1 x
    change dist (coord (n+1) (g x)) (coord (n+1) x) ≤ _
    rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
  rw [hg.2.1 x i hi k,dist_self]
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

lemma corrections (hβ : 0 < β) (h : β < 1/8) :
    ∃ T : G, Supp (Window n a b) T ∧
      (∀ x, T x n = x n) ∧ (∀ x i, dist (T x i) (x i) ≤ 2*β) ∧
      ∀ j, ∀ x ∈ D.panel j, (∀ i, i ≠ j → i ≠ n+1 → T x i = x i) ∧
        coord (n+1) (T x) ≤ coord (n+1) x ∧
        (j ≠ n → j ≠ n+1 → coord (n+1) x ≤ β/2*(1-β)^j → coord j (T x) ≤ 1-β) := by
  choose g hg using D.step_map hβ h
  have ht : Tendsto g atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m,δ,hδ,hd⟩ := prefix_test (half_pos hε)
    have lim : Tendsto (fun j : ℕ => 2*β*(1-β)^j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-β by linarith)
        (by linarith)).const_mul (2*β)
    filter_upwards [eventually_ge_atTop m,lim.eventually (gt_mem_nhds hδ)] with j hj he
    exact (size_le.mpr fun x => hd _ _ fun i hi =>
      (D.step_dist (hg j) x i (by omega) hβ h).trans he.le).trans_lt (half_lt_self hε)
  obtain ⟨T,sT,eq⟩ := glue D.sep g (fun i => (hg i).1) ht
  refine ⟨T,sT.mono (iUnion_subset D.sub),?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ ⋃ j, D.u j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [eq j hj]
      exact (hg j).2.2.1 x
    rw [sT hx]
  · intro x i
    by_cases hx : x ∈ ⋃ j, D.u j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [eq j hj]
      by_cases hi : i = j
      · subst i; exact (hg j).2.2.2.2.1 x
      exact (D.step_dist (hg j) x i hi hβ h).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith)))
    rw [sT hx,dist_self]
    positivity
  · intro j x hx
    rw [eq j (D.incl _ _ hx)]
    exact ⟨(hg j).2.1 x,((hg j).2.2.2.1 x).1,fun h1 h2 => (hg j).2.2.2.2.2 h1 h2 _ hx⟩

end Rail

namespace Rail

variable {n : ℕ} {a b η β : ℝ} (D : Rail n a b η)

def cell (β : ℝ) (j : ℕ) := {x | x ∈ D.panel j ∧ coord (n+1) x ≤ β/2*(1-β)^j ∧
  ∀ i < j, i ≠ n → i ≠ n+1 → coord i x ≤ (1-β)^(j-i+1)}

lemma cell_zero : D.cell β 0 = startSet n (D.l 0) (D.r 0) (β/2) := by
  ext x
  simp [cell,panel,startSet]

lemma cell_small (hβ : 0 < β) (h : β < 1/8) (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ D.cell β j, ∀ y ∈ D.cell β j, dist (x i) (y i) ≤ ε := by
  by_cases hi : i = n
  · subst i
    filter_upwards [D.narrow ε hε] with j hj x hx y hy
    change dist (coord n x) (coord n y) ≤ _
    rw [Real.dist_eq,abs_le]
    obtain ⟨l,r⟩ := (show coord n x ∈ Icc (D.l j) (D.r j) from hx.1)
    obtain ⟨l',r'⟩ := (show coord n y ∈ Icc (D.l j) (D.r j) from hy.1)
    constructor <;> linarith
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-β by linarith) (by linarith)
  have bd : ∀ᶠ j in atTop, ∀ x ∈ D.cell β j, coord i x ≤ ε := by
    by_cases him : i = n+1
    · subst i
      filter_upwards [lim.eventually (gt_mem_nhds hε)] with j hj x hx
      exact hx.2.1.trans ((mul_le_of_le_one_left (pow_nonneg (by linarith) _)
        (by linarith)).trans hj.le)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (N+i+1)] with j hj x hx
    exact (hx.2.2 i (by omega) hi him).trans (hN _ (by omega)).le
  filter_upwards [bd] with j hj x hx y hy
  change dist (coord i x) (coord i y) ≤ _
  rw [Real.dist_eq, abs_le]
  have x0 : 0 ≤ coord i x := (x i).property.1
  have y0 : 0 ≤ coord i y := (y i).property.1
  constructor <;> linarith [hj _ hx,hj _ hy]

lemma install {d : ℝ} (hd : 0 < d) (hβ : 0 < β) (h : β < 1/8) (hb : 3*β ≤ η)
    (control : ∀ x y : Q, (∀ i, dist (x i) (y i) ≤ η) → dist x y ≤ d/2) :
    Nonempty (Shift (Window n a b) (D.cell β 0) d) := by
  obtain ⟨T,st,nt,dt,et⟩ := D.corrections hβ h
  let f (t z : I) := Square.clip (Line.damp β (D.τ t) z)
  have hdamp (t) := Line.damp_bij hβ (show β < 1 by linarith) (D.τ t)
  have cf : Continuous (Function.uncurry f) := by
    have hc := D.cτ
    unfold Function.uncurry f Line.damp Line.lower Square.clip
    fun_prop
  obtain ⟨A,na,ea⟩ := along n f cf (fun t => (hdamp t).1)
  have act (x i) (hi : i ≠ n) :
      coord i (A x) = Line.damp β (D.τ (x n)) (x i) := by
    unfold coord
    rw [ea x i hi]
    exact (hdamp _).2 _
  have sa : Supp (Window n a b) A := by
    intro x hx
    funext i
    by_cases hi : i = n
    · subst i; exact na x
    exact Subtype.ext (by
      change coord i (A x) = coord i x
      rw [act _ _ hi,D.off_all _ hx]
      simp [Line.damp,coord])
  let S := D.B * (A*T)
  have alongN (x : Q) : coord n (S x) = coord n (D.B x) := by
    change coord n (D.B (A (T x))) = _
    apply D.base
    simp [coord,na,nt]
  have other (x i) (hi : i ≠ n) : coord i (S x) = Line.damp β (D.τ (x n)) (T x i) := by
    change (D.B (A (T x)) i : ℝ) = _
    rw [D.same _ _ hi,← nt x]
    exact act _ _ hi
  have sm : dist S 1 < d := by
    apply lt_of_le_of_lt _ (half_lt_self hd)
    apply size_le.mpr
    intro x
    apply control
    intro i
    by_cases hi : i = n
    · subst i
      change dist (coord n (S x)) (coord n x) ≤ _
      rw [alongN]
      exact D.db _
    apply (dist_triangle _ (T x i) _).trans
    have he : dist (S x i) (T x i) ≤ β := by
      change dist (coord i (S x)) (T x i : ℝ) ≤ _
      rw [other _ _ hi,Real.dist_eq,abs_le]
      obtain ⟨l,r⟩ := Line.damp_bounds hβ (show β < 1 by linarith) (D.τ (x n)) (T x i)
      constructor <;> linarith
    linarith [dt x i]
  refine shift_of_sets S (D.sb.mul (sa.mul st)) sm (D.cell β)
    (fun i j x hi hj => D.sep (D.incl i x hi.1) (D.incl j x hj.1))
    (fun j x hx => D.sub j (D.incl j x hx.1)) ?_ (D.cell_small hβ h)
  intro j x hx
  obtain ⟨panel,thin,prior⟩ := hx
  obtain ⟨keep,height,new⟩ := et j x panel
  have hw : 0 ≤ 1-β := by linarith
  have hw' : 1-β ≤ 1 := by linarith
  have active (i) (hi : i ≠ n) (small : coord i (T x) ≤ 1-β) :
      coord i (S x) = (1-β)*coord i (T x) := by
    rw [other _ _ hi, D.on_all j x (D.incl j x panel)]
    exact Line.damp_on _ small
  refine ⟨?_,?_,?_⟩
  · change coord n (S x) ∈ Icc (D.l (j+1)) (D.r (j+1))
    rw [alongN]
    exact D.moves _ _ panel
  · have hsmall := height.trans thin
    have le := hsmall.trans ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw hw')).trans
      (show β/2 ≤ 1-β by linarith))
    rw [active (n+1) (by omega) le,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hsmall hw]
  · intro i ilt hi hm
    have hh : coord i (T x) ≤ (1-β)^(j-i+1) := by
      rcases (Nat.le_of_lt_succ ilt).eq_or_lt with e|e
      · subst i
        simpa using new hi hm thin
      unfold coord
      rw [keep _ e.ne hm]
      exact prior i e hi hm
    have hsmall := hh.trans (show (1-β)^(j-i+1) ≤ 1-β by
      rw [pow_succ]
      exact mul_le_of_le_one_left hw (pow_le_one₀ hw hw'))
    rw [active _ hi hsmall,show j+1-i+1 = j-i+1+1 by omega,pow_succ']
    exact mul_le_mul_of_nonneg_left hh hw

end Rail

lemma shiftAndFit : ShiftAndFit := by
  intro n a b ha hab hb d hd
  obtain ⟨m,η,hη,hm⟩ := prefix_test (half_pos hd)
  obtain ⟨D⟩ := make_rail n ha hab hb hη
  let β := min (1/16 : ℝ) (η/4)
  have hp : 0 < β := lt_min (by norm_num) (by positivity)
  have hi : β < 1/8 := (min_le_left _ _).trans_lt (by norm_num)
  have he : 3*β ≤ η := by linarith [show β ≤ η/4 from min_le_right _ _]
  have S := D.install hd hp hi he (fun x y h => hm x y fun i _ => h i)
  rw [Rail.cell_zero] at S
  exact ⟨_,S,fit_strip n D.pos D.len D.top (half_pos hp)⟩

end
end CubeAC

open CubeAC

theorem OMA.solution : type_of% @OMA.S_mo_348345.main := by
  exact CubeAC.finish (assemble (Track.motion_of_encoding Track.encoding) (layout_of_shift shiftAndFit))

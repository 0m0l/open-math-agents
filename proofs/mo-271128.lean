/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Jakeybakeypants (upstream commit 4e02a1c8a720dac03031a08e5d3d5216a01558ce).
Proof from @bufoproover (PR #195952, commit 6c16acebeb9a62d8b94169a709e0e9276dd9f0ac).
Source: https://github.com/bufoproover/open-math-agents/blob/6c16acebeb9a62d8b94169a709e0e9276dd9f0ac/proofs/mo-271128.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_271128

open Filter Set Topology OMA.S_mo_271128

namespace OMA271128

abbrev G := ℝ ≃o ℝ

@[simp] lemma mul_app (g h : G) (x : ℝ) : (g * h) x = g (h x) := rfl
@[simp] lemma one_app (x : ℝ) : (1 : G) x = x := rfl
@[simp] lemma inv_app_self (g : G) (x : ℝ) : g⁻¹ (g x) = x := g.symm_apply_apply x
@[simp] lemma app_inv_self (g : G) (x : ℝ) : g (g⁻¹ x) = x := g.apply_symm_apply x

structure D where
  val : ℝ

instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

abbrev pt {R : Type*} [r : TopologicalSpace R] (e : ℝ → R) : TopologicalSpace G :=
  ⨅ x : ℝ, TopologicalSpace.induced (fun g : G => e (g x)) r

abbrev fine : TopologicalSpace G := pt D.mk
abbrev coarse : TopologicalSpace G := pt (id : ℝ → ℝ)

lemma pt_cont {R Y : Type*} [r : TopologicalSpace R] [t : TopologicalSpace Y] (e : ℝ → R) (f : Y → G) :
    @Continuous Y G t (pt e) f ↔ ∀ x : ℝ, Continuous (fun y => e (f y x)) := by
  change Continuous[_, ⨅ x : ℝ, TopologicalSpace.induced (fun g : G => e (g x)) r] f ↔ _
  rw [continuous_iInf_rng]
  simp only [continuous_induced_rng, Function.comp_def]

lemma ev_cont {R : Type*} [TopologicalSpace R] (e : ℝ → R) (x : ℝ) :
    @Continuous G R (pt e) _ (fun g => e (g x)) := by
  let : TopologicalSpace G := pt e
  exact (pt_cont e id).mp continuous_id x

lemma disc_at {Y : Type*} [TopologicalSpace Y] {f : Y → D} {y : Y} :
    ContinuousAt f y ↔ ∀ᶠ z in 𝓝 y, f z = f y := by
  rw [ContinuousAt, nhds_discrete D, tendsto_pure]

lemma fine_group : @IsTopologicalGroup G fine _ := by
  let : TopologicalSpace G := fine
  have d (x : ℝ) : Continuous (fun g : G => D.mk (g x)) := ev_cont D.mk x
  have mul : Continuous fun p : G × G => p.1 * p.2 := (pt_cont D.mk _).mpr fun x => by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply disc_at.mpr
    have h₁ : ∀ᶠ q : G × G in 𝓝 p, D.mk (q.1 (p.2 x)) = D.mk (p.1 (p.2 x)) :=
      disc_at.mp ((d (p.2 x)).comp continuous_fst).continuousAt
    have h₂ : ∀ᶠ q : G × G in 𝓝 p, D.mk (q.2 x) = D.mk (p.2 x) :=
      disc_at.mp ((d x).comp continuous_snd).continuousAt
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    simpa [D.mk.inj hq₂] using hq₁
  have inv : Continuous fun g : G => g⁻¹ := (pt_cont D.mk _).mpr fun x => by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply disc_at.mpr
    have h : ∀ᶠ q : G in 𝓝 p, D.mk (q (p⁻¹ x)) = D.mk (p (p⁻¹ x)) := disc_at.mp (d (p⁻¹ x)).continuousAt
    filter_upwards [h] with q hq
    apply congrArg D.mk
    apply q.injective
    simpa using (D.mk.inj hq).symm
  exact { continuous_mul := mul, continuous_inv := inv }

lemma coarse_group : @IsTopologicalGroup G coarse _ := by
  let : TopologicalSpace G := coarse
  have d (x : ℝ) : Continuous (fun g : G => g x) := ev_cont id x
  have mul : Continuous fun p : G × G => p.1 * p.2 := (pt_cont (id : ℝ → ℝ) _).mpr fun x => by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (nhds_basis_Ioo _).tendsto_right_iff.mpr
    rintro ⟨l,r⟩ ⟨hl,hr⟩
    change l < p.1 (p.2 x) at hl
    change p.1 (p.2 x) < r at hr
    have ll : p.1⁻¹ l < p.2 x := p.1.strictMono.lt_iff_lt.mp (by simpa using hl)
    have rr : p.2 x < p.1⁻¹ r := p.1.strictMono.lt_iff_lt.mp (by simpa using hr)
    obtain ⟨a,ha,ha'⟩ := exists_between ll
    obtain ⟨b,hb,hb'⟩ := exists_between rr
    have h₁ : ∀ᶠ q : G × G in 𝓝 p, l < q.1 a :=
      ((d a).comp continuous_fst).continuousAt.eventually_const_lt (by simpa using p.1.strictMono ha)
    have h₂ : ∀ᶠ q : G × G in 𝓝 p, q.1 b < r :=
      ((d b).comp continuous_fst).continuousAt.eventually_lt_const (by simpa using p.1.strictMono hb')
    have h₃ : ∀ᶠ q : G × G in 𝓝 p, q.2 x ∈ Ioo a b :=
      ((d x).comp continuous_snd).continuousAt (isOpen_Ioo.mem_nhds ⟨ha',hb⟩)
    filter_upwards [h₁,h₂,h₃] with q hq₁ hq₂ hq₃
    exact ⟨hq₁.trans (q.1.strictMono hq₃.1), (q.1.strictMono hq₃.2).trans hq₂⟩
  have inv : Continuous fun g : G => g⁻¹ := (pt_cont (id : ℝ → ℝ) _).mpr fun x => by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (nhds_basis_Ioo _).tendsto_right_iff.mpr
    rintro ⟨l,r⟩ ⟨hl,hr⟩
    have h₁ : ∀ᶠ q : G in 𝓝 p, q l < x :=
      (d l).continuousAt.eventually_lt_const (by simpa using p.strictMono hl)
    have h₂ : ∀ᶠ q : G in 𝓝 p, x < q r :=
      (d r).continuousAt.eventually_const_lt (by simpa using p.strictMono hr)
    filter_upwards [h₁,h₂] with q hq₁ hq₂
    exact ⟨q.strictMono.lt_iff_lt.mp (by simpa using hq₁), q.strictMono.lt_iff_lt.mp (by simpa using hq₂)⟩
  exact { continuous_mul := mul, continuous_inv := inv }

lemma pt_t2 {R : Type*} [TopologicalSpace R] [T2Space R] (e : ℝ → R) (he : Function.Injective e) : @T2Space G (pt e) := by
  let : TopologicalSpace G := pt e
  exact T2Space.of_injective_continuous (f := fun g : G => fun x : ℝ => e (g x))
    (fun _ _ h => OrderIso.ext (funext fun x => he (congrFun h x))) (continuous_pi (ev_cont e))

lemma finer : fine ≤ coarse := by
  let : TopologicalSpace G := fine
  have h : @Continuous G G fine coarse id := (pt_cont (id : ℝ → ℝ) id).mpr fun x =>
    (continuous_of_discreteTopology (f := D.val)).comp (ev_cont D.mk x)
  exact continuous_id_iff_le.mp h

lemma fine_fin (U : Set G) (hu : U ∈ @nhds G fine 1) :
    ∃ F : Finset ℝ, ∀ g : G, (∀ x ∈ F, g x = x) → g ∈ U := by
  classical
  unfold fine pt at hu
  rw [nhds_iInf, Filter.mem_iInf] at hu
  obtain ⟨S,hS,V,hV,rfl⟩ := hu
  refine ⟨hS.toFinset, ?_⟩
  intro g hg
  apply Set.mem_iInter.mpr
  intro i
  have h := hV i
  rw [@nhds_induced D G inferInstance, nhds_discrete D, Filter.comap_pure] at h
  apply h
  change D.mk (g (i : ℝ)) = D.mk (i : ℝ)
  rw [hg i (hS.mem_toFinset.mpr i.property)]

lemma not_eq : coarse ≠ fine := by
  intro e
  let : TopologicalSpace G := coarse
  let f : ℝ → G := fun a => OrderIso.addRight a
  have hf : Continuous f := (pt_cont (id : ℝ → ℝ) _).mpr fun x => continuous_const.add continuous_id
  have hd : Continuous (fun g : G => D.mk (g 0)) := by
    change @Continuous G D coarse _ (fun g => D.mk (g 0))
    rw [e]
    exact ev_cont D.mk 0
  have hd' : Continuous D.mk := by simpa [Function.comp_def, f] using hd.comp hf
  have hh := hd'.isOpen_preimage ({D.mk 0} : Set D) (isOpen_discrete _)
  have hpre : D.mk ⁻¹' ({D.mk 0} : Set D) = {0} := by ext a; simp
  rw [hpre] at hh
  exact not_isOpen_singleton (0 : ℝ) hh

lemma move {a x y b : ℝ} (ax : a < x) (xb : x < b) (ay : a < y) (yb : y < b) :
    ∃ g : G, g x = y ∧ ∀ z, z ≤ a ∨ b ≤ z → g z = z := by
  let f (z : ℝ) := if z ≤ a then z else if z ≤ x then a + ((y-a)/(x-a))*(z-a)
    else if z < b then b + ((b-y)/(b-x))*(z-b) else z
  let u := (y-a)/(x-a)
  let v := (b-y)/(b-x)
  have hu : 0 < u := div_pos (sub_pos.mpr ay) (sub_pos.mpr ax)
  have hv : 0 < v := div_pos (sub_pos.mpr yb) (sub_pos.mpr xb)
  have hu' : u * (x-a) = y-a := div_mul_cancel₀ _ (sub_ne_zero.mpr ax.ne')
  have hv' : v * (b-x) = b-y := div_mul_cancel₀ _ (sub_ne_zero.mpr xb.ne')
  have hfx : f x = y := by
    dsimp [f]
    rw [if_neg ax.not_ge, if_pos le_rfl]
    change a + u*(x-a) = y
    linarith
  have hf : StrictMono f := by
    intro p q pq
    change (if p ≤ a then p else if p ≤ x then a + u*(p-a) else if p < b then b + v*(p-b) else p) <
      (if q ≤ a then q else if q ≤ x then a + u*(q-a) else if q < b then b + v*(q-b) else q)
    have h1 (t : ℝ) (ht : a < t) : a < a + u*(t-a) := by nlinarith [mul_pos hu (sub_pos.mpr ht)]
    have h2 (t : ℝ) (ht : t ≤ x) : a + u*(t-a) ≤ y := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr ht)]
    have h3 (t : ℝ) (ht : x < t) : y < b + v*(t-b) := by nlinarith [mul_pos hv (sub_pos.mpr ht)]
    have h4 (t : ℝ) (ht : t < b) : b + v*(t-b) < b := by nlinarith [mul_pos hv (sub_pos.mpr ht)]
    have h5 := mul_pos hu (sub_pos.mpr pq)
    have h6 := mul_pos hv (sub_pos.mpr pq)
    split_ifs <;> first
      | linarith
      | (solve | push Not at *)
      | (apply lt_of_le_of_lt (show p ≤ a by assumption); apply h1; linarith)
      | (apply lt_of_le_of_lt (h2 p (by assumption)) (h3 q (by linarith)))
      | (apply lt_of_lt_of_le (h4 p (by assumption)) (by linarith))
      | (exact lt_of_le_of_lt (h2 p (by assumption)) (by linarith))
      | (exact lt_trans ay (h3 q (by linarith)) |> lt_of_le_of_lt (by assumption))
  have hs : Function.Surjective f := by
    intro z
    rcases le_or_gt z a with za | az
    · exact ⟨z, by simp [f, za]⟩
    rcases le_or_gt z y with zy | yz
    · let w := a + (z-a)/u
      have hwa : a < w := by dsimp [w]; linarith [div_pos (sub_pos.mpr az) hu]
      have hw : u * (w-a) = z-a := by dsimp [w]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hu.ne']
      have hwx : w ≤ x := by
        by_contra! h
        nlinarith [mul_pos hu (sub_pos.mpr h)]
      refine ⟨w, ?_⟩
      change (if w ≤ a then w else if w ≤ x then a + u*(w-a) else if w < b then b + v*(w-b) else w) = z
      rw [if_neg hwa.not_ge, if_pos hwx]
      linarith
    rcases lt_or_ge z b with zb | bz
    · let w := b + (z-b)/v
      have hwb : w < b := by dsimp [w]; linarith [div_neg_of_neg_of_pos (sub_neg.mpr zb) hv]
      have hw : v * (w-b) = z-b := by dsimp [w]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hv.ne']
      have hwx : x < w := by
        by_contra! h
        nlinarith [mul_nonneg hv.le (sub_nonneg.mpr h)]
      refine ⟨w, ?_⟩
      change (if w ≤ a then w else if w ≤ x then a + u*(w-a) else if w < b then b + v*(w-b) else w) = z
      rw [if_neg (ax.trans hwx).not_ge, if_neg hwx.not_ge, if_pos hwb]
      linarith
    · exact ⟨z, by simp [f, not_le.mpr (ay.trans (yb.trans_le bz)), not_le.mpr (xb.trans_le bz), not_lt.mpr bz]⟩
  refine ⟨hf.orderIsoOfSurjective f hs, hfx, ?_⟩
  intro z hz
  change f z = z
  rcases hz with h | h
  · simp [f, h]
  · simp [f, not_le.mpr (ax.trans (xb.trans_le h)), not_le.mpr (xb.trans_le h), not_lt.mpr h]

lemma move_fix (B : Finset ℝ) (p q : ℝ)
    (h : ∀ z ∈ B, (z < p ↔ z < q) ∧ (p < z ↔ q < z)) :
    ∃ k : G, k p = q ∧ ∀ z ∈ B, k z = z := by
  classical
  by_cases hEq : p = q
  · subst q
    exact ⟨1, rfl, fun _ _ => rfl⟩
  have hp : p ∉ B := by
    intro hpB
    have hp' := h p hpB
    rcases lt_or_gt_of_ne hEq with hh | hh
    · exact (lt_irrefl _) (hp'.1.mpr hh)
    · exact (lt_irrefl _) (hp'.2.mpr hh)
  have hq : q ∉ B := by
    intro hqB
    have hq' := h q hqB
    rcases lt_or_gt_of_ne hEq with hh | hh
    · exact (lt_irrefl _) (hq'.2.mp hh)
    · exact (lt_irrefl _) (hq'.1.mp hh)
  have exclude (w : ℝ) (hw : w ∉ B) : ∃ l r, l < w ∧ w < r ∧ Ioo l r ⊆ (↑B : Set ℝ)ᶜ := by
    have hN : (↑B : Set ℝ)ᶜ ∈ 𝓝 w := B.finite_toSet.isClosed.isOpen_compl.mem_nhds hw
    obtain ⟨⟨l,r⟩,⟨hl,hr⟩,hs⟩ := (nhds_basis_Ioo w).mem_iff.mp hN
    exact ⟨l,r,hl,hr,hs⟩
  obtain ⟨a,a',ap,ar,hs⟩ := exclude (min p q) (by rcases le_total p q with h | h; simpa [min_eq_left h] using hp; simpa [min_eq_right h] using hq)
  obtain ⟨b',b,bp,br,hs'⟩ := exclude (max p q) (by rcases le_total p q with h | h; simpa [max_eq_right h] using hq; simpa [max_eq_left h] using hp)
  obtain ⟨k,hk,hka⟩ := move (ap.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt br)
    (ap.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt br)
  refine ⟨k,hk,fun z hz => hka z ?_⟩
  rcases lt_or_gt_of_ne (show z ≠ p from fun e => hp (e ▸ hz)) with zp | pz
  · have zq := (h z hz).1.mp zp
    exact Or.inl (le_of_not_gt fun az => hs ⟨az, (lt_min zp zq).trans ar⟩ hz)
  · have qz := (h z hz).2.mp pz
    exact Or.inr (le_of_not_gt fun zb => hs' ⟨bp.trans (max_lt pz qz), zb⟩ hz)

lemma match_fin (B A : Finset ℝ) (f g : G)
    (c : ∀ x ∈ A, ∀ z ∈ B, (z < f x ↔ z < g x) ∧ (f x < z ↔ g x < z)) :
    ∃ k : G, (∀ z ∈ B, k z = z) ∧ ∀ x ∈ A, k (f x) = g x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp⟩
  | @insert x A hx ih =>
    obtain ⟨k,hk,he⟩ := ih (fun y hy => c y (Finset.mem_insert_of_mem hy))
    have hB : ∀ z ∈ B ∪ A.image g, (z < k (f x) ↔ z < g x) ∧ (k (f x) < z ↔ g x < z) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · have h := c x (Finset.mem_insert_self x A) z hz
        exact ⟨(by nth_rw 1 [← hk z hz]; simpa only [k.strictMono.lt_iff_lt] using h.1),
          (by nth_rw 1 [← hk z hz]; simpa only [k.strictMono.lt_iff_lt] using h.2)⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact ⟨(by nth_rw 1 [← he y hy]; simp only [k.strictMono.lt_iff_lt, f.strictMono.lt_iff_lt, g.strictMono.lt_iff_lt]),
          (by nth_rw 1 [← he y hy]; simp only [k.strictMono.lt_iff_lt, f.strictMono.lt_iff_lt, g.strictMono.lt_iff_lt])⟩
    obtain ⟨l,hl,hl'⟩ := move_fix (B ∪ A.image g) (k (f x)) (g x) hB
    refine ⟨l*k, fun z hz => ?_, fun y hy => ?_⟩
    · simpa [hk z hz] using hl' z (Finset.mem_union_left _ hz)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hl
      · simp [he y hy, hl' (g y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))]

lemma commute_of_disjoint (p q : G) (h : ∀ x, p x = x ∨ q x = x) : p * q = q * p := by
  ext x
  rcases h x with hp | hq
  · by_cases hq : q x = x
    · simp [hp,hq]
    · have hh : p (q x) = q x := (h (q x)).resolve_right fun e => hq (q.injective e)
      simp [hp,hh]
  · by_cases hp : p x = x
    · simp [hp,hq]
    · have hh : q (p x) = p x := (h (p x)).resolve_left fun e => hp (p.injective e)
      simp [hq,hh]

lemma cross [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {a b : ℝ} (ab : a < b) : ∀ᶠ g : G in 𝓝 1, a < g b ∧ g a < b := by
  obtain ⟨y,ay,yb⟩ := exists_between ab
  obtain ⟨x,ax,xy⟩ := exists_between ay
  obtain ⟨z,yz,zb⟩ := exists_between yb
  obtain ⟨p,hp,fp⟩ := move ax (xy.trans yz) ay yz
  obtain ⟨q,hq,fq⟩ := move xy yb (xy.trans yz) zb
  have fp' (w : ℝ) (hw : w ≤ a ∨ b ≤ w) : p w = w := fp w (hw.imp id fun h => zb.le.trans h)
  have fq' (w : ℝ) (hw : w ≤ a ∨ b ≤ w) : q w = w := fq w (hw.imp (fun h => h.trans ax.le) id)
  have hn : p*q ≠ q*p := by
    intro e
    have he := congrArg (fun g : G => g x) e
    simp [hp,hq,fq x (Or.inl le_rfl), yz.ne] at he
  have hc : Continuous fun g : G => ((g*p*g⁻¹)*q, q*(g*p*g⁻¹)) :=
    ((continuous_id.mul continuous_const |>.mul continuous_inv).mul continuous_const).prodMk
      (continuous_const.mul (continuous_id.mul continuous_const |>.mul continuous_inv))
  have hO : IsOpen {z : G × G | z.1 ≠ z.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hE : ∀ᶠ g : G in 𝓝 1, (g*p*g⁻¹)*q ≠ q*(g*p*g⁻¹) :=
    hc.continuousAt (hO.mem_nhds (by simpa using hn))
  filter_upwards [hE] with g hg
  constructor
  · by_contra! hg'
    apply hg (commute_of_disjoint _ _ fun w => ?_)
    by_cases hw : w ≤ a
    · exact Or.inr (fq' w (Or.inl hw))
    · have hb' : b ≤ g⁻¹ w := g.le_iff_le.mp (by simpa using hg'.trans (le_of_lt (lt_of_not_ge hw)))
      exact Or.inl (by simp [fp' _ (Or.inr hb')])
  · by_contra! hg'
    apply hg (commute_of_disjoint _ _ fun w => ?_)
    by_cases hw : b ≤ w
    · exact Or.inr (fq' w (Or.inr hw))
    · have ha' : g⁻¹ w ≤ a := g.le_iff_le.mp (by simpa using (le_of_lt (lt_of_not_ge hw)).trans hg')
      exact Or.inl (by simp [fp' _ (Or.inl ha')])

lemma ev_one [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (x : ℝ) :
    Tendsto (fun g : G => g x) (𝓝 1) (𝓝 x) := by
  apply (nhds_basis_Ioo _).tendsto_right_iff.mpr
  rintro ⟨l,r⟩ ⟨hl,hr⟩
  filter_upwards [cross hl, cross hr] with g h₁ h₂
  exact ⟨h₁.1,h₂.2⟩

abbrev LeftClose {K ι : Type*} [Group K] [TopologicalSpace K] (u : Filter ι) (v : ι → K) : Prop :=
  ∀ U ∈ 𝓝 (1 : K), ∃ S ∈ u, ∀ i ∈ S, ∀ j ∈ S, (v i)⁻¹ * v j ∈ U

lemma cauchy_close {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] {u : Filter K}
    (h : @Cauchy K (IsTopologicalGroup.leftUniformSpace K ⊓ IsTopologicalGroup.rightUniformSpace K) u) :
    LeftClose u id ∧ LeftClose u (fun g => g⁻¹) := by
  have H := ((@cauchy_iff K (IsTopologicalGroup.leftUniformSpace K ⊓ IsTopologicalGroup.rightUniformSpace K) u).mp h).2
  constructor <;> intro U hU
  · have hL : {p : K × K | p.1⁻¹ * p.2 ∈ U} ∈ @uniformity K (IsTopologicalGroup.leftUniformSpace K) := by
      rw [uniformity_eq_comap_nhds_one_left]
      exact preimage_mem_comap hU
    have hLR : {p : K × K | p.1⁻¹ * p.2 ∈ U} ∈ @uniformity K (IsTopologicalGroup.leftUniformSpace K ⊓ IsTopologicalGroup.rightUniformSpace K) := by
      rw [inf_uniformity]
      exact Filter.mem_inf_of_left hL
    obtain ⟨S,hS,hP⟩ := H _ hLR
    exact ⟨S,hS,fun i hi j hj => hP (show (i,j) ∈ S ×ˢ S from ⟨hi,hj⟩)⟩
  · have hR : {p : K × K | p.2 * p.1⁻¹ ∈ U} ∈ @uniformity K (IsTopologicalGroup.rightUniformSpace K) := by
      rw [uniformity_eq_comap_nhds_one']
      exact preimage_mem_comap hU
    have hLR : {p : K × K | p.2 * p.1⁻¹ ∈ U} ∈ @uniformity K (IsTopologicalGroup.leftUniformSpace K ⊓ IsTopologicalGroup.rightUniformSpace K) := by
      rw [inf_uniformity]
      exact Filter.mem_inf_of_right hR
    obtain ⟨S,hS,hP⟩ := H _ hLR
    refine ⟨S,hS,fun i hi j hj => ?_⟩
    simpa using (hP (show (j,i) ∈ S ×ˢ S from ⟨hj,hi⟩) : i * j⁻¹ ∈ U)

lemma complete_from {K : Type*} [Group K] [t : TopologicalSpace K] [IsTopologicalGroup K]
    (h : ∀ u : Ultrafilter K, LeftClose (u : Filter K) id → LeftClose (u : Filter K) (fun g => g⁻¹) →
      ∃ g : K, (u : Filter K) ≤ 𝓝 g) :
    @CompleteSpace K (IsTopologicalGroup.leftUniformSpace K ⊓ IsTopologicalGroup.rightUniformSpace K) := by
  let l := IsTopologicalGroup.leftUniformSpace K
  let r := IsTopologicalGroup.rightUniformSpace K
  let w := l ⊓ r
  have hw : w.toTopologicalSpace = t := (@UniformSpace.toTopologicalSpace_inf K l r).trans (show t ⊓ t = t from inf_idem t)
  change @CompleteSpace K w
  refine @completeSpace_of_isComplete_univ K w ((@isComplete_iff_ultrafilter' K w univ).mpr ?_)
  intro u hu _
  obtain ⟨hl,hr⟩ := cauchy_close hu
  obtain ⟨g,hg⟩ := h u hl hr
  refine ⟨g,mem_univ _,?_⟩
  rw [hw]
  exact hg

lemma point_limit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ι : Type*} (u : Ultrafilter ι) (v : ι → G)
    (hc : LeftClose (u : Filter ι) v) :
    ∃ a : ℝ → ℝ, StrictMono a ∧ ∀ x, Tendsto (fun i => v i x) (u : Filter ι) (𝓝 (a x)) := by
  have point (x : ℝ) : ∃ a : ℝ, Tendsto (fun i => v i x) (u : Filter ι) (𝓝 a) := by
    obtain ⟨S,hS,h⟩ := hc _ (ev_one x (isOpen_Ioo.mem_nhds (show x ∈ Ioo (x-1) (x+1) from ⟨by linarith, by linarith⟩)))
    obtain ⟨p,hp⟩ := Filter.nonempty_of_mem hS
    have hh : (↑(u.map (fun i => v i x)) : Filter ℝ) ≤ 𝓟 (Icc (v p (x-1)) (v p (x+1))) := by
      apply le_principal_iff.mpr
      rw [Ultrafilter.coe_map, Filter.mem_map]
      refine mem_of_superset hS fun q hq => ?_
      have H : (v p)⁻¹ (v q x) ∈ Ioo (x-1) (x+1) := h p hp q hq
      exact ⟨by simpa using ((v p).monotone H.1.le), by simpa using ((v p).monotone H.2.le)⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
    rw [Ultrafilter.coe_map] at ha
    exact ⟨a,ha⟩
  choose a ha using point
  refine ⟨a, ?_, ha⟩
  intro x y hxy
  obtain ⟨r,hxr,hry⟩ := exists_between hxy
  obtain ⟨l,hxl,hlr⟩ := exists_between hxr
  have n₁ : ∀ᶠ g : G in 𝓝 1, g x < l := (ev_one x).eventually_lt_const hxl
  have n₂ : ∀ᶠ g : G in 𝓝 1, r < g y := (ev_one y).eventually_const_lt hry
  obtain ⟨S,hS,h⟩ := hc _ (n₁.and n₂)
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem hS
  have H : ∀ᶠ q in (u : Filter ι), v q x ≤ v p l ∧ v p r ≤ v q y := by
    filter_upwards [hS] with q hq
    have hpq : (v p)⁻¹ (v q x) < l ∧ r < (v p)⁻¹ (v q y) := h p hp q hq
    exact ⟨by simpa using ((v p).monotone hpq.1.le), by simpa using ((v p).monotone hpq.2.le)⟩
  exact (le_of_tendsto (ha x) (H.mono fun _ h => h.1)).trans_lt
    (((v p).strictMono hlr).trans_le (ge_of_tendsto (ha y) (H.mono fun _ h => h.2)))

lemma limit_inverse {ι : Type*} (u : Filter ι) [u.NeBot] (v : ι → G) (a b : ℝ → ℝ)
    (ma : StrictMono a)
    (ha : ∀ x, Tendsto (fun i => v i x) u (𝓝 (a x)))
    (hb : ∀ x, Tendsto (fun i => (v i)⁻¹ x) u (𝓝 (b x))) : Function.LeftInverse b a := by
  intro x
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨y,hy,hx⟩ := exists_between h
    obtain ⟨i,hi,hj⟩ := ((hb (a x)).eventually_lt_const hy |>.and ((ha y).eventually_lt_const (ma hx))).exists
    have hk := (v i).strictMono hi
    exact (not_lt_of_ge hj.le) (by simpa using hk)
  · obtain ⟨y,hx,hy⟩ := exists_between h
    obtain ⟨i,hi,hj⟩ := ((hb (a x)).eventually_const_lt hy |>.and ((ha y).eventually_const_lt (ma hx))).exists
    have hk := (v i).strictMono hi
    exact (not_lt_of_ge hj.le) (by simpa using hk)

lemma auto_limit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ι : Type*} (u : Ultrafilter ι) (v : ι → G)
    (hl : LeftClose (u : Filter ι) v) (hr : LeftClose (u : Filter ι) (fun i => (v i)⁻¹)) :
    ∃ g : G, ∀ x : ℝ, Tendsto (fun i => v i x) (u : Filter ι) (𝓝 (g x)) := by
  obtain ⟨a,ma,ha⟩ := point_limit u v hl
  obtain ⟨b,mb,hb⟩ := point_limit u (fun i => (v i)⁻¹) hr
  have hi : Function.LeftInverse a b := limit_inverse (u : Filter ι) (fun i => (v i)⁻¹) b a mb hb (by simpa using ha)
  exact ⟨ma.orderIsoOfSurjective a hi.surjective, ha⟩

lemma three [TopologicalSpace G] [IsTopologicalGroup G] (U : Set G) (hU : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : G), ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a*b*c ∈ U := by
  have hc : Continuous fun p : G × G × G => p.1 * p.2.1 * p.2.2 :=
    (continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd
  have h : {p : G × G × G | p.1 * p.2.1 * p.2.2 ∈ U} ∈ 𝓝 (1,1,1) :=
    hc.continuousAt (by simpa using hU)
  rw [nhds_prod_eq, nhds_prod_eq] at h
  obtain ⟨A,hA,T,hT,hAT⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨B,hB,C,hC,hBC⟩ := Filter.mem_prod_iff.mp hT
  refine ⟨A ∩ (B ∩ C), inter_mem hA (inter_mem hB hC), ?_⟩
  intro a ha b hb c hc'
  exact hAT (show (a,b,c) ∈ A ×ˢ T from ⟨ha.1, hBC (show (b,c) ∈ B ×ˢ C from ⟨hb.2.1,hc'.2.2⟩)⟩)

lemma cut_stable {ι : Type*} (u : Ultrafilter ι) (v : ι → G)
    (hv : ∀ x : ℝ, Tendsto (fun i => v i x) (u : Filter ι) (𝓝 x)) (x y : ℝ) :
    ∀ᶠ i in (u : Filter ι), ∀ᶠ j in (u : Filter ι),
      (y < v i x ↔ v j y < v i x) ∧ (v i x < y ↔ v i x < v j y) := by
  by_cases h : ∀ᶠ j in (u : Filter ι), v j y = y
  · exact Eventually.of_forall fun i => h.mono fun j hj => by simp [hj]
  have hne : ∀ᶠ i in (u : Filter ι), v i x ≠ y := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact ((hv x).eventually_lt_const hxy).mono fun _ h' => h'.ne
    · exact Ultrafilter.eventually_not.mpr h
    · exact ((hv x).eventually_const_lt hyx).mono fun _ h' => h'.ne'
  filter_upwards [hne] with i hi
  rcases lt_or_gt_of_ne hi with hh | hh
  · filter_upwards [(hv y).eventually_const_lt hh] with j hj
    exact ⟨iff_of_false hh.not_gt hj.not_gt, iff_of_true hh hj⟩
  · filter_upwards [(hv y).eventually_lt_const hh] with j hj
    exact ⟨iff_of_true hh hj, iff_of_false hh.not_gt hj.not_gt⟩

lemma lift_limit [t : TopologicalSpace G] [IsTopologicalGroup G] {ι : Type*}
    (u : Ultrafilter ι) (v : ι → G) (ht : fine ≤ t)
    (hl : LeftClose (u : Filter ι) v)
    (hv : ∀ x : ℝ, Tendsto (fun i => v i x) (u : Filter ι) (𝓝 x)) :
    Tendsto v (u : Filter ι) (𝓝 1) := by
  classical
  intro U hU
  change ∀ᶠ i in (u : Filter ι), v i ∈ U
  obtain ⟨V,hV,hVV⟩ := three U hU
  obtain ⟨F,hF⟩ := fine_fin V (nhds_mono ht hV)
  obtain ⟨S,hS,hD⟩ := hl V hV
  let P (i j : ι) (x y : ℝ) := (y < v i x ↔ v j y < v i x) ∧ (v i x < y ↔ v i x < v j y)
  have hC : ∀ᶠ i in (u : Filter ι), ∀ x ∈ F, ∀ y ∈ F, ∀ᶠ j in (u : Filter ι), P i j x y := by
    apply (F.eventually_all).mpr
    intro x hx
    exact (F.eventually_all).mpr fun y hy => cut_stable u v hv x y
  filter_upwards [hS,hC] with i hi hI
  have hJ : ∀ᶠ j in (u : Filter ι), ∀ x ∈ F, ∀ y ∈ F, P i j x y :=
    (F.eventually_all).mpr fun x hx => (F.eventually_all).mpr (hI x hx)
  obtain ⟨j,hj,hij⟩ := (show (∀ᶠ j in (u : Filter ι), j ∈ S) from hS).and hJ |>.exists
  let d := (v j)⁻¹ * v i
  have hc : ∀ x ∈ F, ∀ z ∈ F, (z < d x ↔ z < v i x) ∧ (d x < z ↔ v i x < z) := by
    intro x hx z hz
    have h := hij x hx z hz
    change (z < (v j)⁻¹ (v i x) ↔ z < v i x) ∧ ((v j)⁻¹ (v i x) < z ↔ v i x < z)
    exact ⟨((v j).strictMono.lt_iff_lt.symm.trans (by simp)).trans h.1.symm,
      ((v j).strictMono.lt_iff_lt.symm.trans (by simp)).trans h.2.symm⟩
  obtain ⟨k,hk,hki⟩ := match_fin F F d (v i) hc
  let w := (k*d)⁻¹ * v i
  have hw : ∀ x ∈ F, w x = x := by
    intro x hx
    have hh : (k*d) x = v i x := hki x hx
    change (k*d)⁻¹ (v i x) = x
    rw [← hh, inv_app_self]
  have hW := hVV k (hF k hk) d (hD j hj i hi) w (hF w hw)
  simpa only [w, ← mul_assoc, mul_inv_cancel, one_mul] using hW

lemma auto_converge [t : TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ι : Type*}
    (u : Ultrafilter ι) (v : ι → G) (ht : fine ≤ t)
    (hl : LeftClose (u : Filter ι) v) (hr : LeftClose (u : Filter ι) (fun i => (v i)⁻¹)) :
    ∃ g : G, Tendsto v (u : Filter ι) (𝓝 g) := by
  obtain ⟨g,hg⟩ := auto_limit u v hl hr
  let w (i : ι) := g⁻¹ * v i
  have hC : LeftClose (u : Filter ι) w := by
    intro U hU
    obtain ⟨S,hS,hP⟩ := hl U hU
    refine ⟨S,hS,fun i hi j hj => ?_⟩
    simpa [w, mul_assoc] using hP i hi j hj
  have hw (x : ℝ) : Tendsto (fun i => w i x) (u : Filter ι) (𝓝 x) := by
    have hc : Continuous (fun y : ℝ => g⁻¹ y) := (g⁻¹).toHomeomorph.continuous
    have HH := hc.continuousAt.tendsto.comp (hg x)
    simpa [w, Function.comp_def] using HH
  refine ⟨g, ?_⟩
  have hp := (lift_limit u w ht hC hw).const_mul g
  simpa [w, ← mul_assoc] using hp

lemma mkTopology (t : TopologicalSpace G) (h : @IsTopologicalGroup G t _) : ∃ s : GroupTopology G, s.toTopologicalSpace = t := by
  let : TopologicalSpace G := t
  let : IsTopologicalGroup G := h
  exact ⟨{ toTopologicalSpace := t, continuous_mul := continuous_mul, continuous_inv := continuous_inv }, rfl⟩

lemma coe_le (t s : GroupTopology G) : (t ≤ s) ↔ t.toTopologicalSpace ≤ s.toTopologicalSpace := Iff.rfl

end OMA271128

open OMA271128 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271128.main) := by
  intro h
  obtain ⟨t, ht⟩ := mkTopology fine fine_group
  obtain ⟨s, hs⟩ := mkTopology coarse coarse_group
  have hT : @T2Space G t.toTopologicalSpace := ht ▸ pt_t2 D.mk (fun _ _ h => D.mk.inj h)
  have hS : @T2Space G s.toTopologicalSpace := hs ▸ pt_t2 (id : ℝ → ℝ) Function.injective_id
  have hc : IsCompletelyMinimal t := by
    intro q hq hqT
    have hqt := (coe_le t q).mp hq
    rw [ht] at hqt
    let : TopologicalSpace G := q.toTopologicalSpace
    let : IsTopologicalGroup G := q.toIsTopologicalGroup
    let : T2Space G := hqT
    apply complete_from
    intro u hl hr
    obtain ⟨g,hg⟩ := auto_converge u id hqt hl hr
    exact ⟨g, by simpa only [Tendsto, Filter.map_id] using hg⟩
  apply (h G t hT hc)
  refine ⟨s, lt_of_le_not_ge ((coe_le t s).mpr (ht ▸ hs ▸ finer)) ?_, hS⟩
  intro hh
  have hh' := (coe_le s t).mp hh
  rw [hs, ht] at hh'
  exact not_eq (le_antisymm hh' finer)

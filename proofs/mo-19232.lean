import OMAStatements.S_mo_19232

open CategoryTheory OMA.S_mo_19232 Finset Filter
open scoped BigOperators

namespace OMA.ProperRealization

abbrev P (n : SimplexCategory) := (SimplexCategory.toTop₀.obj n : Type)
abbrev I (n : SimplexCategory) := Fin (n.len + 1)
abbrev L (X : SimplicialObject TopCat) (n : SimplexCategory) := (X.obj (Opposite.op n) : Type _)
abbrev fn {a b : SimplexCategory} (f : a ⟶ b) := SimplexCategory.Hom.toOrderHom f
noncomputable abbrev push {a b : SimplexCategory} (f : a ⟶ b) : P a → P b := (SimplexCategory.toTop₀.map f).hom
abbrev pull (X : SimplicialObject TopCat) {a b : SimplexCategory} (f : a ⟶ b) : L X b → L X a := (X.map f.op).hom
abbrev app {X Y : SimplicialObject TopCat} (f : X ⟶ Y) (a : SimplexCategory) : L X a → L Y a := (f.app (Opposite.op a)).hom
abbrev q (X : SimplicialObject TopCat) (a : SimplexCategory) (x : L X a) (t : P a) : Realization X := Quot.mk _ ⟨a, (x,t)⟩

lemma pull_comp (X : SimplicialObject TopCat) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (x : L X c) :
    pull X (f ≫ g) x = pull X f (pull X g x) := by
  change ((X.map (g.op ≫ f.op)).hom) x = _
  rw [Functor.map_comp]
  rfl
lemma pull_id (X : SimplicialObject TopCat) (a : SimplexCategory) (x : L X a) : pull X (𝟙 a) x = x := by
  exact congrArg (fun f : X.obj (Opposite.op a) ⟶ X.obj (Opposite.op a) => f.hom x) (X.map_id (Opposite.op a))
lemma natural {X Y : SimplicialObject TopCat} (f : X ⟶ Y) {a b : SimplexCategory} (g : a ⟶ b) (x : L X b) :
    app f a (pull X g x) = pull Y g (app f b x) :=
  congrArg (fun k : X.obj (Opposite.op b) ⟶ Y.obj (Opposite.op a) => k.hom x) (f.naturality g.op)
lemma q_rel (X : SimplicialObject TopCat) {a b : SimplexCategory} (g : a ⟶ b) (x : L X b) (t : P a) :
    q X a (pull X g x) t = q X b x (push g t) := Quot.sound ⟨a,b,g,x,t,rfl,rfl⟩
lemma q_nat {X Y : SimplicialObject TopCat} (f : X ⟶ Y) (a : SimplexCategory) (x : L X a) (t : P a) :
    realizationMap f (q X a x t) = q Y a (app f a x) t := rfl
lemma continuous_q (X : SimplicialObject TopCat) (a : SimplexCategory) :
    Continuous (fun p : L X a × P a => q X a p.1 p.2) :=
  isQuotientMap_quot_mk.continuous.comp (continuous_sigmaMk (σ := fun n => L X n × P n) (i := a))
lemma open_real (X : SimplicialObject TopCat) (U : Set (Realization X)) :
    IsOpen U ↔ ∀ a : SimplexCategory, IsOpen ((fun p : L X a × P a => q X a p.1 p.2) ⁻¹' U) := by
  rw [← (isQuotientMap_quot_mk (r := realizationRel X)).isOpen_preimage, isOpen_sigma_iff]
  rfl
lemma closed_real (X : SimplicialObject TopCat) (U : Set (Realization X)) :
    IsClosed U ↔ ∀ a : SimplexCategory, IsClosed ((fun p : L X a × P a => q X a p.1 p.2) ⁻¹' U) := by
  simp only [← isOpen_compl_iff, open_real, Set.preimage_compl]
lemma proper_push {a b : SimplexCategory} (g : a ⟶ b) : IsProperMap (push g) := by
  let : CompactSpace (P a) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (I a))
  let : T2Space (P b) := by change T2Space ↥(stdSimplex ℝ (I b)); infer_instance
  exact Continuous.isProperMap (SimplexCategory.toTop₀.map g).hom.continuous

lemma weights {n : SimplexCategory} (t : P n) : (∑ i : I n, t.val i) = 1 := t.property.2
lemma nonneg {n : SimplexCategory} (t : P n) (i : I n) : 0 ≤ t.val i := t.property.1 i
lemma push_val {a b : SimplexCategory} (f : a ⟶ b) (t : P a) (j : I b) :
    (push f t).val j = ∑ i : I a with fn f i = j, t.val i := by
  change (FunOnFinite.linearMap ℝ ℝ (⇑(ConcreteCategory.hom f))) t.val j = _
  rw [FunOnFinite.linearMap_apply_apply]
  rfl

noncomputable def pref {n : SimplexCategory} (t : P n) (k : ℕ) : ℝ :=
  ∑ i : I n with i.val < k, t.val i
lemma pref_zero {n : SimplexCategory} (t : P n) : pref t 0 = 0 := by simp [pref]
lemma pref_last {n : SimplexCategory} (t : P n) : pref t (n.len + 1) = 1 := by
  rw [pref, ← weights t]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact i.isLt
lemma pref_mono {n : SimplexCategory} (t : P n) : Monotone (pref t) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact lt_of_lt_of_le hi hab
  · intro i _ _
    exact nonneg t i
lemma pref_next {n : SimplexCategory} (t : P n) (i : I n) :
    pref t (i.val + 1) = pref t i.val + t.val i := by
  classical
  unfold pref
  have he : (univ.filter (fun j : I n => j.val < i.val + 1)) =
      insert i (univ.filter (fun j : I n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  rw [he, sum_insert (by simp), add_comm]
lemma pref_push {a b : SimplexCategory} (f : a ⟶ b) (t : P a) (k : ℕ) :
    pref (push f t) k = ∑ i : I a with (fn f i).val < k, t.val i := by
  classical
  unfold pref
  simp only [push_val]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => fn f i)
    (s := univ.filter (fun i : I a => (fn f i).val < k))
    (t := univ.filter (fun j : I b => j.val < k)) (by simp) t.val]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hj, h⟩, And.right⟩
lemma continuous_pref (a : SimplexCategory) (k : ℕ) : Continuous (fun t : P a => pref t k) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).comp (continuous_subtype_val : Continuous (fun t : P a => t.val))

noncomputable def cuts {n : SimplexCategory} (t : P n) : Finset ℝ :=
  Finset.univ.image (fun i : Fin (n.len + 2) => pref t i.val)
lemma cut_mem {n : SimplexCategory} (t : P n) (k : ℕ) (hk : k ≤ n.len + 1) : pref t k ∈ cuts t := by
  classical
  exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
lemma cut_bounds {n : SimplexCategory} {t : P n} {r : ℝ} (hr : r ∈ cuts t) : r ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨by simpa only [pref_zero] using pref_mono t (Nat.zero_le k.val),
    by simpa only [pref_last] using pref_mono t (show k.val ≤ n.len + 1 by have := k.isLt; omega)⟩
lemma cuts_card {n : SimplexCategory} (t : P n) : (cuts t).card ≤ n.len + 2 := by
  classical
  simpa [cuts] using (Finset.card_image_le (s := (univ : Finset (Fin (n.len+2)))) (f := fun i => pref t i.val))
noncomputable def slab {n : SimplexCategory} (t : P n) (i : I n) :=
  Set.Ioo (pref t i.val) (pref t (i.val + 1))
lemma slab_bounds {n : SimplexCategory} {t : P n} {i : I n} {r : ℝ} (hr : r ∈ slab t i) : r ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨lt_of_le_of_lt (by simpa only [pref_zero] using pref_mono t (Nat.zero_le i.val)) hr.1,
    lt_of_lt_of_le hr.2 (by simpa only [pref_last] using pref_mono t (show i.val + 1 ≤ n.len + 1 from i.isLt))⟩
lemma slab_order {n : SimplexCategory} {t : P n} {i j : I n} {r s : ℝ}
    (hr : r ∈ slab t i) (hs : s ∈ slab t j) (hrs : r ≤ s) : i ≤ j := by
  by_contra! h
  have hh : pref t (j.val + 1) ≤ pref t i.val := pref_mono t (show j.val + 1 ≤ i.val from h)
  exact (not_lt_of_ge hh) (hr.1.trans (hrs.trans_lt hs.2))
lemma slab_unique {n : SimplexCategory} {t : P n} {i j : I n} {r : ℝ} (hi : r ∈ slab t i) (hj : r ∈ slab t j) : i = j :=
  le_antisymm (slab_order hi hj le_rfl) (slab_order hj hi le_rfl)
lemma slab_exists {n : SimplexCategory} (t : P n) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : r ∉ cuts t) : ∃ i : I n, r ∈ slab t i := by
  classical
  have h : ∃ k : ℕ, r < pref t k := ⟨n.len + 1, by rw [pref_last]; exact hr.2⟩
  have hp : r < pref t (Nat.find h) := Nat.find_spec h
  have hb : Nat.find h ≤ n.len + 1 := Nat.find_min' h (by rw [pref_last]; exact hr.2)
  have hz : 0 < Nat.find h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pref_zero] at hp
    exact (not_lt_of_ge hr.1.le) hp
  let i : I n := ⟨Nat.find h - 1, by omega⟩
  have hi : i.val + 1 = Nat.find h := by change Nat.find h - 1 + 1 = _; omega
  refine ⟨i, lt_of_le_of_ne (le_of_not_gt (Nat.find_min h (by omega))) ?_, hi ▸ hp⟩
  exact fun he => hn (he ▸ cut_mem t i.val i.isLt.le)
lemma slab_push {a b : SimplexCategory} (f : a ⟶ b) (t : P a) (i : I a) :
    slab t i ⊆ slab (push f t) (fn f i) := by
  intro r hr
  have h1 : pref (push f t) (fn f i).val ≤ pref t i.val := by
    rw [pref_push, pref]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact lt_of_not_ge (fun hij => (not_lt_of_ge ((fn f).monotone hij)) hj)
    · intro j _ _; exact nonneg t j
  have h2 : pref t (i.val + 1) ≤ pref (push f t) ((fn f i).val + 1) := by
    rw [pref_push, pref]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact Nat.lt_succ_of_le ((fn f).monotone (Nat.le_of_lt_succ hj))
    · intro j _ _; exact nonneg t j
  exact ⟨h1.trans_lt hr.1, hr.2.trans_le h2⟩

lemma pref_diff {c : SimplexCategory} (u : P c) (v : ℕ → ℝ) (h0 : v 0 = 0)
    (hu : ∀ i : I c, u.val i = v (i.val + 1) - v i.val) :
    ∀ k ≤ c.len + 1, pref u k = v k := by
  intro k
  induction k with
  | zero => intro _; rw [pref_zero, h0]
  | succ k ih =>
    intro hk
    let i : I c := ⟨k, hk⟩
    change pref u (i.val + 1) = _
    rw [pref_next, hu, ih (Nat.le_of_succ_le hk)]
    change v k + (v (k+1) - v k) = v (k+1)
    ring

lemma push_from_slabs {a c : SimplexCategory} (t : P a) (u : P c) (g : c ⟶ a) (r : I c → ℝ)
    (gr : ∀ i, r i ∈ slab u i ∧ r i ∈ slab t (fn g i))
    (hc : ∀ k ≤ a.len + 1, ∃ j ≤ c.len + 1, pref t k = pref u j) : push g u = t := by
  have h : ∀ k ≤ a.len + 1, pref (push g u) k = pref t k := by
    intro k hk
    obtain ⟨j, _, hkj⟩ := hc k hk
    rw [pref_push, hkj, pref]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm (n : SimplexCategory) (s : P n) (ii : I n) {x : ℝ} (hx : x ∈ slab s ii) (k : ℕ) :
        ii.val < k ↔ x < pref s k := by
      constructor
      · intro h; exact hx.2.trans_le (pref_mono s h)
      · intro h; by_contra! he; exact (not_lt_of_ge (pref_mono s he)) (hx.1.trans h)
    rw [hm a t _ (gr i).2, hm c u _ (gr i).1, hkj]
  apply Subtype.ext
  funext i
  have h1 := h i.val i.isLt.le
  have h2 := h (i.val + 1) i.isLt
  rw [pref_next, pref_next, h1] at h2
  linarith

lemma refine_sub {a c : SimplexCategory} (t : P a) (u : P c)
    (hu : ∀ i : I c, pref u i.val < pref u (i.val + 1))
    (hc : ∀ k ≤ a.len + 1, ∃ j ≤ c.len + 1, pref t k = pref u j) : ∃ g : c ⟶ a, push g u = t := by
  classical
  choose r hr using fun i : I c => exists_between (hu i)
  have hr' (i : I c) : r i ∈ slab u i := hr i
  have hn (i : I c) : r i ∉ cuts t := by
    intro hi
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp hi
    obtain ⟨j, _, hj⟩ := hc k.val (by have := k.isLt; omega)
    have e : r i = pref u j := he.symm.trans hj
    rcases le_or_gt j i.val with hij | hij
    · have h := (hr i).1
      rw [e] at h
      exact (not_lt_of_ge (pref_mono u hij)) h
    · have h := (hr i).2
      rw [e] at h
      exact (not_lt_of_ge (pref_mono u hij)) h
  choose g hg using fun i : I c => slab_exists t (slab_bounds (hr' i)) (hn i)
  have hmono : Monotone g := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact slab_order (hg i) (hg j) (((hr i).2.trans_le (pref_mono u hij)).trans (hr j).1).le
  let G : c ⟶ a := SimplexCategory.Hom.mk ⟨g, hmono⟩
  exact ⟨G, push_from_slabs t u G r (fun i => ⟨hr' i, hg i⟩) hc⟩

lemma simplex_of_cuts (C : Finset ℝ) (h0 : (0 : ℝ) ∈ C) (h1 : (1 : ℝ) ∈ C)
    (hC : ∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (c : SimplexCategory) (u : P c), c.len + 2 = C.card ∧
      (∀ i : I c, pref u i.val < pref u (i.val + 1)) ∧
      ∀ x ∈ C, ∃ j ≤ c.len + 1, x = pref u j := by
  classical
  have h02 : ({0, 1} : Finset ℝ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : 2 ≤ C.card := by simpa using Finset.card_le_card h02
  let c : SimplexCategory := SimplexCategory.mk (C.card - 2)
  have hc : c.len + 2 = C.card := by change C.card - 2 + 2 = C.card; omega
  let e := C.orderIsoOfFin hc.symm
  let v (k : ℕ) : ℝ := if h : k < c.len + 2 then (e ⟨k,h⟩).val else 1
  have vb (i : Fin (c.len + 2)) : v i.val = (e i).val := dif_pos i.isLt
  have vm {j k : ℕ} (hjk : j < k) (hk : k ≤ c.len + 1) : v j < v k := by
    let J : Fin (c.len + 2) := ⟨j, by omega⟩
    let K : Fin (c.len + 2) := ⟨k, by omega⟩
    change v J.val < v K.val
    rw [vb, vb]
    exact e.strictMono hjk
  have vz : v 0 = 0 := by
    let i : Fin (c.len + 2) := e.symm ⟨0,h0⟩
    have hv : v i.val = 0 := by rw [vb, OrderIso.apply_symm_apply]
    have he : v 0 = (e 0).val := vb 0
    refine le_antisymm ?_ (he ▸ (hC _ (e 0).property).1)
    by_cases hi : i.val = 0
    · simpa only [hi] using hv.le
    · exact (vm (Nat.pos_of_ne_zero hi) (by have := i.isLt; omega)).le.trans hv.le
  have ve : v (c.len + 1) = 1 := by
    let i : Fin (c.len + 2) := e.symm ⟨1,h1⟩
    have hv : v i.val = 1 := by rw [vb, OrderIso.apply_symm_apply]
    have he : v (c.len + 1) = (e (Fin.last (c.len + 1))).val := vb (Fin.last (c.len + 1))
    refine le_antisymm (he ▸ (hC _ (e _).property).2) ?_
    by_cases hi : i.val = c.len + 1
    · simpa only [hi] using hv.ge
    · exact hv.ge.trans (vm (by have := i.isLt; omega) le_rfl).le
  let u : P c := ⟨fun i => v (i.val + 1) - v i.val, fun i => sub_nonneg.mpr (vm (Nat.lt_succ_self _) i.isLt).le, by
    rw [Fin.sum_univ_eq_sum_range (fun k => v (k+1) - v k), Finset.sum_range_sub, vz, ve, sub_zero]⟩
  have hp := pref_diff u v vz (fun _ => rfl)
  refine ⟨c, u, hc, fun i => ?_, fun x hx => ?_⟩
  · rw [hp _ i.isLt.le, hp _ i.isLt]
    exact vm (Nat.lt_succ_self _) i.isLt
  · let i := e.symm ⟨x,hx⟩
    have hi : i.val ≤ c.len + 1 := by have := i.isLt; omega
    refine ⟨i.val, hi, ?_⟩
    rw [hp _ hi, vb, OrderIso.apply_symm_apply]

lemma refine_pair {a b : SimplexCategory} (t : P a) (s : P b) :
    ∃ (c : SimplexCategory) (u : P c) (g : c ⟶ a) (h : c ⟶ b),
    c.len ≤ a.len+b.len+2 ∧ (∀ i : I c, pref u i.val < pref u (i.val+1)) ∧ push g u = t ∧ push h u = s := by
  classical
  let C := cuts t ∪ cuts s
  have h0 : (0 : ℝ) ∈ C := Finset.mem_union_left _ (pref_zero t ▸ cut_mem t 0 (by omega))
  have h1 : (1 : ℝ) ∈ C := Finset.mem_union_left _ (pref_last t ▸ cut_mem t (a.len+1) le_rfl)
  have hc (x : ℝ) (hx : x ∈ C) : x ∈ Set.Icc (0 : ℝ) 1 :=
    (Finset.mem_union.mp hx).elim cut_bounds cut_bounds
  obtain ⟨c,u,hu,hs,hsub⟩ := simplex_of_cuts C h0 h1 hc
  obtain ⟨g,hg⟩ := refine_sub t u hs (fun k hk => hsub _ (Finset.mem_union_left _ (cut_mem t k hk)))
  obtain ⟨h,hh⟩ := refine_sub s u hs (fun k hk => hsub _ (Finset.mem_union_right _ (cut_mem s k hk)))
  have hcard : C.card ≤ (cuts t).card + (cuts s).card := Finset.card_union_le _ _
  exact ⟨c,u,g,h,by have := cuts_card t; have := cuts_card s; omega,hs,hg,hh⟩

def Fits {a c : SimplexCategory} (l r : I c → ℝ) (t : P a) (g : c ⟶ a) : Prop :=
  ∀ i, ∃ z ∈ Set.Ioo (l i) (r i), z ∈ slab t (fn g i)
def Ordered {c : SimplexCategory} (l r : I c → ℝ) : Prop := ∀ i j, i < j → r i ≤ l j
lemma avoid {a : SimplexCategory} (t : P a) {l r : ℝ} (h : l < r) : ∃ z ∈ Set.Ioo l r, z ∉ cuts t := by
  by_contra! hh
  exact (Set.Ioo_infinite h) ((cuts t).finite_toSet.subset hh)
lemma fits_pull {a b c : SimplexCategory} {l r : I c → ℝ} (ord : Ordered l r) (f : a ⟶ b) (t : P a)
    (g : c ⟶ b) (hg : Fits l r (push f t) g) :
    ∃ h : c ⟶ a, Fits l r t h ∧ h ≫ f = g := by
  classical
  have H (i : I c) : ∃ (z : ℝ) (j : I a), z ∈ Set.Ioo (l i) (r i) ∧ z ∈ slab t j ∧ fn f j = fn g i := by
    obtain ⟨z, hz, hz'⟩ := hg i
    have hh : max (l i) (pref (push f t) (fn g i).val) < min (r i) (pref (push f t) ((fn g i).val+1)) :=
      (max_lt hz.1 hz'.1).trans (lt_min hz.2 hz'.2)
    obtain ⟨u, hu, hn⟩ := avoid t hh
    have hu1 : u ∈ Set.Ioo (l i) (r i) := ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hu2 : u ∈ slab (push f t) (fn g i) := ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩
    obtain ⟨j,hj⟩ := slab_exists t (slab_bounds hu2) hn
    exact ⟨u,j,hu1,hj,slab_unique (slab_push f t j hj) hu2⟩
  choose z v hv₁ hv₂ hv₃ using H
  have hv : Monotone v := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact slab_order (hv₂ i) (hv₂ j) (((hv₁ i).2.trans_le (ord i j hij)).trans (hv₁ j).1).le
  let h : c ⟶ a := SimplexCategory.Hom.mk ⟨v,hv⟩
  refine ⟨h, fun i => ⟨z i,hv₁ i,hv₂ i⟩, ?_⟩
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact hv₃ i

noncomputable def samples (X : SimplicialObject TopCat) (c : SimplexCategory) (l r : I c → ℝ)
    (ord : Ordered l r) : Realization X → Set (L X c) :=
  Quot.lift (fun p : RealizationPieces X => {x | ∃ g : c ⟶ p.1, Fits l r p.2.2 g ∧ pull X g p.2.1 = x})
    (by
      intro p p' hh
      obtain ⟨a,b,f,x,t,rfl,rfl⟩ := hh
      ext z
      change (∃ g : c ⟶ a, Fits l r t g ∧ pull X g (pull X f x) = z) ↔
        ∃ g : c ⟶ b, Fits l r (push f t) g ∧ pull X g x = z
      constructor
      · rintro ⟨g,hg,rfl⟩
        refine ⟨g ≫ f, fun i => ?_, pull_comp X g f x⟩
        obtain ⟨u,hu,hu'⟩ := hg i
        exact ⟨u,hu,slab_push f t (fn g i) hu'⟩
      · rintro ⟨g,hg,rfl⟩
        obtain ⟨h, hh, rfl⟩ := fits_pull ord f t g hg
        exact ⟨h, hh, (pull_comp X h f x).symm⟩)

noncomputable abbrev left {c : SimplexCategory} (t : P c) (i : I c) := pref t i.val
noncomputable abbrev right {c : SimplexCategory} (t : P c) (i : I c) := pref t (i.val+1)
lemma ordered_slabs {c : SimplexCategory} (t : P c) : Ordered (left t) (right t) := by
  intro i j hij
  exact pref_mono t hij
lemma fits_id {c : SimplexCategory} (t : P c) (ht : ∀ i : I c, left t i < right t i) : Fits (left t) (right t) t (𝟙 c) := by
  intro i
  obtain ⟨z,hz⟩ := exists_between (ht i)
  exact ⟨z,hz,hz⟩
lemma samples_same (X : SimplicialObject TopCat) (c : SimplexCategory) (x : L X c) (t : P c)
    (ht : ∀ i : I c, left t i < right t i) : samples X c (left t) (right t) (ordered_slabs t) (q X c x t) = {x} := by
  ext z
  change (∃ g : c ⟶ c, Fits (left t) (right t) t g ∧ pull X g x = z) ↔ z = x
  constructor
  · rintro ⟨g,hg,rfl⟩
    have he : g = 𝟙 c := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      obtain ⟨u,hu,hu'⟩ := hg i
      exact slab_unique hu' hu
    rw [he, pull_id]
  · intro hz
    subst z
    exact ⟨𝟙 c,fits_id t ht,pull_id X c x⟩

lemma common (X : SimplicialObject TopCat) {a b : SimplexCategory} (x : L X a) (t : P a) (y : L X b) (s : P b)
    (he : q X a x t = q X b y s) : ∃ (c : SimplexCategory) (u : P c) (g : c ⟶ a) (h : c ⟶ b),
      c.len ≤ a.len + b.len + 2 ∧ push g u = t ∧ push h u = s ∧ pull X g x = pull X h y := by
  obtain ⟨c,u,g,h,hc,hu,hg,hh⟩ := refine_pair t s
  have H : q X c (pull X g x) u = q X c (pull X h y) u := by rw [q_rel, q_rel, hg, hh, he]
  have E := congrArg (samples X c (left u) (right u) (ordered_slabs u)) H
  rw [samples_same X c _ u hu, samples_same X c _ u hu] at E
  have hmem : pull X g x ∈ ({pull X h y} : Set (L X c)) := by rw [← E]; simp
  exact ⟨c,u,g,h,hc,hg,hh,Set.mem_singleton_iff.mp hmem⟩

lemma fits_iff {a c : SimplexCategory} (l r : I c → ℝ) (t : P a) (g : c ⟶ a) :
    Fits l r t g ↔ ∀ i, max (l i) (left t (fn g i)) < min (r i) (right t (fn g i)) := by
  constructor
  · intro h i
    obtain ⟨z,hz,hz'⟩ := h i
    exact (max_lt hz.1 hz'.1).trans (lt_min hz.2 hz'.2)
  · intro h i
    obtain ⟨z,hl,hr⟩ := exists_between (h i)
    exact ⟨z, ⟨(le_max_left _ _).trans_lt hl,hr.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt hl,hr.trans_le (min_le_right _ _)⟩⟩

def sampleOpen (X : SimplicialObject TopCat) (c : SimplexCategory) (l r : I c → ℝ) (ord : Ordered l r)
    (V : Set (L X c)) : Set (Realization X) := {p | ∃ x ∈ samples X c l r ord p, x ∈ V}
lemma isOpen_sampleOpen (X : SimplicialObject TopCat) (c : SimplexCategory) (l r : I c → ℝ) (ord : Ordered l r)
    {V : Set (L X c)} (hV : IsOpen V) : IsOpen (sampleOpen X c l r ord V) := by
  rw [open_real]
  intro a
  let F (g : c ⟶ a) (i : I c) : Set (L X a × P a) :=
    {p | max (l i) (left p.2 (fn g i)) < min (r i) (right p.2 (fn g i))}
  have hF (g : c ⟶ a) (i : I c) : IsOpen (F g i) :=
    isOpen_lt (continuous_const.max ((continuous_pref a (fn g i).val).comp continuous_snd))
      (continuous_const.min ((continuous_pref a ((fn g i).val+1)).comp continuous_snd))
  let B (g : c ⟶ a) : Set (L X a × P a) := (fun p : L X a × P a => pull X g p.1) ⁻¹' V
  have he : (fun p : L X a × P a => q X a p.1 p.2) ⁻¹' sampleOpen X c l r ord V = ⋃ g, B g ∩ ⋂ i, F g i := by
    ext p
    constructor
    · rintro ⟨x,⟨g,hg,rfl⟩,hx⟩
      exact Set.mem_iUnion.mpr ⟨g,hx,Set.mem_iInter.mpr ((fits_iff l r p.2 g).mp hg)⟩
    · intro hp
      obtain ⟨g,hg,hf⟩ := Set.mem_iUnion.mp hp
      exact ⟨_,⟨g,(fits_iff l r p.2 g).mpr (Set.mem_iInter.mp hf),rfl⟩,hg⟩
  rw [he]
  exact isOpen_iUnion (fun g => (hV.preimage ((X.map g.op).hom.continuous.comp continuous_fst)).inter
    (isOpen_iInter_of_finite (hF g)))

lemma exists_positive (a : SimplexCategory) : ∃ t : P a, ∀ i : I a, left t i < right t i := by
  let w : ℝ := 1 / (a.len + 1 : ℝ)
  have hw : 0 < w := by dsimp [w]; positivity
  let t : P a := ⟨fun _ => w, fun _ => hw.le, by
    simp [Finset.sum_const, nsmul_eq_mul, w]
    field_simp⟩
  refine ⟨t, fun i => ?_⟩
  change pref t i.val < pref t (i.val+1)
  rw [pref_next]
  exact lt_add_of_pos_right _ hw

lemma reverse {X Y : SimplicialObject TopCat} (f : X ⟶ Y) (hp : IsProperMap (realizationMap f))
    (a : SimplexCategory) : IsProperMap (app f a) := by
  classical
  obtain ⟨t,ht⟩ := exists_positive a
  have cq (Z : SimplicialObject TopCat) : Continuous (fun z : L Z a => q Z a z t) :=
    (continuous_q Z a).comp (continuous_id.prodMk continuous_const)
  rw [isProperMap_iff_ultrafilter] at hp ⊢
  refine ⟨(f.app (Opposite.op a)).hom.continuous, ?_⟩
  intro U y hy
  let Q : L X a → Realization X := fun x => q X a x t
  have hmap : Tendsto (realizationMap f) (↑(U.map Q)) (nhds (q Y a y t)) := by
    rw [Ultrafilter.coe_map]
    change Filter.map (realizationMap f) (Filter.map Q (↑U)) ≤ _
    rw [Filter.map_map]
    exact (cq Y).continuousAt.tendsto.comp hy
  obtain ⟨p,hy',hp'⟩ := hp.2 hmap
  obtain ⟨⟨b,z,s⟩,rfl⟩ := Quot.exists_rep p
  have hsample (i : I a) : ∃ (u : ℝ) (j : I b), u ∈ slab t i ∧ u ∈ slab s j := by
    obtain ⟨u,hu,hn⟩ := avoid s (ht i)
    obtain ⟨j,hj⟩ := slab_exists s (slab_bounds (show u ∈ slab t i from hu)) hn
    exact ⟨u,j,hu,hj⟩
  choose u v hv hv' using hsample
  have hmono : Monotone v := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact slab_order (hv' i) (hv' j) (((hv i).2.trans_le (pref_mono t hij)).trans (hv j).1).le
  let g : a ⟶ b := SimplexCategory.Hom.mk ⟨v,hmono⟩
  have hg : Fits (left t) (right t) s g := fun i => ⟨u i,hv i,hv' i⟩
  let x := pull X g z
  have he : app f a x ∈ samples Y a (left t) (right t) (ordered_slabs t) (q Y b (app f b z) s) :=
    ⟨g,hg,(natural f g z).symm⟩
  change q Y b (app f b z) s = q Y a y t at hy'
  rw [hy', samples_same Y a y t ht] at he
  refine ⟨x,he,?_⟩
  rw [le_nhds_iff]
  intro V hx hV
  let W := sampleOpen X a (left t) (right t) (ordered_slabs t) V
  have hW : W ∈ nhds (q X b z s) :=
    (isOpen_sampleOpen X a _ _ (ordered_slabs t) hV).mem_nhds ⟨x,⟨g,hg,rfl⟩,hx⟩
  have hm := hp' hW
  rw [Ultrafilter.coe_map] at hm
  change Q ⁻¹' W ∈ (U : Filter (L X a)) at hm
  apply Filter.mem_of_superset hm
  intro w hw
  obtain ⟨p,hp,hw'⟩ := hw
  change p ∈ samples X a (left t) (right t) (ordered_slabs t) (q X a w t) at hp
  rw [samples_same X a w t ht] at hp
  exact (Set.mem_singleton_iff.mp hp) ▸ hw'

lemma low_rep (X : SimplicialObject TopCat) (m : ℕ) [SSet.HasDimensionLT (X ⋙ forget TopCat) (m+1)]
    (p : Realization X) : ∃ (b : SimplexCategory) (x : L X b) (t : P b), b.len ≤ m ∧ q X b x t = p := by
  refine Quot.inductionOn p ?_
  rintro ⟨⟨n⟩,x,t⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ m
    · exact ⟨SimplexCategory.mk n,x,t,h,rfl⟩
    · let U := X ⋙ forget TopCat
      have hdeg : x ∈ SSet.degenerate U n := by rw [SSet.degenerate_eq_univ_of_hasDimensionLT U (m+1) n (by omega)]; trivial
      obtain ⟨k,hk,g,_,y,hy⟩ := (SSet.mem_degenerate_iff U x).mp hdeg
      have he : pull X g y = x := hy
      obtain ⟨b,z,u,hb,hz⟩ := ih k hk y (push g t)
      exact ⟨b,z,u,hb,hz.trans (he ▸ (q_rel X g y t).symm)⟩

abbrev Index (m : ℕ) (a : SimplexCategory) := Σ k : Fin (m+a.len+3), SimplexCategory.mk k.val ⟶ a
abbrev deg {m : ℕ} {a : SimplexCategory} (j : Index m a) := SimplexCategory.mk j.1.val
noncomputable abbrev G {X Y : SimplicialObject TopCat} (f : X ⟶ Y) {m : ℕ} {a : SimplexCategory}
    (j : Index m a) : L X (deg j) × P (deg j) → L Y (deg j) × P a := Prod.map (app f (deg j)) (push j.2)
abbrev H (Y : SimplicialObject TopCat) {m : ℕ} {a : SimplexCategory}
    (j : Index m a) : L Y a × P a → L Y (deg j) × P a := Prod.map (pull Y j.2) id

lemma lift_point {X Y : SimplicialObject TopCat} (f : X ⟶ Y) (m : ℕ) [SSet.HasDimensionLT (X ⋙ forget TopCat) (m+1)]
    {a : SimplexCategory} (r : Realization X) (y : L Y a) (t : P a) : realizationMap f r = q Y a y t ↔
    ∃ (j : Index m a) (p : L X (deg j) × P (deg j)), q X (deg j) p.1 p.2 = r ∧ G f j p = H Y j (y,t) := by
  constructor
  · intro hr
    obtain ⟨b,x,s,hb,he⟩ := low_rep X m r
    rw [← he, q_nat] at hr
    obtain ⟨⟨c⟩,u,g,h,hc,hg,hh,hxy⟩ := common Y (app f b x) s y t hr
    let j : Index m a := ⟨⟨c, by dsimp at hc; omega⟩,h⟩
    refine ⟨j, (pull X g x,u), ?_, ?_⟩
    · change q X (SimplexCategory.mk c) (pull X g x) u = r
      rw [q_rel, hg, he]
    · change (app f (SimplexCategory.mk c) (pull X g x), push h u) = (pull Y h y, t)
      rw [natural, hxy, hh]
  · rintro ⟨j,⟨x,u⟩,he,hp⟩
    have hx : app f (deg j) x = pull Y j.2 y := congrArg Prod.fst hp
    have hu : push j.2 u = t := congrArg Prod.snd hp
    rw [← he, q_nat, hx, q_rel, hu]

lemma forward {X Y : SimplicialObject TopCat} (f : X ⟶ Y) (m : ℕ) [SSet.HasDimensionLT (X ⋙ forget TopCat) (m+1)]
    (hp : ∀ n : ℕ, IsProperMap (app f (SimplexCategory.mk n))) : IsProperMap (realizationMap f) := by
  have hG {a : SimplexCategory} (j : Index m a) : IsProperMap (G f j) := (hp j.1.val).prodMap (proper_push j.2)
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_def.mpr
    intro V hV
    rw [open_real]
    intro a
    let F : L X a × P a → L Y a × P a := Prod.map (app f a) id
    have hF : Continuous F := (f.app (Opposite.op a)).hom.continuous.prodMap continuous_id
    exact ((continuous_q Y a).comp hF).isOpen_preimage _ hV
  · intro U hU
    rw [closed_real]
    intro a
    let C (j : Index m a) := (G f j) '' ((fun p : L X (deg j) × P (deg j) => q X (deg j) p.1 p.2) ⁻¹' U)
    have he : (fun p : L Y a × P a => q Y a p.1 p.2) ⁻¹' (realizationMap f '' U) = ⋃ j : Index m a, (H Y j) ⁻¹' C j := by
      ext p
      rcases p with ⟨y,t⟩
      constructor
      · rintro ⟨r,hr,h⟩
        obtain ⟨j,p,he,hp⟩ := (lift_point f m r y t).mp h
        have hq : q X (deg j) p.1 p.2 ∈ U := by rw [he]; exact hr
        exact Set.mem_iUnion.mpr ⟨j,p,hq,hp⟩
      · intro hh
        obtain ⟨j,p,hm,hp⟩ := Set.mem_iUnion.mp hh
        exact ⟨_,hm,(lift_point f m _ y t).mpr ⟨j,p,rfl,hp⟩⟩
    rw [he]
    apply isClosed_iUnion_of_finite
    intro j
    exact ((hG j).isClosedMap _ (hU.preimage (continuous_q X _))).preimage
      ((Y.map j.2.op).hom.continuous.prodMap continuous_id)
  · refine fun r => Quot.inductionOn r ?_
    rintro ⟨a,y,t⟩
    let C (j : Index m a) := (fun p : L X (deg j) × P (deg j) => q X (deg j) p.1 p.2) ''
      ((G f j) ⁻¹' {H Y j (y,t)})
    have he : realizationMap f ⁻¹' {q Y a y t} = ⋃ j, C j := by
      ext r
      constructor
      · intro hr
        obtain ⟨j,p,hq,hp⟩ := (lift_point f m r y t).mp hr
        exact Set.mem_iUnion.mpr ⟨j,p,hp,hq⟩
      · intro hh
        obtain ⟨j,p,hp,hq⟩ := Set.mem_iUnion.mp hh
        exact (lift_point f m r y t).mpr ⟨j,p,hq,hp⟩
    change IsCompact (realizationMap f ⁻¹' {q Y a y t})
    rw [he]
    exact isCompact_iUnion (fun j => ((hG j).isCompact_preimage isCompact_singleton).image (continuous_q X _))

end OMA.ProperRealization

open OMA.ProperRealization

theorem OMA.solution : type_of% @OMA.S_mo_19232.main := by
  intro m X Y f hx _
  exact ⟨forward f m, fun hp n => reverse f hp (SimplexCategory.mk n)⟩
import OMAStatements.S_mo_452771

/-!
# A flow for two enumerations of the natural numbers

The two enumerations give a locally finite graph. Failure of the interval condition
gives cut capacities bounded below, with individual capacities tending to zero.
Hahn–Banach then gives a flow whose divergence is the indicator of vertex zero.
-/

open Filter Finset
open scoped BigOperators ENNReal Topology

namespace Rearrangement452771

noncomputable section

abbrev Edge := Bool × ℕ

def order (σ : Equiv.Perm ℕ) (b : Bool) : Equiv.Perm ℕ := if b then σ else 1
def src (σ : Equiv.Perm ℕ) (e : Edge) : ℕ := order σ e.1 e.2
def dst (σ : Equiv.Perm ℕ) (e : Edge) : ℕ := order σ e.1 (e.2 + 1)

@[simp] theorem src_false (σ : Equiv.Perm ℕ) (j : ℕ) : src σ (false,j) = j := rfl
@[simp] theorem dst_false (σ : Equiv.Perm ℕ) (j : ℕ) : dst σ (false,j) = j+1 := rfl
@[simp] theorem src_true (σ : Equiv.Perm ℕ) (j : ℕ) : src σ (true,j) = σ j := rfl
@[simp] theorem dst_true (σ : Equiv.Perm ℕ) (j : ℕ) : dst σ (true,j) = σ (j+1) := rfl

def win (n : ℕ) : Finset Edge := univ.product (range n)

@[simp] theorem mem_win {n : ℕ} {e : Edge} : e ∈ win n ↔ e.2 < n := by simp [win]

def cuts (σ : Equiv.Perm ℕ) (χ : ℕ → Bool) (n : ℕ) : Finset Edge :=
  (win n).filter (fun e => χ (src σ e) ≠ χ (dst σ e))

@[simp] theorem mem_cuts {σ : Equiv.Perm ℕ} {χ : ℕ → Bool} {n : ℕ} {e : Edge} :
    e ∈ cuts σ χ n ↔ e.2 < n ∧ χ (src σ e) ≠ χ (dst σ e) := by simp [cuts]

theorem cuts_mono (σ : Equiv.Perm ℕ) (χ : ℕ → Bool) : Monotone (cuts σ χ) := by
  intro m n h e he
  simp only [mem_cuts] at he ⊢
  exact ⟨he.1.trans_le h, he.2⟩

def ind (s : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ s)

@[simp] theorem ind_true {s : Finset ℕ} {i : ℕ} : ind s i = true ↔ i ∈ s := by simp [ind]
@[simp] theorem ind_false {s : Finset ℕ} {i : ℕ} : ind s i = false ↔ i ∉ s := by simp [ind]

theorem bounded (s : Finset ℕ) : ∃ n, s ⊆ range n := by
  refine ⟨s.sup id + 1, ?_⟩
  intro i hi
  exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

theorem incident_bound (σ : Equiv.Perm ℕ) (s : Finset ℕ) :
    ∃ n, ∀ e, src σ e ∈ s ∨ dst σ e ∈ s → e ∈ win n := by
  obtain ⟨n, hn⟩ := bounded (s ∪ s.image σ.symm)
  refine ⟨n, ?_⟩
  rintro ⟨b,j⟩ he
  cases b <;> simp only [src_false, dst_false, src_true, dst_true] at he
  · rcases he with he | he
    · exact mem_win.mpr (mem_range.mp (hn (mem_union_left _ he)))
    · exact mem_win.mpr (Nat.lt_of_succ_lt (mem_range.mp (hn (mem_union_left _ he))))
  · rcases he with he | he
    · have h := mem_image_of_mem σ.symm he
      simp only [Equiv.symm_apply_apply] at h
      exact mem_win.mpr (mem_range.mp (hn (mem_union_right _ h)))
    · have h := mem_image_of_mem σ.symm he
      simp only [Equiv.symm_apply_apply] at h
      exact mem_win.mpr (Nat.lt_of_succ_lt (mem_range.mp (hn (mem_union_right _ h))))

/-- Associate an interval to each place where the indicator changes from true to false. -/
theorem runs (χ : ℕ → Bool) (R k : ℕ)
    (hR : ∀ i ≥ R, χ i = false)
    (hcard : ((range R).filter (fun j => χ j = true ∧ χ (j+1) = false)).card ≤ k) :
    OMA.S_mo_452771.IsUnionOfIntervals k {i | χ i = true} := by
  classical
  let ends := (range R).filter (fun j => χ j = true ∧ χ (j+1) = false)
  have hend (j : ends) : χ j = true := (mem_filter.mp j.property).2.1
  let P (j : ends) (l : ℕ) := l ≤ j.val ∧ ∀ x ∈ Set.Icc l j.val, χ x = true
  have hp (j : ends) : ∃ l, P j l := by
    refine ⟨j, le_rfl, ?_⟩
    intro x hx
    obtain rfl : x = j.val := le_antisymm hx.2 hx.1
    exact hend j
  let f := (Finset.equivFin ends).symm
  refine ⟨ends.card, hcard, (fun j => Nat.find (hp (f j))), (fun j => (f j).val), ?_⟩
  ext i
  constructor
  · intro hi
    change χ i = true at hi
    have hex : ∃ m, i ≤ m ∧ χ m = false := ⟨max i R, le_max_left .., hR _ (le_max_right ..)⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have him : i < m := lt_of_le_of_ne hm.1 (by
      intro he
      have hfalse : χ m = false := hm.2
      rw [← he, hi] at hfalse
      contradiction)
    let j := m - 1
    have hjm : j + 1 = m := by dsimp [j]; omega
    have hij : i ≤ j := by dsimp [j]; omega
    have hj (x) (hx : x ∈ Set.Icc i j) : χ x = true := by
      cases hχ : χ x
      · exact False.elim (Nat.find_min hex (by have := hx.2; omega) ⟨hx.1, hχ⟩)
      · rfl
    have hje : j ∈ ends := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hj j ⟨hij,le_rfl⟩, ?_⟩
      · by_contra! h
        have := hR j h
        rw [hj j ⟨hij,le_rfl⟩] at this
        contradiction
      · rw [hjm]
        exact hm.2
    let je : ends := ⟨j, hje⟩
    have hl := Nat.find_min' (hp je) (show P je i from ⟨hij, hj⟩)
    exact Set.mem_iUnion.mpr ⟨(Finset.equivFin ends) je, by simpa [f] using And.intro hl hij⟩
  · intro hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    exact (Nat.find_spec (hp (f j))).2 i hj

theorem intervals_of_cut (σ : Equiv.Perm ℕ) (b : Bool) (s : Finset ℕ) (k : ℕ)
    (h : ∀ n, (cuts σ (ind s) n).card ≤ k) :
    OMA.S_mo_452771.IsUnionOfIntervals k {i | order σ b i ∈ s} := by
  obtain ⟨R, hR⟩ := bounded (s.image (order σ b).symm)
  have heq : {i | order σ b i ∈ s} = {i | ind s (order σ b i) = true} := by
    ext i
    exact ind_true.symm
  rw [heq]
  apply runs (fun i => ind s (order σ b i)) R k
  · intro i hi
    apply ind_false.mpr
    intro hm
    have hmem := mem_image_of_mem (order σ b).symm hm
    rw [Equiv.symm_apply_apply] at hmem
    exact (not_lt_of_ge hi) (mem_range.mp (hR hmem))
  · refine (card_le_card_of_injOn (f := fun j => (b,j)) ?_ ?_).trans (h R)
    · intro j hj
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp hj
      exact mem_cuts.mpr ⟨mem_range.mp hr, by simp [src,dst,h1,h2]⟩
    · intro i _ j _ hij
      exact congrArg Prod.snd hij

theorem large_cuts (σ : Equiv.Perm ℕ) (hσ : ¬ OMA.S_mo_452771.IntervalCondition σ) (k : ℕ) :
    ∃ r, ∀ s : Finset ℕ, range r ⊆ s → ∃ n, k < (cuts σ (ind s) n).card := by
  classical
  by_contra! hall
  choose T hT cutT using hall
  let A : ℕ → Finset ℕ := Nat.rec (T 1) (fun i S => T (max (i + 2) (S.sup id + 1)))
  have hstep (i : ℕ) : A i ⊆ A (i+1) := by
    intro x hx
    change x ∈ T (max (i + 2) ((A i).sup id + 1))
    exact hT _ (mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le
      (le_max_right ..)))
  have hcover (i : ℕ) : range (i+1) ⊆ A i := by
    cases i with
    | zero => exact hT 1
    | succ i =>
      intro x hx
      exact hT _ (mem_range.mpr ((mem_range.mp hx).trans_le (le_max_left ..)))
  have hcut (i n : ℕ) : (cuts σ (ind (A i)) n).card ≤ k := by
    cases i with
    | zero => exact cutT 1 n
    | succ i => exact cutT _ n
  apply hσ
  refine ⟨k, (fun i => {x | σ x ∈ A i}), monotone_nat_of_le_succ (fun i x hx => hstep i hx),
    Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨σ x, hcover _ (mem_range.mpr (Nat.lt_succ_self _))⟩),
    ?_⟩
  intro i
  have himg : Set.image (⇑σ) {x : ℕ | σ x ∈ A i} = {x : ℕ | x ∈ A i} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy, fun hx => ⟨σ.symm x, by simpa, by simp⟩⟩
  rw [himg]
  exact ⟨intervals_of_cut σ true (A i) k (hcut i), intervals_of_cut σ false (A i) k (hcut i)⟩

/-- Every nonempty finite subset of the complement has an edge to the rest of the complement. -/
def Good (σ : Equiv.Perm ℕ) (s : Finset ℕ) : Prop :=
  ∀ F : Finset ℕ, F.Nonempty → Disjoint F s →
    ∃ e, src σ e ∉ s ∧ dst σ e ∉ s ∧ ind F (src σ e) ≠ ind F (dst σ e)

theorem ind_ne {s : Finset ℕ} {u v : ℕ} : ind s u ≠ ind s v ↔ ¬ (u ∈ s ↔ v ∈ s) := by
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> simp [ind, hu, hv]

/-- Maximize the vertex set among finite enlargements that introduce no new cut edges. -/
theorem enlarge (σ : Equiv.Perm ℕ) (s : Finset ℕ) :
    ∃ t, s ⊆ t ∧ Good σ t ∧ ∀ n, cuts σ (ind t) n ⊆ cuts σ (ind s) n := by
  classical
  obtain ⟨R, hR⟩ := bounded s
  let C := (range R).powerset.filter (fun t =>
    s ⊆ t ∧ ∀ n, cuts σ (ind t) n ⊆ cuts σ (ind s) n)
  have hs : s ∈ C := by simp [C, hR]
  obtain ⟨t, ht, hmax⟩ := exists_max_image C Finset.card ⟨s, hs⟩
  have ht' := mem_filter.mp ht
  refine ⟨t, ht'.2.1, ?_, ht'.2.2⟩
  intro F hF hd
  by_contra! hbad
  have hinc (n : ℕ) : cuts σ (ind (t ∪ F)) n ⊆ cuts σ (ind t) n := by
    intro e he
    simp only [mem_cuts, ind_ne, mem_union] at he ⊢
    refine ⟨he.1, ?_⟩
    intro h
    by_cases hsrc : src σ e ∈ t
    · have hdst := h.mp hsrc
      exact he.2 (by simp [hsrc, hdst])
    · have hdst : dst σ e ∉ t := fun hm => hsrc (h.mpr hm)
      have hF : src σ e ∈ F ↔ dst σ e ∈ F := by
        by_contra hn
        exact (ind_ne.mpr hn) (hbad e hsrc hdst)
      exact he.2 (by simpa [hsrc,hdst] using hF)
  have hts (n : ℕ) : cuts σ (ind (t ∪ F)) n ⊆ cuts σ (ind s) n :=
    (hinc n).trans (ht'.2.2 n)
  have hbound : t ∪ F ⊆ range R := by
    by_contra! h
    obtain ⟨x,hx,hxR⟩ := Finset.not_subset.mp h
    let M := (t ∪ F).max' ⟨x,hx⟩
    have hMR : R ≤ M :=
      (Nat.le_of_not_lt (mt mem_range.mpr hxR)).trans (le_max' _ _ hx)
    have hm : M ∈ t ∪ F := max'_mem ..
    have hm' : M+1 ∉ t ∪ F := fun hm' => by
      have := le_max' (t ∪ F) _ hm'
      omega
    have hcut : (false,M) ∈ cuts σ (ind (t ∪ F)) (M+1) := by
      simp [ind, hm, hm']
    have hn0 : M ∉ s := fun ha => (not_lt_of_ge hMR) (mem_range.mp (hR ha))
    have hn1 : M+1 ∉ s := fun ha => (not_lt_of_ge (by omega : R ≤ M+1)) (mem_range.mp (hR ha))
    simpa [ind, hn0, hn1] using hts _ hcut
  have hmem : t ∪ F ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr hbound, ht'.2.1.trans subset_union_left, hts⟩
  have hup := hmax (t ∪ F) hmem
  have hcard := card_union_of_disjoint hd.symm
  have hpos : 0 < F.card := card_pos.mpr hF
  omega

theorem eventually_constant (σ : Equiv.Perm ℕ) (χ : ℕ → Bool) (k : ℕ)
    (hk : ∀ n, (cuts σ χ n).card ≤ k) :
    ∃ N, ∀ i ≥ N, χ i = χ N := by
  classical
  let P (c : ℕ) := ∃ n, (cuts σ χ n).card = c
  obtain ⟨N, hN⟩ : P (Nat.findGreatest P k) := Nat.findGreatest_spec (hk 0) ⟨0,rfl⟩
  have hbound (n : ℕ) : (cuts σ χ n).card ≤ (cuts σ χ N).card := by
    rw [hN]
    exact Nat.le_findGreatest (hk n) ⟨n,rfl⟩
  have hstep (i : ℕ) (hi : N ≤ i) : χ (i+1) = χ i := by
    by_contra heq
    have hsub := cuts_mono σ χ (show N ≤ i+1 by omega)
    have hall := eq_of_subset_of_card_le hsub (hbound (i+1))
    have hcut : (false,i) ∈ cuts σ χ (i+1) := by simpa [ne_comm] using heq
    rw [← hall] at hcut
    have := (mem_cuts.mp hcut).1
    omega
  refine ⟨N, ?_⟩
  intro i hi
  induction hi with
  | refl => rfl
  | @step i hi ih => exact (hstep i hi).trans ih

/-- A finite window detects large cuts of good sets between the two prescribed radii. -/
theorem finite_window (σ : Equiv.Perm ℕ) (r R k : ℕ)
    (hr : ∀ s : Finset ℕ, range r ⊆ s → ∃ n, k < (cuts σ (ind s) n).card) :
    ∃ m, ∀ s : Finset ℕ, Good σ s → range r ⊆ s → ¬ range R ⊆ s →
        k < (cuts σ (ind s) m).card := by
  classical
  by_contra! h
  choose T hgood hsmall hlarge hcut using h
  let : TopologicalSpace Bool := ⊥
  let : DiscreteTopology Bool := discreteTopology_bot Bool
  let : CompactSpace Bool := Finite.compactSpace
  obtain ⟨χ, ψ, hψ, hχ⟩ := CompactSpace.tendsto_subseq (fun i => ind (T i))
  have hev (x : ℕ) : ∀ᶠ i in atTop, ind (T (ψ i)) x = χ x := by
    have ht := tendsto_pi_nhds.mp hχ x
    exact ht.eventually ((isOpen_discrete {χ x}).mem_nhds (Set.mem_singleton _))
  have hprefix (x) (hx : x ∈ range r) : χ x = true := by
    obtain ⟨i,hi⟩ := (hev x).exists
    rw [← hi, ind_true]
    exact hsmall _ hx
  have hmissing : ∃ x ∈ range R, χ x = false := by
    obtain ⟨i,hi⟩ := ((eventually_all_finset (range R)).mpr (fun x _ => hev x)).exists
    obtain ⟨x,hx,hxt⟩ := Finset.not_subset.mp (hlarge (ψ i))
    exact ⟨x,hx,(hi x hx) ▸ ind_false.mpr hxt⟩
  have hlimited (n : ℕ) : (cuts σ χ n).card ≤ k := by
    have hevent : ∀ᶠ i in atTop, ∀ e ∈ win n,
        ind (T (ψ i)) (src σ e) = χ (src σ e) ∧ ind (T (ψ i)) (dst σ e) = χ (dst σ e) :=
      (eventually_all_finset (win n)).mpr (fun e _ => (hev _).and (hev _))
    obtain ⟨i,hi,hin⟩ := (hevent.and (eventually_ge_atTop n)).exists
    have heq : cuts σ χ n = cuts σ (ind (T (ψ i))) n := by
      ext e
      simp only [mem_cuts]
      by_cases he : e.2 < n
      · obtain ⟨hl,hr⟩ := hi e (mem_win.mpr he)
        rw [hl,hr]
      · simp [he]
    rw [heq]
    exact (card_le_card (cuts_mono σ _ (hin.trans (hψ.id_le i)))).trans (hcut (ψ i))
  obtain ⟨N, hN⟩ := eventually_constant σ χ k hlimited
  cases hval : χ N
  · let S := (range N).filter (fun x => χ x = true)
    have hS (x) : ind S x = χ x := by
      cases hx : χ x
      · simp [S, hx]
      · have hb : x < N := by
          by_contra! hn
          rw [hN x hn, hval] at hx
          contradiction
        exact ind_true.mpr (by simp [S, hb, hx])
    obtain ⟨n,hn⟩ := hr S (fun x hx => ind_true.mp ((hS x).trans (hprefix x hx)))
    rw [show ind S = χ from funext hS] at hn
    exact (not_lt_of_ge (hlimited n)) hn
  · let F := (range N).filter (fun x => χ x = false)
    have hF (x) : x ∈ F ↔ χ x = false := by
      simp only [F,mem_filter,mem_range]
      exact ⟨And.right, fun hx => ⟨by
        by_contra! hn
        rw [hN x hn, hval] at hx
        contradiction, hx⟩⟩
    obtain ⟨x,_,hx⟩ := hmissing
    obtain ⟨n,hn⟩ := incident_bound σ F
    have hE : ∀ᶠ i in atTop, ∀ e ∈ win n,
        ind (T (ψ i)) (src σ e) = χ (src σ e) ∧ ind (T (ψ i)) (dst σ e) = χ (dst σ e) :=
      (eventually_all_finset (win n)).mpr (fun e _ => (hev _).and (hev _))
    obtain ⟨i,hi,he⟩ := (((eventually_all_finset F).mpr (fun x _ => hev x)).and hE).exists
    have hdis : Disjoint F (T (ψ i)) := Finset.disjoint_left.mpr fun y hy =>
      ind_false.mp ((hi y hy).trans ((hF y).mp hy))
    obtain ⟨e,hs,hd,hc⟩ := hgood (ψ i) F ⟨x,(hF x).mpr hx⟩ hdis
    have hw : e ∈ win n := by
      apply hn
      by_contra! h
      exact hc ((ind_false.mpr h.1).trans (ind_false.mpr h.2).symm)
    obtain ⟨he1,he2⟩ := he e hw
    have hs' := (hF _).mpr (he1.symm.trans (ind_false.mpr hs))
    have hd' := (hF _).mpr (he2.symm.trans (ind_false.mpr hd))
    exact hc ((ind_true.mpr hs').trans (ind_true.mpr hd').symm)

theorem capacities (σ : Equiv.Perm ℕ) (hσ : ¬ OMA.S_mo_452771.IntervalCondition σ) :
    ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ s : Finset ℕ, 0 ∈ s → ∃ n, (1 : ℝ) ≤ ∑ e ∈ cuts σ (ind s) n, c e.2 := by
  classical
  choose q hq using large_cuts σ hσ
  let r : ℕ → ℕ := Nat.rec 1 (fun k R => max (R+1) (q (k+1)))
  have hrge (k : ℕ) : k+1 ≤ r k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (Nat.succ_le_succ ih).trans (le_max_left ..)
  have hr (k) (s : Finset ℕ) (hs : range (r k) ⊆ s) :
      ∃ n, k < (cuts σ (ind s) n).card := by
    cases k with
    | succ k =>
      apply hq
      exact (range_subset_range.mpr (le_max_right ..)).trans hs
    | zero =>
      have hne : s.Nonempty := ⟨0,hs (by change 0 ∈ range 1; decide)⟩
      let j := s.max' hne
      have hj : j ∈ s := max'_mem ..
      have hj' : j+1 ∉ s := fun h => by have := le_max' s _ h; omega
      exact ⟨j+1, card_pos.mpr ⟨(false,j), by simp [ind,hj,hj']⟩⟩
  choose M hM using fun k => finite_window σ (r k) (r (k+1)) k (hr k)
  let m k := max (M k) (k+1)
  have hex (j : ℕ) : ∃ k, j < m k := ⟨j, (Nat.lt_succ_self j).trans_le (le_max_right ..)⟩
  let idx j := Nat.find (hex j)
  let c (j : ℕ) : ℝ := 1 / ((idx j : ℝ) + 1)
  have hc (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  refine ⟨c, hc, ?_, ?_⟩
  · have hi : Tendsto idx atTop atTop := by
      apply tendsto_atTop.mpr
      intro K
      filter_upwards [eventually_ge_atTop ((range K).sup m)] with j hj
      by_contra! h
      exact (not_lt_of_ge ((Finset.le_sup (mem_range.mpr h)).trans hj)) (Nat.find_spec (hex j))
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
  intro s hs
  obtain ⟨t,hst,hgood,hsubset⟩ := enlarge σ s
  obtain ⟨N,hN⟩ := bounded t
  let P (k : ℕ) := range (r k) ⊆ t
  have hP0 : P 0 := by
    intro x hx
    have hx0 : x = 0 := by have : x < 1 := mem_range.mp hx; omega
    exact hx0 ▸ hst hs
  let k := Nat.findGreatest P N
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hPnext : ¬ P (k+1) := by
    intro h
    have hrN : r (k+1) ≤ N := range_subset_range.mp (h.trans hN)
    have := hrge (k+1)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega) h
  have hcard : k < (cuts σ (ind t) (m k)).card :=
    (hM k t hgood hPk hPnext).trans_le (card_le_card (cuts_mono σ _ (le_max_left ..)))
  refine ⟨m k, ?_⟩
  calc
    1 = ((k : ℝ)+1) * (1 / ((k : ℝ)+1)) := by field_simp
    _ ≤ ((cuts σ (ind t) (m k)).card : ℝ) * (1 / ((k : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ∑ _e ∈ cuts σ (ind t) (m k), (1 / ((k : ℝ)+1)) := by simp
    _ ≤ ∑ e ∈ cuts σ (ind t) (m k), c e.2 := by
      apply sum_le_sum
      intro e he
      have hidx : idx e.2 ≤ k := Nat.find_min' (hex _) (mem_cuts.mp he).1
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add (by exact_mod_cast hidx) le_rfl
    _ ≤ ∑ e ∈ cuts σ (ind s) (m k), c e.2 :=
      sum_le_sum_of_subset_of_nonneg (hsubset _) (fun e _ _ => hc e.2)

def energy (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (W : Finset Edge) (u : ℕ → ℝ) : ℝ :=
  ∑ e ∈ W, c e.2 * |u (src σ e) - u (dst σ e)|

/-- Subtracting the minimum on the support extracts a cut contribution from the energy. -/
theorem energy_bound_nonneg (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcut : ∀ s : Finset ℕ, 0 ∈ s → ∃ n, (1 : ℝ) ≤ ∑ e ∈ cuts σ (ind s) n, c e.2)
    (W : Finset Edge) (S : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ i ∉ S, u i = 0)
    (hW : ∀ e, src σ e ∈ S ∨ dst σ e ∈ S → e ∈ W) :
    u 0 ≤ energy σ c W u := by
  classical
  revert u
  induction S using Finset.strongInductionOn
  next S ih =>
    intro u hu hz
    by_cases h0 : 0 ∈ S
    swap
    · rw [hz 0 h0]
      exact sum_nonneg (fun e _ => mul_nonneg (hc e.2) (abs_nonneg _))
    obtain ⟨i,hi,hmin⟩ := exists_min_image S u ⟨0,h0⟩
    let m := u i
    let v j := if j ∈ S then u j - m else 0
    have hm : 0 ≤ m := hu i
    have hv (j) : 0 ≤ v j := by
      by_cases hj : j ∈ S
      · simpa [v,hj,m] using sub_nonneg.mpr (hmin j hj)
      · simp [v,hj]
    have hzero (j) (hj : j ∉ S.erase i) : v j = 0 := by
      by_cases hji : j = i
      · subst j
        simp [v,hi,m]
      · have : j ∉ S := fun hs => hj (mem_erase.mpr ⟨hji,hs⟩)
        simp [v,this]
    have herase := erase_subset i S
    have hrec : v 0 ≤ energy σ c W v := ih (S.erase i) (erase_ssubset hi)
      (fun e he => hW e (he.imp (fun ha => herase ha) (fun ha => herase ha))) v hv hzero
    let C := W.filter (fun e => ind S (src σ e) ≠ ind S (dst σ e))
    obtain ⟨n,hn⟩ := hcut S h0
    have hsub : cuts σ (ind S) n ⊆ C := by
      intro e he
      have hne := (mem_cuts.mp he).2
      apply mem_filter.mpr
      refine ⟨hW e ?_, hne⟩
      by_contra! h
      exact hne ((ind_false.mpr h.1).trans (ind_false.mpr h.2).symm)
    have hC : 1 ≤ ∑ e ∈ C, c e.2 := hn.trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hc e.2))
    have hsplit : energy σ c W u = energy σ c W v + (∑ e ∈ C, c e.2) * m := by
      simp only [energy,C,sum_mul,sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      let a := src σ e
      let b := dst σ e
      change c e.2 * |u a - u b| =
        c e.2 * |v a - v b| + (if ind S a ≠ ind S b then c e.2 else 0) * m
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp [v,ind,ha,hb,sub_sub_sub_cancel_right]
      · have hma : 0 ≤ u a - m := sub_nonneg.mpr (hmin a ha)
        simp [v,ind,ha,hb,hz b hb,abs_of_nonneg (hu a),abs_of_nonneg hma]
        ring
      · have hmb : m - u b ≤ 0 := sub_nonpos.mpr (hmin b hb)
        simp [v,ind,ha,hb,hz a ha,abs_of_nonneg (hu b)]
        rw [abs_of_nonpos hmb]
        ring
      · simp [v,ind,ha,hb,hz a ha,hz b hb]
    calc
      u 0 = v 0 + m := by simp [v,h0]
      _ ≤ energy σ c W v + (∑ e ∈ C, c e.2) * m := by
        apply add_le_add hrec
        simpa using mul_le_mul_of_nonneg_right hC hm
      _ = energy σ c W u := hsplit.symm

abbrev Pot := ℕ →₀ ℝ
abbrev FluxSpace := lp (fun _ : Edge => ℝ) 1

theorem grad_mem (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (v : Pot) :
    Memℓp (fun e : Edge => c e.2 * (v (src σ e) - v (dst σ e))) 1 := by
  obtain ⟨n,hn⟩ := incident_bound σ v.support
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := win n)
  intro e he
  have hs : src σ e ∉ v.support := fun hf => he (hn e (Or.inl hf))
  have hd : dst σ e ∉ v.support := fun hf => he (hn e (Or.inr hf))
  simp [Finsupp.notMem_support_iff.mp hs, Finsupp.notMem_support_iff.mp hd]

def grad (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) : Pot →ₗ[ℝ] FluxSpace where
  toFun v := ⟨fun e => c e.2 * (v (src σ e) - v (dst σ e)), grad_mem σ c v⟩
  map_add' u v := by
    apply lp.ext
    funext e
    change c e.2 * ((u+v) (src σ e) - (u+v) (dst σ e)) =
      c e.2 * (u (src σ e) - u (dst σ e)) + c e.2 * (v (src σ e) - v (dst σ e))
    simp only [Finsupp.add_apply]
    ring
  map_smul' k v := by
    apply lp.ext
    funext e
    change c e.2 * ((k • v) (src σ e) - (k • v) (dst σ e)) =
      k * (c e.2 * (v (src σ e) - v (dst σ e)))
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

@[simp] theorem grad_apply (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (v : Pot) (e : Edge) :
    grad σ c v e = c e.2 * (v (src σ e) - v (dst σ e)) := rfl

theorem grad_bound (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcut : ∀ s : Finset ℕ, 0 ∈ s → ∃ n, (1 : ℝ) ≤ ∑ e ∈ cuts σ (ind s) n, c e.2)
    (v : Pot) : |v 0| ≤ ‖grad σ c v‖ := by
  obtain ⟨n,hn⟩ := incident_bound σ v.support
  have hz (x : ℕ) (hx : x ∉ v.support) : v x = 0 := Finsupp.notMem_support_iff.mp hx
  have henergy : ‖grad σ c v‖ = energy σ c (win n) v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    rw [tsum_eq_sum (s := win n)]
    · apply sum_congr rfl
      intro e _
      simp [abs_of_nonneg (hc e.2), Real.norm_eq_abs]
    · intro e he
      simp [hz _ (fun hf => he (hn e (Or.inl hf))), hz _ (fun hf => he (hn e (Or.inr hf)))]
  rw [henergy]
  refine (energy_bound_nonneg σ c hc hcut (win n) v.support (fun j => |v j|)
    (fun _ => abs_nonneg _) (fun j hj => by simp [hz j hj]) hn).trans ?_
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (hc e.2))

/-- Factor evaluation at zero through the range of the gradient and extend it to all edges. -/
theorem functional (σ : Equiv.Perm ℕ) (c : ℕ → ℝ)
    (hbound : ∀ v : Pot, |v 0| ≤ ‖grad σ c v‖) :
    ∃ L : StrongDual ℝ FluxSpace, ‖L‖ ≤ 1 ∧ ∀ v : Pot, L (grad σ c v) = v 0 := by
  let G := grad σ c
  let E : Pot →ₗ[ℝ] ℝ := Finsupp.lapply 0
  have hk : LinearMap.ker G ≤ LinearMap.ker E := by
    intro v hv
    have hzero := LinearMap.mem_ker.mp hv
    have habs := hbound v
    change G v = 0 at hzero
    change |v 0| ≤ ‖G v‖ at habs
    rw [hzero, norm_zero, abs_nonpos_iff] at habs
    exact LinearMap.mem_ker.mpr habs
  let L₀ := ((LinearMap.ker G).liftQ E hk).comp G.quotKerEquivRange.symm.toLinearMap
  have hval (v : Pot) (h : G v ∈ LinearMap.range G) : L₀ ⟨G v,h⟩ = v 0 := by
    change (LinearMap.ker G).liftQ E hk (G.quotKerEquivRange.symm ⟨G v,h⟩) = _
    rw [G.quotKerEquivRange_symm_apply_image]
    rfl
  have hnorm (x : LinearMap.range G) : ‖L₀ x‖ ≤ (1 : ℝ) * ‖x‖ := by
    rcases x with ⟨x, ⟨v,rfl⟩⟩
    change ‖L₀ ⟨G v, LinearMap.mem_range_self G v⟩‖ ≤ 1 * ‖G v‖
    rw [hval v, Real.norm_eq_abs, one_mul]
    exact hbound v
  let L₁ := L₀.mkContinuous 1 hnorm
  obtain ⟨L,hL,hLnorm⟩ := exists_extension_norm_eq (LinearMap.range G) L₁
  refine ⟨L, hLnorm.le.trans (L₀.mkContinuous_norm_le zero_le_one hnorm), ?_⟩
  intro v
  have hr : G v ∈ LinearMap.range G := ⟨v,rfl⟩
  calc
    L (grad σ c v) = L₁ ⟨G v,hr⟩ := hL ⟨G v,hr⟩
    _ = v 0 := hval v hr

def prev {α : Type*} [Zero α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | j+1 => f j

def step (c : ℕ → ℝ) (b : Bool) (j : ℕ) : FluxSpace :=
  lp.single 1 (b,j) (c j)

theorem step_apply (c : ℕ → ℝ) (b b' : Bool) (k j : ℕ) :
    step c b k (b',j) = if b' = b ∧ j = k then c k else 0 := by
  simp [step, Pi.single_apply, Prod.mk.injEq, eq_comm]

theorem step_diff (c : ℕ → ℝ) (b b' : Bool) (k j : ℕ) :
    (step c b k - prev (step c b) k : FluxSpace) (b',j) =
      if b' = b then c j * ((if j = k then 1 else 0) - (if j+1 = k then 1 else 0)) else 0 := by
  simp only [lp.coeFn_sub, Pi.sub_apply]
  by_cases hb : b' = b
  · subst b'
    cases k with
    | zero =>
      simp only [step_apply, prev, lp.coeFn_zero, Pi.zero_apply, true_and, if_true,
        sub_zero, Nat.succ_ne_zero, if_false]
      split <;> simp_all
    | succ k =>
      simp only [step_apply, prev, true_and, if_true, Nat.add_one, Nat.succ.injEq]
      split_ifs with h₁ h₂ <;> simp_all
  · cases k <;> simp [step_apply, prev, hb]

theorem grad_single (σ : Equiv.Perm ℕ) (c : ℕ → ℝ) (i : ℕ) :
    grad σ c (Finsupp.single i 1) =
      (step c false i - prev (step c false) i) +
      (step c true (σ.symm i) - prev (step c true) (σ.symm i)) := by
  apply lp.ext
  funext e
  obtain ⟨b,j⟩ := e
  have he (x : ℕ) : i = σ x ↔ x = σ.symm i :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  cases b <;>
    simp only [grad_apply, lp.coeFn_add, Pi.add_apply, step_diff, src_false, dst_false, src_true,
      dst_true, Finsupp.single_apply] <;> simp [he, eq_comm]

theorem flow (σ : Equiv.Perm ℕ) (hσ : ¬ OMA.S_mo_452771.IntervalCondition σ) :
    ∃ F : Bool → ℕ → ℝ, (∀ b, Tendsto (F b) atTop (𝓝 0)) ∧ ∀ i,
      (F false i - prev (F false) i) + (F true (σ.symm i) - prev (F true) (σ.symm i)) =
        if i = 0 then 1 else 0 := by
  obtain ⟨c,hc,hcz,hcut⟩ := capacities σ hσ
  obtain ⟨L,hL,hval⟩ := functional σ c (grad_bound σ c hc hcut)
  let F b j := L (step c b j)
  refine ⟨F, ?_, ?_⟩
  · intro b
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcz
    · intro j
      exact norm_nonneg _
    · intro j
      calc
        ‖F b j‖ ≤ ‖L‖ * ‖step c b j‖ := L.le_opNorm _
        _ ≤ 1 * c j := by
          rw [step, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs, abs_of_nonneg (hc j)]
          exact mul_le_mul_of_nonneg_right hL (hc j)
        _ = c j := one_mul _
  · intro i
    have hprev (b : Bool) (j : ℕ) : L (prev (step c b) j) = prev (F b) j := by
      cases j <;> simp [prev,F]
    have hv := hval (Finsupp.single i 1)
    rw [grad_single, map_add, map_sub, map_sub, hprev, hprev] at hv
    simpa [F, Finsupp.single_apply, eq_comm] using hv

theorem telescope (A : ℕ → ℝ) (hA : A 0 = 0) (n : ℕ) :
    (∑ i ∈ range n, (A (i+1) - A i)) = A n := by
  induction n with
  | zero => simp [hA]
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem different_sums (σ : Equiv.Perm ℕ) (hσ : ¬ OMA.S_mo_452771.IntervalCondition σ) :
    ∃ a : ℕ → ℝ, OMA.S_mo_452771.SeriesTendsTo a 1 ∧
      OMA.S_mo_452771.SeriesTendsTo (fun n => a (σ n)) 0 := by
  obtain ⟨F,hF,hdiv⟩ := flow σ hσ
  let X : ℕ → ℝ := fun
    | 0 => 0
    | j+1 => 1 - F false j
  let Y := prev (F true)
  let a i := X (i+1) - X i
  have hx (i : ℕ) : a i = (if i = 0 then 1 else 0) - (F false i - prev (F false) i) := by
    cases i <;> simp [a,X,prev]
  have hy (j : ℕ) : a (σ j) = Y (j+1) - Y j := by
    have hd := hdiv (σ j)
    rw [Equiv.symm_apply_apply] at hd
    rw [hx]
    change (if σ j = 0 then 1 else 0) - (F false (σ j) - prev (F false) (σ j)) =
      F true j - prev (F true) j
    linarith only [hd]
  have hX : Tendsto X atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [X] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hF false)
  have hY : Tendsto Y atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp (hF true)
  refine ⟨a, ?_, ?_⟩
  · simpa only [OMA.S_mo_452771.SeriesTendsTo, a, telescope X rfl] using hX
  · simpa only [OMA.S_mo_452771.SeriesTendsTo, hy, telescope Y rfl] using hY

end
end Rearrangement452771

theorem OMA.solution : type_of% @OMA.S_mo_452771.main := by
  intro σ hσ
  obtain ⟨a,h₁,h₀⟩ := Rearrangement452771.different_sums σ hσ
  exact ⟨a,1,0,h₁,h₀,one_ne_zero⟩

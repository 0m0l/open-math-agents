import OMAStatements.S_mo_279651

open OMA.S_mo_279651
open Set Filter Topology

namespace OMA.P_mo_279651

variable {ι : Type*}

lemma fd_refl (a : ι → ℝ) : FiniteDifference a a := by
  simp [FiniteDifference]

lemma fd_symm {a b : ι → ℝ} (h : FiniteDifference a b) : FiniteDifference b a := by
  simpa [FiniteDifference, ne_comm] using h

lemma fd_trans {a b c : ι → ℝ} (h : FiniteDifference a b)
    (k : FiniteDifference b c) : FiniteDifference a c := by
  exact (h.union k).subset (by intro i hi; simp only [mem_union, mem_setOf_eq] at *; by_contra! hn; exact hi (hn.1.trans hn.2))

def coset (a : ι → ℝ) : Set (ι → ℝ) := {b | FiniteDifference b a}

lemma coset_eq {a b : ι → ℝ} : coset a = coset b ↔ FiniteDifference a b := by
  constructor
  · intro h
    have ha : a ∈ coset a := fd_refl a
    rwa [h] at ha
  · intro h
    ext c
    exact ⟨fun k => fd_trans k h, fun k => fd_trans k (fd_symm h)⟩

def box (a r : ι → ℝ) : Set (ι → ℝ) := {b | ∀ i, |b i - a i| < r i}

lemma box_open (a r : ι → ℝ) : @IsOpen _ (boxTopology ι) (box a r) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨fun i => {z | |z - a i| < r i}, fun i => ?_, rfl⟩
  exact isOpen_lt (continuous_id.sub continuous_const).abs continuous_const

lemma box_mem (a r : ι → ℝ) (hr : ∀ i, 0 < r i) : a ∈ box a r := by
  intro i
  simpa using hr i

lemma coset_closed (a : ι → ℝ) : @IsClosed _ (boxTopology ι) (coset a) := by
  classical
  letI := boxTopology ι
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro b hb
  let r (i : ι) := if b i = a i then 1 else |b i - a i|
  refine ⟨box b r, ?_, box_open b r, box_mem b r ?_⟩
  · intro c hc hca
    apply hb
    exact hca.subset (by
      intro i hi
      change b i ≠ a i at hi
      change c i ≠ a i
      intro he
      have h := hc i
      simp [r, hi, he, abs_sub_comm] at h)
  · intro i
    by_cases h : b i = a i
    · simp [r, h]
    · simp [r, h, abs_pos, sub_ne_zero]

lemma choose_coords (s : ℕ → Set ι) (hs : ∀ n, (s n).Infinite) :
    ∃ g : ℕ → ι, Function.Injective g ∧ ∀ n, g n ∈ s n := by
  classical
  have H (n : ℕ) (t : Finset ι) := (hs n).exists_notMem_finset t
  let pick (n : ℕ) (t : Finset ι) := Classical.choose (H n t)
  let T : ℕ → Finset ι := Nat.rec ∅ (fun n t => insert (pick n t) t)
  let g (n : ℕ) := pick n (T n)
  have hstep (n : ℕ) : T (n+1) = insert (g n) (T n) := rfl
  have hm : Monotone T := monotone_nat_of_le_succ (fun n => by rw [hstep]; exact Finset.subset_insert _ _)
  have hg (n : ℕ) := Classical.choose_spec (H n (T n))
  refine ⟨g, ?_, fun n => (hg n).1⟩
  have hlt (m n : ℕ) (hmn : m < n) : g m ≠ g n := by
    intro he
    apply (hg n).2
    change g n ∈ T n
    rw [← he]
    apply hm (Nat.succ_le_of_lt hmn)
    rw [hstep]
    exact Finset.mem_insert_self _ _
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exact (hlt m n h he).elim
  · exact h
  · exact (hlt n m h he.symm).elim

lemma extend_pos (g : ℕ → ι) (hg : Function.Injective g) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) : ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∀ n, r (g n) = t n := by
  classical
  let r (i : ι) := if h : i ∈ range g then t (Classical.choose h) else 1
  refine ⟨r, fun i => ?_, fun n => ?_⟩
  · unfold r
    split
    · apply ht
    · norm_num
  · unfold r
    have h : g n ∈ range g := mem_range_self n
    rw [dif_pos h, hg (Classical.choose_spec h)]

def boundedClass (a r : ι → ℝ) : Set (ι → ℝ) :=
  {b | ∃ C : ℝ, ∀ i, |b i - a i| ≤ C * r i}

lemma bounded_move {a b c r : ι → ℝ} (hb : b ∈ boundedClass a r)
    (hc : c ∈ box b r) : c ∈ boundedClass a r := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C+1, fun i => ?_⟩
  have h := abs_add_le (c i - b i) (b i - a i)
  rw [show c i - b i + (b i - a i) = c i - a i by ring] at h
  have h' := hc i
  linarith [hC i]

lemma bounded_clopen (a r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    @IsClopen _ (boxTopology ι) (boundedClass a r) := by
  letI := boxTopology ι
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro b hb
    refine ⟨box b r, ?_, box_open b r, box_mem b r hr⟩
    intro c hc hc'
    apply hb
    exact bounded_move hc' (fun i => by simpa [abs_sub_comm] using hc i)
  · exact isOpen_iff_forall_mem_open.mpr (fun b hb => ⟨box b r, fun _ hc => bounded_move hb hc, box_open b r, box_mem b r hr⟩)

lemma connected_fd {K : Set (ι → ℝ)} (hK : @IsPreconnected _ (boxTopology ι) K)
    {a b : ι → ℝ} (ha : a ∈ K) (hb : b ∈ K) : FiniteDifference b a := by
  letI := boxTopology ι
  by_contra h
  obtain ⟨g, hg, hd⟩ := choose_coords (fun _ => {i | b i ≠ a i}) (fun _ => h)
  let t (n : ℕ) := |b (g n) - a (g n)| / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := div_pos (abs_pos.mpr (sub_ne_zero.mpr (hd n))) (by positivity)
  obtain ⟨r, hr, he⟩ := extend_pos g hg t ht
  have ha' : a ∈ boundedClass a r := ⟨0, by simp⟩
  obtain ⟨C, hC⟩ := hK.subset_isClopen (bounded_clopen a r hr) ⟨a, ha, ha'⟩ hb
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hh := hC (g n)
  rw [he] at hh
  change |b (g n) - a (g n)| ≤ C * (|b (g n) - a (g n)| / ((n:ℝ)+1)) at hh
  have hp : 0 < |b (g n) - a (g n)| := abs_pos.mpr (sub_ne_zero.mpr (hd n))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)] at hh
  nlinarith [mul_pos hp (show 0 < (n:ℝ)+1-C by linarith)]

lemma compact_finite_cosets {K : Set (ι → ℝ)} (hK : @IsCountablyCompact _ (boxTopology ι) K) :
    (coset '' K).Finite := by
  classical
  letI := boxTopology ι
  by_contra h
  have hinf : (coset '' K).Infinite := h
  let e := hinf.natEmbedding _
  have he (n : ℕ) : (e n : Set (ι → ℝ)) ∈ coset '' K := (e n).2
  choose u hu hcu using he
  obtain ⟨a, ha, hac⟩ := hK.seq_clusterPt u (Eventually.of_forall hu)
  have hdistinct {m n : ℕ} (hm : FiniteDifference (u m) a) (hn : FiniteDifference (u n) a) : m = n := by
    apply e.injective
    apply Subtype.ext
    rw [← hcu m, ← hcu n]
    exact coset_eq.mpr (fd_trans hm (fd_symm hn))
  have htail : ∃ N : ℕ, ∀ n, ¬ FiniteDifference (u (n+N)) a := by
    by_cases hx : ∃ m, FiniteDifference (u m) a
    · obtain ⟨m, hm⟩ := hx
      exact ⟨m+1, fun n hn => by have := hdistinct hm hn; omega⟩
    · exact ⟨0, fun n hn => hx ⟨n+0, hn⟩⟩
  obtain ⟨N, hN⟩ := htail
  obtain ⟨g, hg, hd⟩ := choose_coords (fun n => {i | u (n+N) i ≠ a i}) hN
  obtain ⟨r, hr, heq⟩ := extend_pos g hg (fun n => |u (n+N) (g n) - a (g n)|)
    (fun n => abs_pos.mpr (sub_ne_zero.mpr (hd n)))
  have hf := hac.frequently ((box_open a r).mem_nhds (box_mem a r hr))
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp hf N
  have hh := hn' (g (n-N))
  rw [heq, Nat.sub_add_cancel hn] at hh
  exact (lt_irrefl _ hh)

lemma relative_coset {K : Set (ι → ℝ)} (hK : @IsCountablyCompact _ (boxTopology ι) K)
    (a : ι → ℝ) : ∃ V : Set (ι → ℝ), @IsOpen _ (boxTopology ι) V ∧ ∀ b ∈ K, (b ∈ V ↔ b ∈ coset a) := by
  letI := boxTopology ι
  let S := (coset '' K) \ {coset a}
  have hS : S.Finite := (compact_finite_cosets hK).subset sdiff_subset
  have hclosed : IsClosed (⋃ C ∈ S, C) := hS.isClosed_biUnion (fun C hC => by
    obtain ⟨b, hb, rfl⟩ := hC.1
    exact coset_closed b)
  refine ⟨(⋃ C ∈ S, C)ᶜ, hclosed.isOpen_compl, fun b hb => ?_⟩
  constructor
  · intro h
    by_contra hba
    apply h
    exact mem_iUnion₂.mpr ⟨coset b, ⟨⟨b, hb, rfl⟩, fun he => hba (coset_eq.mp he)⟩, fd_refl b⟩
  · intro hba h
    obtain ⟨C, hC, hbC⟩ := mem_iUnion₂.mp h
    obtain ⟨c, hc, rfl⟩ := hC.1
    apply hC.2
    exact coset_eq.mpr (fd_trans (fd_symm hbC) hba)

end OMA.P_mo_279651

open OMA.P_mo_279651

theorem OMA.solution : type_of% @OMA.S_mo_279651.main := by
  intro X inst
  constructor
  · intro h U hU
    rcases h with h | h
    · letI := h
      apply isClosed_compl_iff.mp
      apply IsSeqClosed.isClosed
      intro u x hu hx
      let K := insert x (range u)
      have hK : IsCountablyCompact K := hx.isCompact_insert_range.isCountablyCompact
      have ho := hU K (Or.inl hK)
      let xK : K := ⟨x, mem_insert _ _⟩
      let uK (n : ℕ) : K := ⟨u n, mem_insert_of_mem _ (mem_range_self n)⟩
      have ht : Tendsto uK atTop (𝓝 xK) := tendsto_subtype_rng.mpr hx
      intro hxu
      have he := ht.eventually (ho.mem_nhds (show xK ∈ Subtype.val ⁻¹' U from hxu))
      obtain ⟨n, hn⟩ := he.exists
      exact hu n hn
    · apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨K, hK, hc⟩ := h x
      obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp (hU K hc)
      have hxK := mem_of_mem_nhds hK
      have hxV : x ∈ V := by
        have hh : (⟨x, hxK⟩ : K) ∈ Subtype.val ⁻¹' U := hx
        rwa [← heq] at hh
      refine mem_of_superset (inter_mem hK (hV.mem_nhds hxV)) ?_
      intro y hy
      have hh : (⟨y, hy.1⟩ : K) ∈ Subtype.val ⁻¹' V := hy.2
      rwa [heq] at hh
  · intro h ι f hf x
    letI := boxTopology ι
    let U := f ⁻¹' coset (f x)
    have ho : IsOpen U := h U (fun K hK => by
      rcases hK with hc | hc
      · obtain ⟨V, hV, he⟩ := relative_coset (hc.image hf) (f x)
        apply isOpen_induced_iff.mpr
        refine ⟨f ⁻¹' V, hV.preimage hf, ?_⟩
        ext y
        exact he (f y) ⟨y, y.2, rfl⟩
      · by_cases hn : ∃ y : K, f y ∈ coset (f x)
        · obtain ⟨y, hy⟩ := hn
          have he : Subtype.val ⁻¹' U = (univ : Set K) := by
            apply eq_univ_of_forall
            intro z
            exact fd_trans (connected_fd (hc.image f hf.continuousOn) ⟨y, y.2, rfl⟩ ⟨z, z.2, rfl⟩) hy
          rw [he]
          exact isOpen_univ
        · have he : Subtype.val ⁻¹' U = (∅ : Set K) := by
            apply eq_empty_iff_forall_notMem.mpr
            exact fun y hy => hn ⟨y, hy⟩
          rw [he]
          exact isOpen_empty)
    exact ho.mem_nhds (fd_refl (f x))

import OMAStatements.S_mo_271098

open OMA.S_mo_271098
open Set Filter Topology
open scoped Pointwise

namespace OMA.P_mo_271098

abbrev J := Option ℝ × ℕ
abbrev A := J → ZMod 2

def emb : ((ℝ →₀ ZMod 2) × (J →₀ ZMod 2)) →+ A where
  toFun x p := p.1.elim (x.1.sum fun _ v => v) x.1 + x.2 p
  map_zero' := by funext p; cases p.1 <;> simp
  map_add' x y := by
    funext p
    cases h : p.1 with
    | none =>
      simp only [h, Option.elim_none, Prod.fst_add, Prod.snd_add, Finsupp.coe_add,
        Pi.add_apply]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      abel
    | some i => simp [h]; abel

noncomputable abbrev G := emb.range

noncomputable def corr (b : J →₀ ZMod 2) : G :=
  ⟨emb (0,b), ⟨(0,b), rfl⟩⟩

noncomputable def d (i : ℝ) : G :=
  ⟨emb (Finsupp.single i 1,0), ⟨_, rfl⟩⟩

def lim : A := fun p => p.1.elim 1 fun _ => 0

lemma corr_apply (b : J →₀ ZMod 2) (p : J) : (corr b : A) p = b p := by
  cases h : p.1 <;> simp [corr, emb, h]

lemma d_apply (i : ℝ) (p : J) : (d i : A) p = p.1.elim 1 (Finsupp.single i 1) := by
  simp [d, emb]

lemma lim_not_mem : lim ∉ G := by
  classical
  rintro ⟨⟨a,b⟩, h⟩
  have ha : a = 0 := by
    ext i
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (b.support.image Prod.snd)
    have hb : b (some i,n) = 0 := Finsupp.notMem_support_iff.mp
      (fun hb => hn (Finset.mem_image.mpr ⟨_, hb, rfl⟩))
    have hh := congrFun h (some i,n)
    simpa [emb, lim, hb] using hh
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (b.support.image Prod.snd)
  have hb : b (none,n) = 0 := Finsupp.notMem_support_iff.mp
    (fun hb => hn (Finset.mem_image.mpr ⟨_, hb, rfl⟩))
  have hh := congrFun h (none,n)
  simpa [emb, lim, ha, hb] using hh

lemma closed_d : IsClosed (range d) := by
  classical
  have ht : Tendsto (fun i => (d i : A)) cofinite (𝓝 lim) := by
    apply tendsto_pi_nhds.mpr
    intro p
    rw [nhds_discrete]
    apply tendsto_pure.mpr
    cases h : p.1 with
    | none => exact Eventually.of_forall fun i => by simp [d_apply, lim, h]
    | some j =>
      filter_upwards [eventually_cofinite_ne j] with i hi
      simp [d_apply, lim, h, Finsupp.single_apply, Ne.symm hi]
  have hc := ht.isCompact_insert_range_of_cofinite
  have he : range d = (fun x : G => (x : A)) ⁻¹' (insert lim (range fun i => (d i : A))) := by
    ext x
    simp only [mem_range, mem_preimage, mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact Or.inr ⟨i,rfl⟩
    · rintro (h | ⟨i,h⟩)
      · exact (lim_not_mem (h ▸ x.property)).elim
      · exact ⟨i, Subtype.ext h⟩
  rw [he]
  exact hc.isClosed.preimage continuous_subtype_val

def C : Set G := insert 0 (range fun p : J => corr (Finsupp.single p 1))

lemma compact_C : IsCompact C := by
  classical
  apply Tendsto.isCompact_insert_range_of_cofinite
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  rw [nhds_discrete]
  apply tendsto_pure.mpr
  filter_upwards [eventually_cofinite_ne p] with q hq
  simp [corr_apply, Finsupp.single_apply, hq, Ne.symm hq]

def stage : ℕ → Set G
  | 0 => {0}
  | n+1 => stage n + C

lemma compact_stage (n : ℕ) : IsCompact (stage n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact ih.add compact_C

def K : Set G := ⋃ n, stage n

lemma corr_mem (b : J →₀ ZMod 2) : corr b ∈ K := by
  classical
  induction b using Finsupp.induction with
  | zero =>
    refine mem_iUnion.mpr ⟨0, ?_⟩
    change corr 0 = 0
    apply Subtype.ext
    funext p
    rw [corr_apply]
    rfl
  | @single_add p v b hp hv ih =>
    obtain ⟨n, hn⟩ := mem_iUnion.mp ih
    apply mem_iUnion.mpr
    refine ⟨n+1, ?_⟩
    change corr (Finsupp.single p v + b) ∈ stage n + C
    have hv' : v = 1 := by fin_cases v <;> first | exact (hv rfl).elim | rfl
    subst v
    refine ⟨corr b, hn, corr (Finsupp.single p 1), Or.inr ⟨p,rfl⟩, ?_⟩
    apply Subtype.ext
    funext q
    simp [corr_apply, add_comm]

lemma dense_K : Dense K := by
  classical
  intro x
  apply closure_subtype.mpr
  apply mem_closure_iff.mpr
  intro U hU hx
  have hU' := hU.mem_nhds hx
  rw [nhds_pi] at hU'
  obtain ⟨s,t,ht,hs⟩ := Filter.mem_pi'.mp hU'
  let b := s.sum fun p => Finsupp.single p ((x : A) p)
  have hb : (corr b : A) ∈ U := by
    apply hs
    intro p hp
    have hp' : p ∈ s := hp
    simp only [corr_apply, b, Finsupp.finset_sum_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [Finsupp.single_apply, hq]) (by simp [hp'])]
    simpa using mem_of_mem_nhds (ht p)
  exact ⟨_, hb, ⟨corr b, corr_mem b, rfl⟩⟩

def V (i : ℝ) : Set G := {x | (x : A) (some i,0) = 1}

lemma finite_V (x : G) : {i | x ∈ V i}.Finite := by
  classical
  obtain ⟨⟨a,b⟩, h⟩ := x.property
  apply ((a.support.finite_toSet).union ((b.support.finite_toSet).preimage
    (f := fun i : ℝ => (some i,0)) (fun i _ j _ hij => Option.some.inj (congrArg Prod.fst hij)))).subset
  intro i hi
  by_contra hn
  have ha : a i = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Or.inl h))
  have hb : b (some i,0) = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Or.inr h))
  have hh := congrFun h (some i,0)
  have hv : (x : A) (some i,0) = 1 := hi
  simp [emb, ha, hb, hv] at hh

end OMA.P_mo_271098

open OMA.P_mo_271098

theorem OMA.solution : type_of% @OMA.S_mo_271098.main := by
  classical
  refine ⟨Multiplicative G, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro U hU
    refine ⟨K, isLindelof_iUnion fun n => (compact_stage n).isLindelof, ?_⟩
    intro x
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp (hU.2 ▸ mem_univ x)
    exact ⟨s, hs, hx, dense_K.inter_open_nonempty s (hU.1 s hs) ⟨x,hx⟩⟩
  · intro h
    let U : Set (Set G) := insert (range d)ᶜ (range V)
    have hU : openCover U := by
      constructor
      · rintro s (rfl | ⟨i,rfl⟩)
        · exact closed_d.isOpen_compl
        · exact (isOpen_discrete {1}).preimage ((continuous_apply _).comp continuous_subtype_val)
      · apply eq_univ_of_forall
        intro x
        by_cases hx : x ∈ range d
        · obtain ⟨i,rfl⟩ := hx
          exact mem_sUnion.mpr ⟨V i, Or.inr ⟨i,rfl⟩, by simp [V,d_apply]⟩
        · exact mem_sUnion.mpr ⟨_, Or.inl rfl, hx⟩
    obtain ⟨S,hS,hstar⟩ := h U hU
    have hc : (⋃ x : S, {i | x.val.toAdd ∈ V i}).Countable := by
      haveI := hS.to_subtype
      exact countable_iUnion fun x => (finite_V x.val.toAdd).countable
    apply not_countable_univ (α := ℝ)
    apply hc.mono
    intro i _
    obtain ⟨s,hs,hi,⟨x,hx,hxS⟩⟩ := hstar (d i)
    rcases hs with (rfl | ⟨j,rfl⟩)
    · exact (hi ⟨i,rfl⟩).elim
    · have hij : i = j := by
        change (d i : A) (some j,0) = 1 at hi
        simpa [d_apply, Finsupp.single_apply, eq_comm] using hi
      subst j
      exact mem_iUnion.mpr ⟨⟨x,hxS⟩,hx⟩

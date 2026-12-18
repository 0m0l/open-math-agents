import OMAStatements.S_mo_462388

-- Problem: mo-462388
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.aux462388 (p : ℕ) (hp : Nat.Prime p) [TopologicalSpace (ZMod p)]
    [DiscreteTopology (ZMod p)] :
    TopologicalSpace.MetrizableSpace (ℕ → ZMod p) ∧
    CompactSpace ((ℕ → Bool) → ZMod p) ∧
    TotallyDisconnectedSpace ((ℕ → Bool) → ZMod p) ∧
    TopologicalSpace.SeparableSpace ((ℕ → Bool) → ZMod p) ∧
    ¬ TopologicalSpace.MetrizableSpace ((ℕ → Bool) → ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · classical
    let Φ : (Σ k : ℕ, (Fin k → Bool) → ZMod p) → ((ℕ → Bool) → ZMod p) :=
      fun kg x => kg.2 (fun i => x i)
    refine ⟨⟨Set.range Φ, Set.countable_range Φ, ?_⟩⟩
    rw [dense_iff_inter_open]
    rintro U hU ⟨f, hf⟩
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU f hf
    have hk : ∃ k : ℕ, ∀ x ∈ I, ∀ y ∈ I, (∀ i : Fin k, x i = y i) → x = y := by
      let d : (ℕ → Bool) × (ℕ → Bool) → ℕ :=
        fun xy => if h : ∃ n, xy.1 n ≠ xy.2 n then Nat.find h else 0
      refine ⟨(I ×ˢ I).sup d + 1, fun x hx y hy hxy => ?_⟩
      by_contra hne
      have h : ∃ n, x n ≠ y n := Function.ne_iff.mp hne
      have hle : d (x, y) ≤ (I ×ˢ I).sup d :=
        Finset.le_sup (f := d) (Finset.mem_product.mpr ⟨hx, hy⟩)
      have hd : d (x, y) = Nat.find h := dif_pos h
      exact Nat.find_spec h (hxy ⟨Nat.find h, by omega⟩)
    obtain ⟨k, hk⟩ := hk
    let g : (Fin k → Bool) → ZMod p :=
      fun r => if h : ∃ x ∈ I, (fun i : Fin k => x i) = r then f h.choose else 0
    refine ⟨Φ ⟨k, g⟩, hsub ?_, ⟨⟨k, g⟩, rfl⟩⟩
    intro a ha
    have hex : ∃ x ∈ I, (fun i : Fin k => x i) = (fun i : Fin k => a i) := ⟨a, ha, rfl⟩
    have hval : Φ ⟨k, g⟩ a = f hex.choose := dif_pos hex
    have hch := hex.choose_spec
    have hca : hex.choose = a := hk _ hch.1 a ha (fun i => congrFun hch.2 i)
    rw [hval, hca]
    exact (hu a ha).2
  · intro hmet
    classical
    obtain ⟨V, hV⟩ := (nhds (0 : (ℕ → Bool) → ZMod p)).exists_antitone_basis
    have hpi : ∀ n, ∃ I : Set (ℕ → Bool), I.Finite ∧ ∃ t : (ℕ → Bool) → Set (ZMod p),
        (∀ i, t i ∈ nhds (0 : ZMod p)) ∧ I.pi t ⊆ V n := by
      intro n
      have hmem : V n ∈ nhds (0 : (ℕ → Bool) → ZMod p) := hV.toHasBasis.mem_of_mem trivial
      rw [nhds_pi, Filter.mem_pi] at hmem
      exact hmem
    choose I hIfin t ht hIsub using hpi
    have hcount : (⋃ n, I n).Countable := Set.countable_iUnion (fun n => (hIfin n).countable)
    obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp hcount
    have hc : ∀ n, (fun j => !(e j j)) ∉ I n := by
      intro n hcn
      obtain ⟨j, hj⟩ := he (Set.mem_iUnion.mpr ⟨n, hcn⟩)
      have hjj := congrFun hj j
      simp at hjj
    have hW : {f : (ℕ → Bool) → ZMod p | f (fun j => !(e j j)) = 0} ∈
        nhds (0 : (ℕ → Bool) → ZMod p) := by
      have hcont : Continuous (fun f : (ℕ → Bool) → ZMod p => f (fun j => !(e j j))) :=
        continuous_apply _
      exact (hcont.isOpen_preimage {0} (isOpen_discrete _)).mem_nhds rfl
    obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.mp hW
    have hg : (Pi.single (fun j => !(e j j)) 1 : (ℕ → Bool) → ZMod p) ∈ V n := by
      apply hIsub n
      intro i hi
      have hic : i ≠ (fun j => !(e j j)) := fun h => hc n (h ▸ hi)
      rw [Pi.single_eq_of_ne hic]
      exact mem_of_mem_nhds (ht n i)
    have h10 : (Pi.single (fun j => !(e j j)) 1 : (ℕ → Bool) → ZMod p)
        (fun j => !(e j j)) = 0 := hn hg
    rw [Pi.single_eq_same] at h10
    exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  exact @OMA.aux462388 p hp ⊥ ⟨rfl⟩

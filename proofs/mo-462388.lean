import OMAStatements.S_mo_462388
import Mathlib

namespace OMA.P_mo_462388

open TopologicalSpace Filter Topology

lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hs (fun n => !(s n n))
  have := congrFun hm m
  cases h : s m m <;> simp [h] at this

lemma prefix_inj (I : Finset (ℕ → Bool)) :
    ∃ n : ℕ, ∀ x ∈ I, ∀ y ∈ I, (∀ i < n, x i = y i) → x = y := by
  classical
  have hdiff : ∀ p ∈ I ×ˢ I, ∃ k : ℕ, p.1 ≠ p.2 → p.1 k ≠ p.2 k := by
    intro p _
    by_cases h : p.1 = p.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      exact ⟨k, fun _ => hk⟩
  choose! k hk using hdiff
  refine ⟨(I ×ˢ I).sup k + 1, fun x hx y hy hxy => ?_⟩
  by_contra hne
  have hmem : (x, y) ∈ I ×ˢ I := Finset.mem_product.2 ⟨hx, hy⟩
  have hle : k (x, y) ≤ (I ×ˢ I).sup k := Finset.le_sup hmem
  exact hk (x, y) hmem hne (hxy _ (by omega))

end OMA.P_mo_462388

open TopologicalSpace Filter Topology OMA.P_mo_462388 in
theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  letI : TopologicalSpace (ZMod p) := ⊥
  haveI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · -- separability
    classical
    let D : Set ((ℕ → Bool) → ZMod p) :=
      Set.range fun q : Σ n : ℕ, ((Fin n → Bool) → ZMod p) =>
        fun x => q.2 (fun i : Fin q.1 => x i)
    refine ⟨⟨D, Set.countable_range _, ?_⟩⟩
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨f, hf⟩ := hne
    have hUn : U ∈ 𝓝 f := hU.mem_nhds hf
    rw [nhds_pi, Filter.mem_pi] at hUn
    obtain ⟨I, hI, t, ht, hsub⟩ := hUn
    obtain ⟨n, hn⟩ := prefix_inj hI.toFinset
    let g : (Fin n → Bool) → ZMod p := fun w =>
      if h : ∃ x ∈ hI.toFinset, (fun i : Fin n => x i) = w then f (Classical.choose h) else 0
    refine ⟨fun x => g (fun i : Fin n => x i), hsub ?_, ⟨n, g⟩, rfl⟩
    intro x hx
    have hxI : x ∈ hI.toFinset := hI.mem_toFinset.2 hx
    have hex : ∃ y ∈ hI.toFinset, (fun i : Fin n => y i) = (fun i : Fin n => x i) := ⟨x, hxI, rfl⟩
    have hval : g (fun i : Fin n => x i) = f x := by
      simp only [g, dif_pos hex]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = x := by
        apply hn _ hspec.1 _ hxI
        intro i hi
        exact congrFun hspec.2 ⟨i, hi⟩
      rw [heq]
    show g (fun i : Fin n => x i) ∈ t x
    rw [hval]
    exact mem_of_mem_nhds (ht x)
  · -- not metrizable
    classical
    intro hmet
    haveI : FirstCountableTopology ((ℕ → Bool) → ZMod p) := inferInstance
    obtain ⟨u, hu⟩ := (𝓝 (0 : (ℕ → Bool) → ZMod p)).exists_antitone_basis
    have hI : ∀ k, ∃ I : Set (ℕ → Bool), I.Finite ∧ ∃ t : (ℕ → Bool) → Set (ZMod p),
        (∀ i, t i ∈ 𝓝 (0 : ZMod p)) ∧ I.pi t ⊆ u k := by
      intro k
      have := hu.mem k
      rw [nhds_pi, Filter.mem_pi] at this
      exact this
    choose I hIf t ht hsub using hI
    have hC : (⋃ k, I k).Countable := Set.countable_iUnion fun k => (hIf k).countable
    obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ k, I k := by
      by_contra h
      push Not at h
      apply not_countable_cantor
      have : (Set.univ : Set (ℕ → Bool)).Countable := hC.mono fun y _ => h y
      exact Set.countable_univ_iff.1 this
    have hW : {g : (ℕ → Bool) → ZMod p | g x = 0} ∈ 𝓝 (0 : (ℕ → Bool) → ZMod p) := by
      apply IsOpen.mem_nhds
      · have hc : Continuous fun g : (ℕ → Bool) → ZMod p => g x := continuous_apply x
        exact (isOpen_discrete ({0} : Set (ZMod p))).preimage hc
      · rfl
    obtain ⟨k, hk⟩ := hu.toHasBasis.mem_iff.1 hW
    have hg : Function.update (0 : (ℕ → Bool) → ZMod p) x 1 ∈ u k := by
      apply hsub k
      intro i hi
      have hix : i ≠ x := fun h => hx (Set.mem_iUnion.2 ⟨k, h ▸ hi⟩)
      rw [Function.update_of_ne hix]
      exact mem_of_mem_nhds (ht k i)
    have := hk.2 hg
    simp at this

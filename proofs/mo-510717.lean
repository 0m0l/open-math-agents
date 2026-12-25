import OMAStatements.S_mo_510717

open OMA.S_mo_510717
namespace OMA_Helpers

variable {M : Set (E 3)}

-- PartialHomeomorph permits the identity on M even when M is not open.
lemma surface (hc : IsCompact M)
    (hp : ∀ x ∈ M, ∀ i : Fin 3, 2 ≤ i.val → x i = 0) :
    IsClosedSubmanifold 2 3 M := by
  let φ : PartialHomeomorph (E 3) (E 3) :=
    ⟨PartialEquiv.ofSet M, continuousOn_id, continuousOn_id⟩
  refine ⟨hc, fun x hx => ⟨φ, hx, contDiffOn_id, contDiffOn_id, ?_⟩⟩
  change id '' (M ∩ M) = M ∩ _
  rw [Set.image_id, Set.inter_self, Set.inter_eq_self_of_subset_left (show M ⊆
    {y | ∀ i : Fin 3, 2 ≤ i.val → y i = 0} from fun _ hx => hp _ hx)]

lemma pair_count (P : Finset (E 3)) (h : P.card = 2) : numDist P = 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  unfold numDist
  apply Finset.card_eq_one.mpr
  refine ⟨dist a b, ?_⟩
  ext r
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [dist_comm]
  · rintro rfl
    exact ⟨a, b, ⟨Or.inl rfl, Or.inr rfl, hab⟩, rfl⟩

open Classical in
lemma min_pair (M : Set (E 3)) :
    minDist M 2 = if M.Nontrivial then 1 else 0 := by
  classical
  unfold minDist
  split
  · next h =>
      obtain ⟨a, ha, b, hb, hab⟩ := h
      have hc : ({a,b} : Finset (E 3)).card = 2 := by simp [hab]
      have hne : {k | ∃ P : Finset (E 3), (P : Set (E 3)) ⊆ M ∧ P.card = 2 ∧ numDist P = k}.Nonempty :=
        ⟨_, {a,b}, by simp [Set.insert_subset_iff, ha, hb], hc, rfl⟩
      obtain ⟨P, _, hP, he⟩ := Nat.sInf_mem hne
      exact he.symm.trans (pair_count P hP)
  · next h =>
      refine Eq.trans (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)) Nat.sInf_empty
      rintro k ⟨P, hP, hc, _⟩
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < P.card)
      exact h ⟨a, hP ha, b, hP hb, hab⟩

lemma value (h : IsClosedSubmanifold 2 3 M) :
    restrictedF {N | IsClosedSubmanifold 2 3 N ∧ AmbientIsotopic 3 M N} 2 = minDist M 2 := by
  classical
  unfold restrictedF
  suffices {k | ∃ N ∈ {N | IsClosedSubmanifold 2 3 N ∧ AmbientIsotopic 3 M N},
      minDist N 2 = k} = {minDist M 2} by rw [this, csSup_singleton]
  ext k
  constructor
  · rintro ⟨N, ⟨_, H, _, _, hi, rfl⟩, rfl⟩
    obtain ⟨G, _, hl, _⟩ := hi 1
    rw [Set.mem_singleton_iff, min_pair, min_pair, Set.InjOn.image_nontrivial_iff hl.injective.injOn]
  · rintro rfl
    exact ⟨M, ⟨h, Prod.snd, contDiff_snd, fun _ => rfl,
      fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, Set.image_id M⟩, rfl⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510717.main) := by
  intro h
  let f : ℝ → E 3 := fun t => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  let M := f '' Set.Icc (0 : ℝ) 1
  have hm : IsClosedSubmanifold 2 3 M := by
    apply surface (isCompact_Icc.image hc)
    rintro _ ⟨t, _, rfl⟩ i hi
    have hi0 : i ≠ 0 := by intro e; subst i; simp at hi
    simp [f, hi0]
  have hs : IsClosedSubmanifold 2 3 {0} := by
    apply surface isCompact_singleton
    simp
  have hn : M.Nontrivial := by
    refine ⟨f 0, ⟨0, by simp, rfl⟩, f 1, ⟨1, by simp, rfl⟩, ?_⟩
    intro e
    have := congrArg (fun x : E 3 => x 0) e
    simp [f] at this
  have eq := h 3 le_rfl 2 (by decide) M {0} hm
    ((isConnected_Icc zero_le_one).image f hc.continuousOn) hs isConnected_singleton
  rw [value hm, value hs, min_pair, min_pair, if_pos hn, if_neg] at eq
  · contradiction
  · simp

import OMAStatements.S_arxiv_1809_03717
import Mathlib

open Set Function

theorem OMA.L03717.orb_sub {T : Type*} [TopologicalSpace T] (f : T → T) (S : Set T)
    (hS : IsClosed S) (hf : MapsTo f S S) (z : T) (hz : z ∈ S) :
    closure (range fun n : ℕ => f^[n] z) ⊆ S :=
  closure_minimal (by rintro _ ⟨n, rfl⟩; exact hf.iterate n hz) hS

theorem OMA.L03717.orb_inv {T : Type*} [TopologicalSpace T] (f : T → T) (hf : Continuous f)
    (z : T) : MapsTo f (closure (range fun n : ℕ => f^[n] z))
      (closure (range fun n : ℕ => f^[n] z)) := by
  intro a ha
  have := image_closure_subset_closure_image hf (mem_image_of_mem f ha)
  refine closure_mono ?_ this
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, by simp only [Function.iterate_succ_apply']⟩

theorem OMA.L03717.iso {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [Countable T] (M : Set T) (hM : IsClosed M) (hne : M.Nonempty) :
    ∃ p ∈ M, ∃ U : Set T, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ M, q ∈ U → q = p := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.mp hM.isCompact
  haveI : Nonempty M := hne.to_subtype
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed (f := fun m : M => ({m} : Set M))
    (fun _ => isClosed_singleton) (by ext q; simp)
  obtain ⟨q, hq⟩ := hm
  have hq' : q ∈ ({m} : Set M) := interior_subset hq
  rw [mem_singleton_iff] at hq'
  subst hq'
  have hopen : IsOpen ({q} : Set M) := by
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (singleton_subset_iff.2 hq)
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 hopen
  refine ⟨q, q.2, U, hU, ?_, ?_⟩
  · have : q ∈ Subtype.val ⁻¹' U := by rw [hpre]; rfl
    exact this
  · intro r hrM hrU
    have : (⟨r, hrM⟩ : M) ∈ Subtype.val ⁻¹' U := hrU
    rw [hpre] at this
    exact congrArg Subtype.val this

theorem OMA.L03717.key {T S : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace S] [T2Space S] (f : T → T) (g : S → S) (hf : Continuous f)
    (φ : T → S) (hφ : Continuous φ) (hsc : ∀ t, φ (f t) = g (φ t)) (y : S)
    (hy : OMA.S_arxiv_1809_03717.UniformlyRecurrent g y) (hyφ : y ∈ range φ) :
    ∃ x, φ x = y ∧ OMA.S_arxiv_1809_03717.UniformlyRecurrent f x ∧
      (Countable T → ∃ n : ℕ, 0 < n ∧ f^[n] x = x) := by
  set Oy := closure (range fun n : ℕ => g^[n] y) with hOy
  have hgOy : MapsTo g Oy Oy := by
    intro z hz
    show g z ∈ closure (range fun n : ℕ => g^[n] y)
    rw [← hy z hz]
    exact subset_closure ⟨1, rfl⟩
  set K := φ ⁻¹' Oy
  have hK : IsClosed K := isClosed_closure.preimage hφ
  have hKi : MapsTo f K K := by
    intro t ht
    show φ (f t) ∈ Oy
    rw [hsc]; exact hgOy ht
  obtain ⟨t0, ht0⟩ := hyφ
  have hKne : K.Nonempty := ⟨t0, by show φ t0 ∈ Oy; rw [ht0]; exact subset_closure ⟨0, rfl⟩⟩
  let Fam : Set (Set T) := {S | S.Nonempty ∧ IsClosed S ∧ MapsTo f S S}
  obtain ⟨M, hMK, hmin⟩ := zorn_superset_nonempty Fam (by
    intro c hcF hc hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · haveI : Nonempty c := hcne.to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_
        (fun s hs => (hcF hs).1) (fun s hs => (hcF hs).2.1.isCompact)
        (fun s hs => (hcF hs).2.1)
      intro a ha b hb
      rcases eq_or_ne a b with rfl | hne
      · exact ⟨a, ha, subset_rfl, subset_rfl⟩
      · rcases hc ha hb hne with h | h
        · exact ⟨a, ha, subset_rfl, h⟩
        · exact ⟨b, hb, h, subset_rfl⟩
    · exact isClosed_sInter fun s hs => (hcF hs).2.1
    · intro a ha
      exact mem_sInter.2 fun s hs => (hcF hs).2.2 (ha s hs)) K ⟨hKne, hK, hKi⟩
  obtain ⟨hMne, hMc, hMi⟩ := hmin.1
  have orbM : ∀ z ∈ M, closure (range fun n : ℕ => f^[n] z) = M := by
    intro z hz
    have hsub := OMA.L03717.orb_sub f M hMc hMi z hz
    exact Subset.antisymm hsub (hmin.2 ⟨⟨z, subset_closure ⟨0, rfl⟩⟩, isClosed_closure,
      OMA.L03717.orb_inv f hf z⟩ hsub)
  -- y ∈ φ '' M
  obtain ⟨m0, hm0⟩ := hMne
  have hφM : IsClosed (φ '' M) := (hMc.isCompact.image hφ).isClosed
  have hφMi : MapsTo g (φ '' M) (φ '' M) := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨f m, hMi hm, hsc m⟩
  have hz0 : φ m0 ∈ Oy := hMK hm0
  have hyM : y ∈ φ '' M := by
    have h1 := OMA.L03717.orb_sub g _ hφM hφMi (φ m0) ⟨m0, hm0, rfl⟩
    rw [hy _ hz0] at h1
    exact h1 (subset_closure ⟨0, rfl⟩)
  obtain ⟨x, hxM, hxy⟩ := hyM
  refine ⟨x, hxy, ?_, ?_⟩
  · intro z hz
    rw [orbM x hxM] at hz ⊢
    exact orbM z hz
  · intro hcount
    obtain ⟨p, hpM, U, hU, hpU, hUM⟩ := OMA.L03717.iso M hMc ⟨m0, hm0⟩
    have hfp : p ∈ closure (range fun n : ℕ => f^[n] (f p)) := by
      rw [orbM _ (hMi hpM)]; exact hpM
    obtain ⟨_, hwU, ⟨k, rfl⟩⟩ := mem_closure_iff.1 hfp U hU hpU
    have hper : f^[k + 1] p = p := by
      rw [Function.iterate_succ_apply]
      exact hUM _ (hMi.iterate k (hMi hpM)) hwU
    have hfin : closure (range fun n : ℕ => f^[n] p) ⊆
        (fun j => f^[j] p) '' Iio (k + 1) := by
      apply closure_minimal _ ((finite_Iio _).image _).isClosed
      rintro _ ⟨n, rfl⟩
      exact ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos _),
        Function.IsPeriodicPt.iterate_mod_apply hper n⟩
    have hx' : x ∈ closure (range fun n : ℕ => f^[n] p) := by
      rw [orbM p hpM]; exact hxM
    obtain ⟨j, -, rfl⟩ := hfin hx'
    refine ⟨k + 1, Nat.succ_pos _, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ hsurj hsc v y hy
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  have hf : Continuous (OMA.S_arxiv_1809_03717.shiftOn X hX v) := by
    unfold OMA.S_arxiv_1809_03717.shiftOn OMA.S_arxiv_1809_03717.shift
    exact Continuous.subtype_mk (continuous_pi fun p =>
      ((continuous_apply (p + v) : Continuous fun g : (Fin d → ℤ) → A => g (p + v)).comp
        continuous_subtype_val)) _
  obtain ⟨x, hx1, hx2, hx3⟩ := OMA.L03717.key (OMA.S_arxiv_1809_03717.shiftOn X hX v)
    (OMA.S_arxiv_1809_03717.shiftOn Y hY v) hf φ hφ (fun t => (hsc v).eq t) y hy (hsurj y)
  exact ⟨x, hx1, hx2, fun hc => hx3 hc.to_subtype⟩

import OMAStatements.S_mo_396219
import Mathlib

/-!
The orbit spans increase; while one of them is not invariant it grows strictly, so for a simple
pair the span reaches the whole space after `finrank` steps. Conversely an invariant subspace
containing `v ≠ 0` contains every orbit span of `v`. A basis transports the pair to
`Fin n → K` (conjugation), and orbit spans are transported along. A nonzero intertwiner
between passing pairs has invariant kernel and image, hence is bijective (Schur).
-/

open OMA.S_mo_396219 in
theorem OMA.solution : type_of% @OMA.S_mo_396219.main := by
  intro K V W _ _ _ _ _ _ _ p q
  have stepV : ∀ (v : V) (k : ℕ), orbitSpan p v (k + 1) =
      orbitSpan p v k ⊔ ((orbitSpan p v k).map p.1 ⊔ (orbitSpan p v k).map p.2) :=
    fun _ _ => rfl
  have invV : ∀ S : Submodule K V, S.map p.1 ≤ S → S.map p.2 ≤ S → ∀ v ∈ S, ∀ k,
      orbitSpan p v k ≤ S := by
    intro S h1 h2 v hv k
    induction k with
    | zero => exact (Submodule.span_singleton_le_iff_mem v S).mpr hv
    | succ k ih =>
      rw [stepV]
      exact sup_le ih (sup_le ((Submodule.map_mono ih).trans h1)
        ((Submodule.map_mono ih).trans h2))
  have stepW : ∀ (w : W) (k : ℕ), orbitSpan q w (k + 1) =
      orbitSpan q w k ⊔ ((orbitSpan q w k).map q.1 ⊔ (orbitSpan q w k).map q.2) :=
    fun _ _ => rfl
  have invW : ∀ S : Submodule K W, S.map q.1 ≤ S → S.map q.2 ≤ S → ∀ w ∈ S, ∀ k,
      orbitSpan q w k ≤ S := by
    intro S h1 h2 w hw k
    induction k with
    | zero => exact (Submodule.span_singleton_le_iff_mem w S).mpr hw
    | succ k ih =>
      rw [stepW]
      exact sup_le ih (sup_le ((Submodule.map_mono ih).trans h1)
        ((Submodule.map_mono ih).trans h2))
  have monoV : ∀ (v : V) (k : ℕ), orbitSpan p v k ≤ orbitSpan p v (k + 1) := by
    intro v k
    rw [stepV]
    exact le_sup_left
  have memV : ∀ (v : V) (k : ℕ), v ∈ orbitSpan p v k := by
    intro v k
    induction k with
    | zero => exact Submodule.mem_span_singleton_self v
    | succ k ih => exact monoV v k ih
  -- part 1
  have part1 : PairSimple p ↔ Passes p := by
    constructor
    · rintro ⟨hnt, hs⟩
      refine ⟨hnt, fun v hv => ?_⟩
      have claim : ∀ k, orbitSpan p v k = ⊤ ∨ k + 1 ≤ Module.finrank K (orbitSpan p v k) := by
        intro k
        induction k with
        | zero =>
          right
          show 0 + 1 ≤ Module.finrank K (Submodule.span K ({v} : Set V))
          rw [finrank_span_singleton hv]
        | succ k ih =>
          by_cases hk : orbitSpan p v k = ⊤
          · left
            rw [eq_top_iff, ← hk]
            exact monoV v k
          · rcases ih with h | h
            · exact absurd h hk
            right
            have hlt : orbitSpan p v k < orbitSpan p v (k + 1) := by
              refine lt_of_le_of_ne (monoV v k) (fun heq => ?_)
              have h1 : (orbitSpan p v k).map p.1 ≤ orbitSpan p v k := by
                calc (orbitSpan p v k).map p.1 ≤ orbitSpan p v (k + 1) := by
                      rw [stepV v k]
                      exact le_sup_left.trans le_sup_right
                  _ = orbitSpan p v k := heq.symm
              have h2 : (orbitSpan p v k).map p.2 ≤ orbitSpan p v k := by
                calc (orbitSpan p v k).map p.2 ≤ orbitSpan p v (k + 1) := by
                      rw [stepV v k]
                      exact le_sup_right.trans le_sup_right
                  _ = orbitSpan p v k := heq.symm
              rcases hs _ h1 h2 with hb | ht
              · have hm := memV v k
                rw [hb, Submodule.mem_bot] at hm
                exact hv hm
              · exact hk ht
            have := Submodule.finrank_lt_finrank_of_lt hlt
            omega
      rcases claim (Module.finrank K V) with h | h
      · exact h
      · have := Submodule.finrank_le (orbitSpan p v (Module.finrank K V))
        omega
    · rintro ⟨hnt, hpass⟩
      refine ⟨hnt, fun S h1 h2 => ?_⟩
      by_cases hS : S = ⊥
      · exact Or.inl hS
      · right
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
        rw [eq_top_iff, ← hpass v hv0]
        exact invV S h1 h2 v hv _
  refine ⟨part1, ?_, ?_⟩
  · intro hp
    have hpass := part1.mp hp
    let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
    refine ⟨(e.conj p.1, e.conj p.2), ⟨?_, ?_⟩, e, ?_, ?_⟩
    · have hn : 0 < Module.finrank K V := by
        have := hp.1
        exact Module.finrank_pos
      have : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, hn⟩⟩
      infer_instance
    · intro w hw
      have hc1 : (e.conj p.1).comp e.toLinearMap = e.toLinearMap.comp p.1 :=
        LinearMap.ext fun x => by simp
      have hc2 : (e.conj p.2).comp e.toLinearMap = e.toLinearMap.comp p.2 :=
        LinearMap.ext fun x => by simp
      have tr : ∀ k, (orbitSpan p (e.symm w) k).map e.toLinearMap ≤
          orbitSpan (e.conj p.1, e.conj p.2) w k := by
        intro k
        induction k with
        | zero =>
          show (Submodule.span K ({e.symm w} : Set V)).map e.toLinearMap ≤
            Submodule.span K ({w} : Set (Fin (Module.finrank K V) → K))
          rw [Submodule.map_span, Set.image_singleton]
          simp
        | succ k ih =>
          rw [stepV, Submodule.map_sup, Submodule.map_sup, ← Submodule.map_comp,
            ← Submodule.map_comp, ← hc1, ← hc2, Submodule.map_comp, Submodule.map_comp]
          exact sup_le_sup ih (sup_le_sup (Submodule.map_mono ih) (Submodule.map_mono ih))
      rw [Module.finrank_fin_fun, eq_top_iff]
      intro x _
      have hv0 : e.symm w ≠ 0 := by simpa using hw
      apply tr
      have hx : e.toLinearMap (e.symm x) = x := e.apply_symm_apply x
      rw [← hx]
      apply Submodule.mem_map_of_mem
      rw [hpass.2 _ hv0]
      trivial
    · intro x
      simp
    · intro x
      simp
  · intro hp hq
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.toLinearMap, fun h => ?_, he⟩
      have := hp.1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have h' := LinearMap.congr_fun h v
      simp at h'
      exact hv h'
    · rintro ⟨f, hf0, hf⟩
      have hinj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hS
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
        have h1 : (LinearMap.ker f).map p.1 ≤ LinearMap.ker f := by
          rintro _ ⟨x, hx, rfl⟩
          have hx' : f x = 0 := LinearMap.mem_ker.mp hx
          rw [LinearMap.mem_ker, hf.1 x, hx', map_zero]
        have h2 : (LinearMap.ker f).map p.2 ≤ LinearMap.ker f := by
          rintro _ ⟨x, hx, rfl⟩
          have hx' : f x = 0 := LinearMap.mem_ker.mp hx
          rw [LinearMap.mem_ker, hf.2 x, hx', map_zero]
        have htop := invV _ h1 h2 v hv (Module.finrank K V)
        rw [hp.2 v hv0, top_le_iff, LinearMap.ker_eq_top] at htop
        exact hf0 htop
      have hsurj : Function.Surjective f := by
        rw [← LinearMap.range_eq_top]
        have hS : LinearMap.range f ≠ ⊥ := by
          rw [Ne, LinearMap.range_eq_bot]
          exact hf0
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
        have h1 : (LinearMap.range f).map q.1 ≤ LinearMap.range f := by
          rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨p.1 x, hf.1 x⟩
        have h2 : (LinearMap.range f).map q.2 ≤ LinearMap.range f := by
          rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨p.2 x, hf.2 x⟩
        have htop := invW _ h1 h2 w hw (Module.finrank K W)
        rw [hq.2 w hw0, top_le_iff] at htop
        exact htop
      refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ?_, fun x => ?_⟩
      · simp only [LinearEquiv.coe_coe]
        exact hf.1 x
      · simp only [LinearEquiv.coe_coe]
        exact hf.2 x

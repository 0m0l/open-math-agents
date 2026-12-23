import OMAStatements.S_mo_452778

open OMA.S_mo_452778
open Quiver

namespace OMA.P_mo_452778

universe u v w q i

variable {K : Type u} [Field K] {V : Type v} [Quiver.{q} V] [Fintype V]
variable {ι : Type i}

lemma rep_zero (A : PathRep K V) (a : PathCoefficients K V) :
    RepresentationAction A a = 0 ↔ ∀ x y, BlockAction A (a x y) = 0 := by
  classical
  constructor
  · intro h x y
    apply LinearMap.ext
    intro z
    have he := congrArg (fun f : Module.End K (∀ x, A.space x) => f (Pi.single x z) y) h
    simp only [RepresentationAction, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, Pi.zero_apply] at he
    rw [Finset.sum_eq_single x] at he
    · simpa using he
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · simp
  · intro h
    apply LinearMap.ext
    intro z
    funext y
    simp [RepresentationAction, h]

lemma faithful_blocks (M : ι → PathRep K V) (S : Set ι) :
    Faithful M S ↔ ∀ (x y : V) (c : Path x y →₀ K),
      (∀ i ∈ S, BlockAction (M i) c = 0) → c = 0 := by
  classical
  unfold Faithful
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h x y c hc
    let a : PathCoefficients K V := Pi.single x (Pi.single y c)
    have ha : (LinearMap.pi fun i : S => RepresentationAction (M i)) a = 0 := by
      funext i
      apply (rep_zero _ _).2
      intro b d
      by_cases hb : b = x
      · subst b
        by_cases hd : d = y
        · subst d
          simpa [a] using hc i i.property
        · simp [a, Pi.single_eq_of_ne hd]
      · simp [a, Pi.single_eq_of_ne hb]
    have hh := congrFun (congrFun (h a ha) x) y
    simpa [a] using hh
  · intro h a ha
    funext x y
    apply h x y
    intro i hi
    apply (rep_zero (M i) a).1
    exact congrFun ha ⟨i, hi⟩

lemma rank_blocks (M : ι → PathRep K V) (S : Set ι) :
    FullSourceSinkRank M S ↔ ∀ (x y : V), IsSource x → IsSink y →
      ∀ c : Path x y →₀ K, (∀ i ∈ S, BlockAction (M i) c = 0) → c = 0 := by
  unfold FullSourceSinkRank
  simp only [linearIndependent_iff_injective_finsuppLinearCombination,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  have hh (x y : V) (c : Path x y →₀ K) (i : S) :
      Finsupp.linearCombination K (PathColumn M S) c i = BlockAction (M i) c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, BlockAction, PathColumn]
  constructor
  · intro h x y hx hy c hc
    apply h x y hx hy c
    funext i
    exact (hh x y c i).trans (hc i i.property)
  · intro h x y hx hy c hc
    apply h x y hx hy c
    intro i hi
    exact (hh x y c ⟨i, hi⟩).symm.trans (congrFun hc ⟨i, hi⟩)

lemma extend_zero (A : PathRep K V) {s x y t : V}
    (p : Path s x) (q : Path y t) (c : Path x y →₀ K)
    (h : BlockAction A c = 0) :
    BlockAction A (Finsupp.mapDomain (fun r => (p.comp r).comp q) c) = 0 := by
  apply LinearMap.ext
  intro z
  have hz := congrArg (fun f : A.space x →ₗ[K] A.space y => A.action q (f (A.action p z))) h
  rw [BlockAction, Finsupp.linearCombination_mapDomain]
  simpa [BlockAction, Finsupp.linearCombination_apply,
    Finsupp.sum, Function.comp_def, A.compose, LinearMap.sum_apply, map_sum, map_smul]
    using hz

lemma source_path {N : ℕ} (height : V → Fin (N+1))
    (inc : ∀ {x y}, (x ⟶ y) → height x < height y) (x : V) :
    ∃ s, IsSource s ∧ Nonempty (Path s x) := by
  classical
  induction n : (height x).val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : IsSource x
    · exact ⟨x, hx, ⟨Path.nil⟩⟩
    · unfold IsSource at hx
      push_neg at hx
      obtain ⟨y, hy⟩ := hx
      let e : y ⟶ x := Classical.choice hy
      obtain ⟨s, hs, ⟨p⟩⟩ := ih (height y).val (by have := inc e; omega) y rfl
      exact ⟨s, hs, ⟨p.cons e⟩⟩

lemma sink_path {N : ℕ} (height : V → Fin (N+1))
    (inc : ∀ {x y}, (x ⟶ y) → height x < height y) (x : V) :
    ∃ t, IsSink t ∧ Nonempty (Path x t) := by
  classical
  induction n : N - (height x).val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : IsSink x
    · exact ⟨x, hx, ⟨Path.nil⟩⟩
    · unfold IsSink at hx
      push_neg at hx
      obtain ⟨y, hy⟩ := hx
      let e : x ⟶ y := Classical.choice hy
      obtain ⟨t, ht, ⟨p⟩⟩ := ih (N - (height y).val) (by
        have h := inc e
        have hb := (height y).isLt
        omega) y rfl
      exact ⟨t, ht, ⟨e.toPath.comp p⟩⟩

lemma faithful_rank {N : ℕ} (height : V → Fin (N+1))
    (inc : ∀ {x y}, (x ⟶ y) → height x < height y)
    (M : ι → PathRep K V) (S : Set ι) :
    Faithful M S ↔ FullSourceSinkRank M S := by
  rw [faithful_blocks, rank_blocks]
  constructor
  · intro h x y _ _ c hc
    exact h x y c hc
  · intro h x y c hc
    obtain ⟨s, hs, ⟨p⟩⟩ := source_path height inc x
    obtain ⟨t, ht, ⟨q⟩⟩ := sink_path height inc y
    have inj : Function.Injective (fun r : Path x y => (p.comp r).comp q) :=
      q.comp_injective_left.comp p.comp_injective_right
    apply Finsupp.mapDomain_injective inj
    rw [Finsupp.mapDomain_zero]
    exact h s t hs ht _ fun i hi => extend_zero _ p q c (hc i hi)

end OMA.P_mo_452778

open OMA.P_mo_452778

theorem OMA.solution : type_of% @OMA.S_mo_452778.main := by
  classical
  intro K _ V _ _ ι N height inc M S
  rw [faithful_rank height inc M S]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨h, fun i hi => ?_⟩
    have hh := hd i hi
    rw [faithful_rank height inc, rank_blocks] at hh
    push_neg at hh
    obtain ⟨x, y, hx, hy, c, hc, hn⟩ := hh
    refine ⟨x, y, hx, hy, c, ?_, fun j hj hjn => hc j ⟨hj, hjn⟩⟩
    intro hz
    apply hn
    apply (rank_blocks M S).1 h x y hx hy c
    intro j hj
    by_cases e : j = i
    · subst j
      exact hz
    · exact hc j ⟨hj, e⟩
  · rintro ⟨h, hp⟩
    refine ⟨h, fun i hi hd => ?_⟩
    obtain ⟨x, y, hx, hy, c, hc, hn⟩ := hp i hi
    apply hc
    rw [(faithful_blocks M (S \ {i})).1 hd x y c
      (fun j hj => hn j hj.1 hj.2), map_zero]

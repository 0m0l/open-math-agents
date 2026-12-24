import OMAStatements.S_mo_489206

namespace OMA.P_mo_489206
open OMA.S_mo_489206

lemma frame_map {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M →ₗ[R] N) (p : N →ₗ[R] M) (hpe : ∀ y, p (e y) = y) (d : ℕ)
    (S : Submodule R M) : Frame R d S ↔ Frame R d (S.map e) := by
  constructor
  · rintro ⟨u, q, h1, h2⟩
    refine ⟨e ∘ₗ u, q ∘ₗ p, fun x => by simp [hpe, h1], fun y => ?_⟩
    simp only [Submodule.mem_map, h2, LinearMap.comp_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨u, q, h1, h2⟩
    have hu : ∀ x, e (p (u x)) = u x := by
      intro x
      obtain ⟨s, -, hs⟩ := (h2 (u x)).2 ⟨x, rfl⟩
      rw [← hs, hpe]
    refine ⟨p ∘ₗ u, q ∘ₗ e, fun x => by simp [hu, h1], fun y => ?_⟩
    simp only [LinearMap.comp_apply]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (h2 (e y)).1 ⟨y, hy, rfl⟩
      exact ⟨x, by rw [hx, hpe]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨s, hs, hs'⟩ := (h2 (u x)).2 ⟨x, rfl⟩
      rw [← hs', hpe]
      exact hs

variable {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)

noncomputable def proj (i : Node n) : V R a →ₗ[R] block R a i :=
  LinearMap.codRestrict (block R a i)
    (LinearMap.pi fun t => if h : (i.l ≤ t ∧ t ≤ i.r) then LinearMap.proj t else 0)
    (fun x t ht => by simp [ht])

lemma proj_sub (i : Node n) (y : block R a i) : proj R a i ((block R a i).subtype y) = y := by
  apply Subtype.ext
  funext t
  by_cases ht : i.l ≤ t ∧ t ≤ i.r
  · simp [proj, ht]
  · simp [proj, ht, y.2 t ht]

lemma qg_iff (U : Diagram R a) : QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
  constructor
  · rintro ⟨hF, hA⟩
    refine ⟨fun i => (frame_map _ _ (proj_sub R a i) _ _).1 (hF i), fun i j h => ?_,
      fun i _ x hx t ht => ?_, fun i _ x hx t ht => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hA i j h y hy, rfl⟩
    · obtain ⟨y, -, rfl⟩ := hx
      exact y.2 t (fun h => absurd h.2 (not_le.2 ht))
    · obtain ⟨y, -, rfl⟩ := hx
      exact y.2 t (fun h => absurd h.1 (not_le.2 ht))
  · rintro ⟨hF, hM, -, -⟩
    refine ⟨fun i => (frame_map _ _ (proj_sub R a i) _ _).2 (hF i), fun i j h x hx => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hM i j h ⟨x, hx, rfl⟩
    have : y = arrowMap R a h x := Subtype.ext hy'
    rw [← this]; exact hy

lemma support (W : Node n → Submodule R (V R a)) (hW : ArrayLocus R a W) (i : Node n) :
    W i ≤ block R a i := by
  intro x hx t ht
  have hlr : i.l.val < i.r.val := i.lt
  have hn : i.r.val < n := i.r.isLt
  rcases not_and_or.1 ht with h | h
  · rw [not_le] at h
    let j : Node n := ⟨i.l, ⟨n - 1, by omega⟩, by
      show i.l.val < n - 1; omega⟩
    have hij : Arrow i j := ⟨le_rfl, by show i.r.val ≤ n - 1; omega⟩
    exact hW.2.2.2 j (by show n - 1 + 1 = n; omega) x (hW.2.1 i j hij hx) t h
  · rw [not_le] at h
    let j : Node n := ⟨⟨0, by omega⟩, i.r, by show 0 < i.r.val; omega⟩
    have hij : Arrow i j := ⟨by show 0 ≤ i.l.val; omega, le_rfl⟩
    exact hW.2.2.1 j rfl x (hW.2.1 i j hij hx) t h

end OMA.P_mo_489206

open OMA.S_mo_489206 OMA.P_mo_489206 in
/-- Pushing subrepresentations into the ambient space along the injective block inclusions (with the coordinate projection as left inverse) preserves frames and inclusions; the boundary conditions force each W i into its block, so comap gives the unique preimage. -/
theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  refine ⟨qg_iff R a, fun W hW => ?_⟩
  let U : Diagram R a := fun i => (W i).comap (block R a i).subtype
  have hU : ambient R a U = W := by
    funext i
    show ((W i).comap (block R a i).subtype).map (block R a i).subtype = W i
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 (support R a W hW i)
  refine ⟨U, ⟨(qg_iff R a U).2 (hU ▸ hW), hU⟩, ?_⟩
  rintro U' ⟨-, hU'⟩
  funext i
  apply Submodule.map_injective_of_injective (block R a i).injective_subtype
  exact (congrFun hU' i).trans (congrFun hU i).symm

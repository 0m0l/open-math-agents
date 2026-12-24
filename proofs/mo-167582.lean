import OMAStatements.S_mo_167582

open OMA.S_mo_167582

private theorem detectRoot {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (S : Module.End K V) (T : Module.End K W) (inter : ∀ x, f (S x) = T (f x))
    (l : List K) (x : V) (kill : factors S l x = 0) (ne : f x ≠ 0) :
    ∃ a ∈ l, ∃ y, y ≠ 0 ∧ T y = a • y := by
  induction l generalizing x with
  | nil =>
    change x = 0 at kill
    exact (ne (by rw [kill,map_zero])).elim
  | cons a l ih =>
    by_cases h : f (S x - a • x) = 0
    · rw [map_sub,map_smul,inter,sub_eq_zero] at h
      exact ⟨a,by simp,f x,ne,h⟩
    · obtain ⟨b,hb,e⟩ := ih _ kill h
      exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem OMA.solution : type_of% @OMA.S_mo_167582.main := by
  intro K _ P H _ _ res edge
  have criterion (q : ℕ) : Function.Surjective (res q) ↔ P.d 0 0 q = 0 := by
    rw [← LinearMap.range_eq_top,edge,LinearMap.ker_eq_top]
  have eq : P.Degenerate ↔ ∀ q, Function.Surjective (res q) := by
    constructor
    · exact fun h q => (criterion q).mpr (h 0 0 q)
    · intro h r p q
      by_cases w : 2 < p + r + 2
      · have := P.width r (p+r+2) q w
        exact LinearMap.ext (fun _ => Subsingleton.elim _ _)
      · have er : r = 0 := by omega
        have ep : p = 0 := by omega
        subst r p
        exact (criterion q).mp (h q)
  refine ⟨eq, ?_⟩
  intro base sec left bottom S T roots inter kill fail
  obtain ⟨q,hq⟩ := not_forall.mp (mt eq.mpr fail)
  have nd := mt (criterion q).mpr hq
  have pos : 0 < q := by
    by_contra h
    have e : q = 0 := by omega
    subst q
    exact nd (LinearMap.ext fun x => left.injective ((bottom x).trans (map_zero base).symm))
  have nonzero : ¬ ∀ x, P.d 0 0 q x = 0 := fun h => nd (LinearMap.ext h)
  obtain ⟨x,hx⟩ := not_forall.mp nonzero
  exact ⟨q,pos,hq,detectRoot _ _ _ (inter q) _ x (kill q x) hx⟩

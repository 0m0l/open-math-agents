import OMAStatements.S_mo_320069

/-!
# An inverted vertex figure for the half-transitive polytope question

Credit: @Deldor14. Source: MathOverflow 320069. For the spectral
viewpoint see M. Winter, arXiv:2009.02179. Here no eigenspace or
multiplicity assumptions enter. At a single vertex apply unit inversion.
The inverted nearest neighbors must generate the whole inverted figure.
The converse theorem below shows that this search loses no witnesses.
-/
namespace OMA.R_mo_320069_R2
open OMA.S_mo_320069 RealInnerProductSpace EuclideanGeometry

/-- A chosen set of directions contains every edge at u exactly when
its inverted image generates the entire vertex figure. -/
def H1 : Prop :=
  ∀ (d : ℕ) (V : Finset (E d)) (u : E d), u ∈ V →
    (∀ w ∈ V, ‖w‖ = ‖u‖) → ∀ N : Set (E d), N ⊆ {w | w ∈ V ∧ w ≠ u} →
      ((∀ w, IsEdge V u w → w ∈ N) ↔
       ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N))

/-- The remaining search has one chosen ordered pair. Test one convex
hull, transitivity from one base vertex and the nearest orbit there. -/
def H2 : Prop :=
  ∃ (d : ℕ) (V : Finset (E d)) (u v : E d),
    let N := {w | w ∈ V ∧ w ≠ u ∧ ⟪u,w⟫ = ⟪u,v⟫}
    ∑ w ∈ V, w = 0 ∧ u ∈ V ∧ v ∈ V ∧ u ≠ v ∧
    (∀ x ∈ V, ∃ g, IsSym V g ∧ g u = x) ∧
    (∀ w ∈ V, w ≠ u → ⟪u,w⟫ ≤ ⟪u,v⟫) ∧
    (∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N)) ∧
    (∀ w ∈ N, ∃ g, IsSym V g ∧ ((g u = u ∧ g v = w) ∨ (g u = w ∧ g v = u))) ∧
    (∀ g, IsSym V g → ¬ (g u = v ∧ g v = u))

variable {d : ℕ} {V : Finset (E d)} {u v : E d} {g h : E d ≃ₗᵢ[ℝ] E d}

private theorem back (hg : IsSym V g) : IsSym V g.symm := by
  intro x
  simpa using (hg (g.symm x)).symm

private theorem chain (hg : IsSym V g) (hh : IsSym V h) : IsSym V (g.trans h) :=
  fun x => (hg x).trans (hh (g x))

private theorem carry (hg : IsSym V g) (e : IsEdge V u v) : IsEdge V (g u) (g v) := by
  obtain ⟨hu,hv,ne,c,eq,max⟩ := e
  refine ⟨(hg _).mp hu,(hg _).mp hv,g.injective.ne ne,g c,by simpa using eq,?_⟩
  intro w hw a b
  obtain ⟨x,rfl⟩ := g.surjective w
  simpa using max x ((hg x).mpr hw) (fun e => a (congrArg g e)) (fun e => b (congrArg g e))

private theorem radii (orbit : ∀ x ∈ V, ∃ g, IsSym V g ∧ g u = x) :
    ∀ x ∈ V, ‖x‖ = ‖u‖ := by
  intro x hx
  obtain ⟨g,_,rfl⟩ := orbit x hx
  exact g.norm_map _

private theorem strict {x y : E d} (r : ‖x‖ = ‖y‖) (ne : y ≠ x) :
    ⟪x,y⟫ < ⟪x,x⟫ := by
  have pos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)) 2
  rw [norm_sub_sq_real,← r] at pos
  rw [real_inner_self_eq_norm_sq]
  linarith

private theorem nearest (hu : u ∈ V) (hv : v ∈ V) (ne : u ≠ v)
    (orbit : ∀ x ∈ V, ∃ g, IsSym V g ∧ g u = x)
    (best : ∀ w ∈ V, w ≠ u → ⟪u,w⟫ ≤ ⟪u,v⟫) : IsEdge V u v := by
  have r := radii orbit v hv
  refine ⟨hu,hv,ne,u+v,?_,?_⟩
  · rw [inner_add_left,inner_add_left,real_inner_comm u v,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,r,add_comm]
  · intro w hw a b
    obtain ⟨g,hg,e⟩ := orbit v hv
    have le : ⟪v,w⟫ ≤ ⟪u,v⟫ := by
      obtain ⟨z,rfl⟩ := g.surjective w
      rw [← e,g.inner_map_map]
      exact (best z ((hg z).mpr hw) (fun h => b ((congrArg g h).trans e))).trans_eq
        (by rw [e])
    rw [inner_add_left,inner_add_left,real_inner_comm u v]
    exact add_lt_add_of_lt_of_le (strict (radii orbit w hw).symm a) le

private theorem flip (e : IsEdge V u v) : IsEdge V v u := by
  obtain ⟨hu,hv,ne,c,eq,h⟩ := e
  exact ⟨hv,hu,ne.symm,c,eq.symm,fun x hx a b => (h x hx b a).trans_eq eq⟩

/-- No additional restriction in H2: every witness gives such a pair. -/
theorem necessary (figure : H1) (zero : ∑ w ∈ V, w = 0)
    (trans : ∀ a ∈ V, ∀ b ∈ V, ∃ g, IsSym V g ∧ g a = b)
    (edges : ∀ a b x y, IsEdge V a b → IsEdge V x y →
      ∃ g, IsSym V g ∧ ((g a = x ∧ g b = y) ∨ (g a = y ∧ g b = x)))
    (bad : ∃ a b x y, IsEdge V a b ∧ IsEdge V x y ∧
      ∀ g, IsSym V g → ¬ (g a = x ∧ g b = y)) : H2 := by
  classical
  obtain ⟨a,b,x,y,e,xy,no⟩ := bad
  have ha := e.1
  have hb := e.2.1
  have ne := e.2.2.1
  have orbit := trans a ha
  have same (w) (edge : IsEdge V a w) : ⟪a,w⟫ = ⟪a,b⟫ := by
    obtain ⟨g,_,hg⟩ := edges a b a w e edge
    have eq := g.inner_map_map a b
    rcases hg with ⟨p,q⟩ | ⟨p,q⟩
    · rwa [p,q] at eq
    · rwa [p,q,real_inner_comm a w] at eq
  have best : ∀ w ∈ V, w ≠ a → ⟪a,w⟫ ≤ ⟪a,b⟫ := by
    obtain ⟨z,hz,hmax⟩ := (V.erase a).exists_max_image (fun z => ⟪a,z⟫)
      ⟨b,Finset.mem_erase.mpr ⟨ne.symm,hb⟩⟩
    obtain ⟨za,zV⟩ := Finset.mem_erase.mp hz
    have h := nearest ha zV za.symm orbit (fun w hw hwa =>
      hmax w (Finset.mem_erase.mpr ⟨hwa,hw⟩))
    exact fun w hw hwa => (hmax w (Finset.mem_erase.mpr ⟨hwa,hw⟩)).trans_eq (same _ h)
  let N := {w | w ∈ V ∧ w ≠ a ∧ ⟪a,w⟫ = ⟪a,b⟫}
  have hull := (figure d V a ha (radii orbit) N
    (fun _ hw => ⟨hw.1,hw.2.1⟩)).mp (fun w h => ⟨h.2.1,h.2.2.1.symm,same w h⟩)
  refine ⟨d,V,a,b,zero,ha,hb,ne,orbit,best,hull,?_,?_⟩
  · intro w hw
    exact edges a b a w e (nearest ha hw.1 hw.2.1.symm orbit
      (fun z hz hza => (best z hz hza).trans_eq hw.2.2.symm))
  · rintro g hg ⟨p,q⟩
    obtain ⟨h,hh,t⟩ := edges a b x y e xy
    rcases t with t | ⟨s,r⟩
    · exact no h hh t
    · exact no (g.trans h) (chain hg hh) (by simp [p,q,s,r])


theorem main : H1 → H2 → type_of% @OMA.S_mo_320069.main := by
  intro figure data
  obtain ⟨d,V,u,v,zero,hu,hv,ne,orbit,best,hull,localOrbit,hand⟩ := data
  have e := nearest hu hv ne orbit best
  let N := {w | w ∈ V ∧ w ≠ u ∧ ⟪u,w⟫ = ⟪u,v⟫}
  have localEdges := (figure d V u hu (radii orbit) N
    (fun _ hw => ⟨hw.1,hw.2.1⟩)).mpr hull
  have reach (x y) (xy : IsEdge V x y) :
      ∃ g, IsSym V g ∧ ((g u = x ∧ g v = y) ∨ (g u = y ∧ g v = x)) := by
    obtain ⟨g,hg,rfl⟩ := orbit x xy.1
    have t := carry (back hg) xy
    rw [g.symm_apply_apply] at t
    obtain ⟨h,hh,he⟩ := localOrbit _ (localEdges _ t)
    refine ⟨h.trans g,chain hh hg,?_⟩
    rcases he with ⟨a,b⟩ | ⟨a,b⟩
    · left; simp [a,b]
    · right; simp [a,b]
  refine ⟨d,V,zero,?_,?_,?_,u,v,v,u,e,flip e,hand⟩
  · intro x hx
    exact ⟨x,fun y hy a => strict ((radii orbit x hx).trans (radii orbit y hy).symm) a⟩
  · intro x hx y hy
    obtain ⟨g,hg,rfl⟩ := orbit x hx
    obtain ⟨h,hh,rfl⟩ := orbit y hy
    exact ⟨g.symm.trans h,chain (back hg) hh,by simp⟩
  · intro a b x y ab xy
    obtain ⟨g,hg,eg⟩ := reach a b ab
    obtain ⟨h,hh,eh⟩ := reach x y xy
    refine ⟨g.symm.trans h,chain (back hg) hh,?_⟩
    rcases eg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] using eh
    · simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      tauto

end OMA.R_mo_320069_R2

import OMAReductions.R_mo_296585_R1

namespace OMA.R_mo_296585_R1_H1_R1

open OMA.S_mo_296585 Set Metric
open scoped Pointwise

private theorem disk_int (e : ℂ ≃ₜ Plane) :
    interior (e '' closedBall (0 : ℂ) 1) = e '' ball (0 : ℂ) 1 := by
  rw [← e.image_interior, interior_closedBall' _ _]

private theorem disk_closure (e : ℂ ≃ₜ Plane) :
    closure (interior (e '' closedBall (0 : ℂ) 1)) = e '' closedBall (0 : ℂ) 1 := by
  rw [disk_int, ← e.image_closure, closure_ball _ one_ne_zero]

private theorem disk_connected (e : ℂ ≃ₜ Plane) :
    IsConnected (interior (e '' closedBall (0 : ℂ) 1)) := by
  rw [disk_int]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image
    e e.continuous.continuousOn

private theorem disk_compact (e : ℂ ≃ₜ Plane) :
    IsCompact (e '' closedBall (0 : ℂ) 1) := (isCompact_closedBall (0 : ℂ) 1).image e.continuous

private theorem disk_frontier {e : ℂ ≃ₜ Plane} {a : Circle → Plane}
    (he : ∀ s : Circle, e (s : ℂ) = a s) :
    frontier (e '' closedBall (0 : ℂ) 1) = range a := by
  rw [← e.image_frontier, frontier_closedBall' _ _]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (he ⟨z, hz⟩).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, s.property, he s⟩

private theorem point_in_disk {e : ℂ ≃ₜ Plane} {a : Circle → Plane}
    (he : ∀ s : Circle, e (s : ℂ) = a s) (s : Circle) :
    a s ∈ e '' closedBall (0 : ℂ) 1 :=
  ⟨s, sphere_subset_closedBall s.property, he s⟩

private theorem interior_exterior {K S : Set Plane} (hK : IsClosed K)
    (connected : IsPreconnected S) (separate : Disjoint S (frontier K)) :
    S ⊆ interior K ∨ S ⊆ Kᶜ := by
  have cover : S ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · refine Or.inl ?_
      by_contra hn
      apply Set.disjoint_left.mp separate hx
      rw [frontier, hK.closure_eq]
      exact ⟨h, hn⟩
    · exact Or.inr h
  by_cases inside : (S ∩ interior K).Nonempty
  · exact Or.inl (connected.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
      (Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)) cover inside)
  · refine Or.inr (fun x hx => (cover hx).resolve_left ?_)
    exact fun h => inside ⟨x, hx, h⟩

private theorem circle_other (t : Circle) : ∃ s : Circle, s ≠ t := by
  by_cases h : (1 : Circle) = t
  · subst t
    refine ⟨-1, ?_⟩
    intro he
    have h := congrArg (fun s : Circle => (s : ℂ)) he
    norm_num at h
  · exact ⟨1, h⟩

private theorem off_diagonal_connected :
    IsConnected {q : Circle × Circle | q.1 ≠ q.2} := by
  let F : Circle × Circle → Circle × Circle := fun p => (p.1, p.1 * p.2)
  have hF : Continuous F := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hset : F '' (univ ×ˢ ({1}ᶜ : Set Circle)) = {q : Circle × Circle | q.1 ≠ q.2} := by
    ext q
    rcases q with ⟨s, t⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨_, hv⟩, he⟩
      rw [← he]
      change u ≠ u * v
      intro h
      apply hv
      exact Set.mem_singleton_iff.mpr (by simpa using h.symm)
    · intro h
      refine ⟨(s, s⁻¹ * t), ⟨trivial, ?_⟩, by simp [F]⟩
      intro he
      apply h
      have he' : s⁻¹ * t = 1 := Set.mem_singleton_iff.mp he
      simpa [mul_assoc] using (congrArg (s * ·) he').symm
  rw [← hset]
  exact (isConnected_univ.prod (Circle.isPathConnected_compl_singleton 1).isConnected).image
    F hF.continuousOn

private theorem opposite_side {a b c : Circle → Plane} {e : ℂ ≃ₜ Plane}
    (ha : Continuous a) (hb : Continuous b) (he : ∀ s : Circle, e (s : ℂ) = c s)
    (diag : ∀ s, a s + b s + c s = 0)
    (unique : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z) :
    (∃ K : Set Plane, IsCompact K ∧ range a + range b ⊆ K ∧
      frontier K = range (fun s => -c s)) ∨
    (∀ s t : Circle, s ≠ t → -(a s + b t) ∉ e '' closedBall (0 : ℂ) 1) := by
  let G : Circle × Circle → Plane := fun q => -(a q.1 + b q.2)
  let S := G '' {q : Circle × Circle | q.1 ≠ q.2}
  have hG : Continuous G := ((ha.comp continuous_fst).add (hb.comp continuous_snd)).neg
  have conn : IsPreconnected S :=
    (off_diagonal_connected.image G hG.continuousOn).isPreconnected
  have apart : Disjoint S (frontier (e '' closedBall (0 : ℂ) 1)) := by
    rw [disk_frontier he]
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨s,t⟩, hst, rfl⟩ ⟨z, hz⟩
    change c z = -(a s + b t) at hz
    exact hst (unique s t z (by rw [hz]; abel)).1
  rcases interior_exterior (disk_compact e).isClosed conn apart with inside | outside
  · left
    let e' := e.trans (Homeomorph.neg Plane)
    have he' (s : Circle) : e' (s : ℂ) = -c s := by simp [e', he]
    refine ⟨e' '' closedBall (0 : ℂ) 1, disk_compact e', ?_, disk_frontier he'⟩
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    change a s + b t ∈ e' '' closedBall (0 : ℂ) 1
    by_cases h : s = t
    · subst t
      have eq : a s + b s = -c s := by
        calc a s + b s = (a s + b s + c s) - c s := by abel
             _ = -c s := by rw [diag]; simp
      rw [eq]
      exact point_in_disk he' s
    · obtain ⟨z, hz, hz'⟩ := interior_subset (inside ⟨(s, t), h, rfl⟩)
      refine ⟨z, hz, ?_⟩
      change e z = -(a s + b t) at hz'
      simp [e', hz']
  · exact Or.inr (fun s t h => outside ⟨(s,t), h, rfl⟩)

private theorem boundary_avoids_interior {a b c : Circle → Plane} {e : ℂ ≃ₜ Plane}
    (he : ∀ s : Circle, e (s : ℂ) = c s)
    (diag : ∀ s, a s + b s + c s = 0)
    (outside : ∀ s t : Circle, s ≠ t → -(a s + b t) ∉ e '' closedBall (0 : ℂ) 1)
    (s t : Circle) : -(a s + b t) ∉ interior (e '' closedBall (0 : ℂ) 1) := by
  intro h
  by_cases hst : s = t
  · subst t
    have eq : -(a s + b s) = c s := by
      calc -(a s + b s) = -(a s + b s + c s) + c s := by abel
           _ = c s := by rw [diag]; simp
    have hc : c s ∈ frontier (e '' closedBall (0 : ℂ) 1) := by
      rw [disk_frontier he]
      exact mem_range_self s
    rw [frontier] at hc
    exact hc.2 (eq ▸ h)
  · exact outside s t hst (interior_subset h)

private theorem interiors_separate {e f : ℂ ≃ₜ Plane}
    (h₁ : Disjoint (interior (e '' closedBall (0 : ℂ) 1))
      (frontier (f '' closedBall (0 : ℂ) 1)))
    (h₂ : Disjoint (interior (f '' closedBall (0 : ℂ) 1))
      (frontier (e '' closedBall (0 : ℂ) 1)))
    (hne : frontier (e '' closedBall (0 : ℂ) 1) ≠ frontier (f '' closedBall (0 : ℂ) 1)) :
    Disjoint (interior (e '' closedBall (0 : ℂ) 1)) (interior (f '' closedBall (0 : ℂ) 1)) := by
  apply Set.disjoint_left.mpr
  intro z he hf
  rcases interior_exterior (disk_compact f).isClosed (disk_connected e).isPreconnected h₁ with
    ef | outside
  · rcases interior_exterior (disk_compact e).isClosed (disk_connected f).isPreconnected h₂ with
      fe | outside
    · have eq := congrArg closure (Set.Subset.antisymm ef fe)
      rw [disk_closure, disk_closure] at eq
      exact hne (congrArg frontier eq)
    · exact outside hf (interior_subset he)
  · exact outside he (interior_subset hf)

private theorem sum_interiors_avoid_curve {a b c : Circle → Plane}
    {ea eb : ℂ ≃ₜ Plane}
    (hea : ∀ s : Circle, ea (s : ℂ) = a s) (heb : ∀ s : Circle, eb (s : ℂ) = b s)
    (unique : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z)
    (avoidA : ∀ s t : Circle, -(b s + c t) ∉ interior (ea '' closedBall (0 : ℂ) 1))
    (avoidB : ∀ s t : Circle, -(c s + a t) ∉ interior (eb '' closedBall (0 : ℂ) 1))
    {u v : Plane} (hu : u ∈ interior (ea '' closedBall (0 : ℂ) 1))
    (hv : v ∈ interior (eb '' closedBall (0 : ℂ) 1)) (t : Circle) :
    -(u + v) ≠ c t := by
  intro h
  let f := (eb.trans (Homeomorph.neg Plane)).trans (Homeomorph.addRight (-c t))
  have hf (s : Circle) : f (s : ℂ) = -b s - c t := by simp [f, heb, sub_eq_add_neg]
  have hf' (z : ℂ) : f z = -eb z - c t := by simp [f, sub_eq_add_neg]
  have left : Disjoint (interior (ea '' closedBall (0 : ℂ) 1))
      (frontier (f '' closedBall (0 : ℂ) 1)) := by
    rw [disk_frontier hf]
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨s, rfl⟩
    exact avoidA s t (by convert hx using 1; abel)
  have right : Disjoint (interior (f '' closedBall (0 : ℂ) 1))
      (frontier (ea '' closedBall (0 : ℂ) 1)) := by
    rw [disk_frontier hea, disk_int]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
    apply avoidB t s
    rw [disk_int]
    exact ⟨z, hz, by rw [hs, hf']; abel⟩
  have different : frontier (ea '' closedBall (0 : ℂ) 1) ≠
      frontier (f '' closedBall (0 : ℂ) 1) := by
    intro eq
    rw [disk_frontier hea, disk_frontier hf] at eq
    obtain ⟨s, hs⟩ := circle_other t
    have hm : -b s - c t ∈ range a := by
      rw [eq]
      exact mem_range_self s
    obtain ⟨r, hr⟩ := hm
    exact hs (unique r s t (by rw [hr]; abel)).2
  apply Set.disjoint_left.mp (interiors_separate left right different) hu
  rw [disk_int] at hv ⊢
  obtain ⟨z, hz, rfl⟩ := hv
  exact ⟨z, hz, by rw [hf', ← h]; abel⟩

/-- The parametrized planar Jordan–Schoenflies theorem. -/
def H1 : Prop :=
  ∀ a : Circle → Plane, Topology.IsEmbedding a →
    ∃ e : ℂ ≃ₜ Plane, ∀ s : Circle, e (s : ℂ) = a s

/-- A disk map fixing the unit circle must hit the origin. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ, Continuous f → (∀ s : Circle, f (s : ℂ) = (s : ℂ)) →
    ∃ z ∈ closedBall (0 : ℂ) 1, f z = 0

theorem main : H1 → H2 → OMA.R_mo_296585_R1.H1 := by
  intro schoenflies disk_zero a b c ha hb hc diag unique
  obtain ⟨ea, hea⟩ := schoenflies a ha
  obtain ⟨eb, heb⟩ := schoenflies b hb
  obtain ⟨ec, hec⟩ := schoenflies c hc
  have diagB (s : Circle) : b s + c s + a s = 0 := by
    rw [show b s + c s + a s = a s + b s + c s by abel, diag]
  have diagC (s : Circle) : c s + a s + b s = 0 := by
    rw [show c s + a s + b s = a s + b s + c s by abel, diag]
  have uniqueB x y z (h : b x + c y + a z = 0) : x = y ∧ y = z := by
    obtain ⟨h₁, h₂⟩ := unique z x y (by rwa [show a z + b x + c y = b x + c y + a z by abel])
    exact ⟨h₂, h₂.symm.trans h₁.symm⟩
  have uniqueC x y z (h : c x + a y + b z = 0) : x = y ∧ y = z := by
    obtain ⟨h₁, h₂⟩ := unique y z x (by rwa [show a y + b z + c x = c x + a y + b z by abel])
    exact ⟨h₂.symm.trans h₁.symm, h₁⟩
  rcases opposite_side ha.continuous hb.continuous hec diag unique with done | outC
  · exact Or.inl done
  rcases opposite_side hb.continuous hc.continuous hea diagB uniqueB with done | outA
  · exact Or.inr (Or.inl done)
  rcases opposite_side hc.continuous ha.continuous heb diagC uniqueC with done | outB
  · exact Or.inr (Or.inr done)
  exfalso
  let UA := interior (ea '' closedBall (0 : ℂ) 1)
  let UB := interior (eb '' closedBall (0 : ℂ) 1)
  let KC := ec '' closedBall (0 : ℂ) 1
  let G : Plane × Plane → Plane := fun p => -(p.1 + p.2)
  let S := G '' (UA ×ˢ UB)
  have hG : Continuous G := (continuous_fst.add continuous_snd).neg
  have conn : IsPreconnected S :=
    (((disk_connected ea).prod (disk_connected eb)).image G hG.continuousOn).isPreconnected
  have apart : Disjoint S (frontier KC) := by
    rw [disk_frontier hec]
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩ ⟨t, ht⟩
    exact sum_interiors_avoid_curve hea heb unique
      (boundary_avoids_interior hea diagB outA) (boundary_avoids_interior heb diagC outB)
      hu hv t ht.symm
  obtain ⟨t, ht⟩ := circle_other 1
  have closedMem : -(a t + b 1) ∈ closure S := by
    apply image_closure_subset_closure_image hG
    refine ⟨(a t, b 1), ?_, rfl⟩
    rw [closure_prod_eq]
    change (a t, b 1) ∈
      closure (interior (ea '' closedBall (0 : ℂ) 1)) ×ˢ
      closure (interior (eb '' closedBall (0 : ℂ) 1))
    rw [disk_closure, disk_closure]
    exact ⟨point_in_disk hea t, point_in_disk heb 1⟩
  have outside : S ⊆ KCᶜ := by
    rcases interior_exterior (disk_compact ec).isClosed conn apart with inside | outside
    · exact False.elim (outC t 1 ht ((closure_minimal (inside.trans interior_subset)
        (disk_compact ec).isClosed) closedMem))
    · exact outside
  let F (z : ℂ) := ea.symm (-(eb z + ec z))
  have hF : Continuous F := ea.symm.continuous.comp (eb.continuous.add ec.continuous).neg
  have fixes (s : Circle) : F (s : ℂ) = (s : ℂ) := by
    have eq : -(b s + c s) = a s := by
      calc -(b s + c s) = -(b s + c s + a s) + a s := by abel
           _ = a s := by rw [diagB]; simp
    dsimp only [F]
    rw [heb, hec, eq, ← hea, ea.symm_apply_apply]
  obtain ⟨z,hz,hzero⟩ := disk_zero F hF fixes
  have zInner : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    have leZ : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    rcases lt_or_eq_of_le leZ with ltZ | eqZ
    · exact ltZ
    · let s : Circle := ⟨z, (mem_sphere_zero_iff_norm.mpr eqZ : z ∈ sphere (0 : ℂ) 1)⟩
      have hz0 : z = 0 := (fixes s).symm.trans hzero
      simp [hz0] at eqZ
  have ha0 : ea 0 ∈ UA := by
    dsimp [UA]
    rw [disk_int]
    exact ⟨0, mem_ball_self zero_lt_one, rfl⟩
  have hbz : eb z ∈ UB := by
    dsimp [UB]
    rw [disk_int]
    exact ⟨z, zInner, rfl⟩
  have heq : -(eb z + ec z) = ea 0 := by
    have h := congrArg ea hzero
    simpa [F] using h
  have heq' : ec z = -(ea 0 + eb z) := by
    rw [← heq]
    abel
  apply outside (show ec z ∈ S from ⟨(ea 0, eb z), ⟨ha0, hbz⟩, heq'.symm⟩)
  exact ⟨z, hz, rfl⟩

end OMA.R_mo_296585_R1_H1_R1

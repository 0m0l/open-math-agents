import OMAReductions.R_opg_seymours_self_minor_conjecture_R4_H2_R2

-- Credit: @a458312
-- Source: Max Pitz, arXiv:2612.37394, Proposition 4.1.
-- https://arxiv.org/abs/2612.37394
-- An old branch cannot stay in a leaf because it needs two
-- distinct neighbors. Project it to the old graph. For a singleton
-- permutation each old vertex is used, so each attached leaf
-- in the source needs a distinct target leaf at the image vertex.

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
namespace LeafProjection

-- Restriction to core vertices collapses a pendant edge, so it
-- preserves reachability even though it need not be a graph homomorphism.
private theorem lift_reach {U W : Type} {J : SimpleGraph U} {K : SimpleGraph W}
    (f : U → W) (h : ∀ u v, J.Adj u v → K.Adj (f u) (f v) ∨ f u = f v)
    {u v : U} (r : J.Reachable u v) : K.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    rcases h _ _ e with t | t
    · exact t.reachable.trans ih
    · rw [t]
      exact ih

private theorem first_step {U : Type} {J : SimpleGraph U} {u v : U}
    (r : J.Reachable u v) (ne : u ≠ v) : ∃ t, J.Adj u t := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => exact (ne rfl).elim
  | cons e _ => exact ⟨_,e⟩

end LeafProjection

open LeafProjection

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2.H1 := by
  classical
  intro V G H hadj a b two M connected disjoint edge
  have center (v : V) : (v,0).2 ≤ a (v,0).1 := Nat.zero_le _
  have unique {x y : V × ℕ} (h : x.2 ≠ 0) (e : H.Adj x y) : y = (x.1,0) := by
    rcases (hadj _ _).mp e with ⟨h0,_⟩ | ⟨t,⟨h0,_⟩ | ⟨h0,_⟩⟩
    · exact (h h0).elim
    · exact (h h0).elim
    · exact Prod.ext t.symm h0
  have exits {s : Set (V × ℕ)} (hs : (H.induce s).Connected)
      {x y : V × ℕ} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
      ∃ z ∈ s, H.Adj x z := by
    obtain ⟨z,hz⟩ := first_step (hs.preconnected ⟨x,hx⟩ ⟨y,hy⟩)
      (fun e => ne (congrArg Subtype.val e))
    exact ⟨z,z.property,hz⟩
  have conn (v : V) := (connected _ (center v)).1
  have port (v : V) (n : ℕ) (hn : n ≤ a v) (h0 : n ≠ 0) :
      ∃ z ∈ M (v,0), ∃ t ∈ M (v,n), H.Adj z t :=
    edge _ _ (center v) hn ((hadj _ _).mpr (Or.inr ⟨rfl,Or.inl ⟨rfl,h0⟩⟩))
  let B (v : V) := {w : V | (w,0) ∈ M (v,0)}
  have meets (v : V) : ∃ y, y ∈ B v := by
    by_contra! h
    have nonzero (x : V × ℕ) (hx : x ∈ M (v,0)) : x.2 ≠ 0 := by
      intro hx0
      apply h x.1
      show (x.1,0) ∈ M (v,0)
      rw [show (x.1,0) = x from Prod.ext rfl hx0.symm]
      exact hx
    obtain ⟨x,hx,s,hs,e⟩ := port v 1 (by have := two v; omega) (by decide)
    obtain ⟨y,hy,t,ht,f⟩ := port v 2 (two v) (by decide)
    have eq : x = y := by
      by_contra hn
      obtain ⟨z,hz,xz⟩ := exits (conn v) hx hy hn
      exact nonzero z hz (congrArg Prod.snd (unique (nonzero x hx) xz))
    subst y
    have st := (unique (nonzero x hx) e).trans (unique (nonzero x hx) f).symm
    exact Set.disjoint_left.mp (disjoint (v,1) (v,2) (le_trans (by decide : 1 ≤ 2) (two v))
      (two v) (by simp)) hs (st.symm ▸ ht)
  have old (v : V) (z : V × ℕ) (hz : z ∈ M (v,0)) : z.1 ∈ B v := by
    by_cases h : z.2=0
    · show (z.1,0) ∈ M (v,0)
      rw [show (z.1,0) = z from Prod.ext rfl h.symm]
      exact hz
    obtain ⟨w,hw⟩ := meets v
    obtain ⟨t,ht,zt⟩ := exits (conn v) hz (show (w,0) ∈ M (v,0) from hw)
      (fun e => h (congrArg Prod.snd e))
    show (z.1,0) ∈ M (v,0)
    exact unique h zt ▸ ht
  have sep {v w : V} (ne : v ≠ w) : Disjoint (B v) (B w) :=
    Set.disjoint_left.mpr fun _ hv hw =>
      Set.disjoint_left.mp (disjoint _ _ (center v) (center w)
        (fun e => ne (congrArg Prod.fst e))) hv hw
  refine ⟨B,⟨?_,fun _ _ h => sep h,?_⟩,?_⟩
  · intro v
    let π : M (v,0) → B v := fun z => ⟨z.val.1,old v z.val z.property⟩
    have proj (x y : M (v,0)) (e : (H.induce (M (v,0))).Adj x y) :
        (G.induce (B v)).Adj (π x) (π y) ∨ π x=π y := by
      rcases (hadj _ _).mp e with ⟨_,_,xy⟩ | ⟨eq,_⟩
      · exact Or.inl xy
      · exact Or.inr (Subtype.ext eq)
    obtain ⟨w,hw⟩ := meets v
    apply (G.induce (B v)).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨w,hw⟩,?_⟩
    rintro ⟨t,ht⟩
    exact lift_reach π proj ((conn v).preconnected ⟨(w,0),hw⟩ ⟨(t,0),ht⟩)
  · intro v w vw
    obtain ⟨x,hx,y,hy,xy⟩ := edge _ _ (center v) (center w) ((hadj _ _).mpr (Or.inl ⟨rfl,rfl,vw⟩))
    refine ⟨x.1,old v x hx,y.1,old w y hy,?_⟩
    rcases (hadj _ _).mp xy with ⟨_,_,e⟩ | ⟨t,_⟩
    · exact e
    · exact (Set.disjoint_left.mp (sep vw.ne) (old v x hx) (t.symm ▸ old w y hy)).elim
  · intro f hf v
    have outside {n : ℕ} (h : n ≤ a v) (u : n ≠ 0) {t : V × ℕ} (ht : t ∈ M (v,n)) :
        t.2 ≠ 0 := by
      intro h0
      have own : t.1 ∈ B (f.symm t.1) := by rw [hf,f.apply_symm_apply]; exact Set.mem_singleton _
      have e : t = (t.1,0) := Prod.ext rfl h0
      have ne : (v,n) ≠ (f.symm t.1,0) := fun h' => u (congrArg Prod.snd h')
      exact Set.disjoint_left.mp (disjoint _ _ h (center _) ne) ht (e.symm ▸
        (show (t.1,0) ∈ M (f.symm t.1,0) from own))
    have leaf (i : Fin (a v)) :
        ∃ j : Fin (b (f v)), (f v,j.val+1) ∈ M (v,i.val+1) := by
      obtain ⟨z,hz,t,ht,zt⟩ := port v (i.val+1) i.isLt (by omega)
      have t0 := outside (n:=i.val+1) i.isLt (by omega) ht
      have e := unique t0 zt.symm
      have h := old v z hz
      rw [hf,Set.mem_singleton_iff,e] at h
      have val : t.1=f v := h
      have bound := (connected (v,i.val+1) i.isLt).2 t ht
      rw [val] at bound
      refine ⟨⟨t.2-1,by omega⟩,?_⟩
      have eq : (f v,t.2-1+1) = t := Prod.ext val.symm (by omega)
      exact eq.symm ▸ ht
    choose g hg using leaf
    have inj : Function.Injective g := by
      intro i j e
      by_contra ne
      have n : (v,i.val+1) ≠ (v,j.val+1) := by
        intro h
        exact ne (Fin.ext (Nat.succ.inj (congrArg Prod.snd h)))
      exact Set.disjoint_left.mp (disjoint (v,i.val+1) (v,j.val+1) i.isLt j.isLt n) (hg i) (e.symm ▸ hg j)
    simpa using Fintype.card_le_of_injective g inj


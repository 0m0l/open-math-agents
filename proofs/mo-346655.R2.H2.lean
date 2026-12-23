import OMAReductions.R_mo_346655_R2

-- Reused by lts-wiki: OMA.R_mo_346655_R2.H2 states the same proposition as OMA.R_mo_346655_R1.H2,
-- solved in proofs/mo-346655.R1.H2.lean (LTS b551e96). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b551e9617b97a24cee14be4244507e8159bf468b/proofs/mo-346655.R1.H2.lean (via LTS Wiki)

/-!
# Realizing a six-edge polygonal path
Credit: @Oceanswave

The tent weights centered at the integers 0 through 6 give a continuous
interpolant on the whole real line. On each unit interval only its two endpoint
weights contribute. An interior point of one edge can coincide neither with a
vertex nor with an interior point of another edge.
-/
namespace PolygonalPath
open Set OMA.S_mo_346655
open AffineMap

private def weight (j : Fin 7) (t : ℝ) := max 0 (1 - |t - j.val|)
private def curve (p : Fin 7 → Plane) (t : ℝ) := ∑ j, weight j t • p j
private def edge (p : Fin 7 → Plane) (i : Fin 6) := lineMap (p i.castSucc) (p i.succ) (k := ℝ)

private lemma vertex (p : Fin 7 → Plane) (j : Fin 7) : curve p j.val = p j := by
  unfold curve
  rw [Finset.sum_eq_single j]
  · simp [weight]
  · intro k _ hk
    have ne : k.val ≠ j.val := fun e => hk (Fin.ext e)
    have gap : 1 ≤ |(j.val:ℝ)-k.val| := by
      rcases lt_or_gt_of_ne ne with l|l
      · have h : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast l
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast l
        rw [abs_of_nonpos (by linarith)]; linarith
    simp [weight,max_eq_left (by linarith : 1-|(j.val:ℝ)-k.val| ≤ 0)]
  · simp

private lemma interpolate (p : Fin 7 → Plane) (i : Fin 6) {u : ℝ} (hu : u ∈ Icc 0 1) :
    curve p (i.val+u) = edge p i u := by
  have ne : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
  unfold curve
  let pair : Finset (Fin 7) := {i.castSucc,i.succ}
  have reduce := Finset.sum_subset (s₁ := pair) (s₂ := Finset.univ)
    (f := fun j => weight j (i.val+u) • p j) (Finset.subset_univ _) (by
      intro j _ hj
      have h₀ : j.val ≠ i.val := fun e => hj (by simp [pair,(show j = i.castSucc from Fin.ext e)])
      have h₁ : j.val ≠ i.val+1 := fun e => hj (by simp [pair,(show j = i.succ from Fin.ext e)])
      have gap : 1 ≤ |(i.val:ℝ)+u-j.val| := by
        rcases lt_or_gt_of_ne h₀ with l|l
        · have h : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast l
          rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
        · have h : i.val+2 ≤ j.val := by omega
          have h' : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
      simp [weight,max_eq_left (by linarith : 1-|(i.val:ℝ)+u-j.val| ≤ 0)])
  rw [← reduce]
  have left : weight i.castSucc (i.val+u) = 1-u := by
    simp [weight,abs_of_nonneg hu.1,max_eq_right (sub_nonneg.mpr hu.2)]
  have right : weight i.succ (i.val+u) = u := by
    have eq : (i.val:ℝ)+u-(i.val+1) = u-1 := by ring
    simp [weight,Fin.val_succ,Nat.cast_add,eq,abs_of_nonpos (sub_nonpos.mpr hu.2),max_eq_right hu.1]
  simp [pair,ne,left,right,edge,lineMap_apply_module]

private lemma classify (p : Fin 7 → Plane) {t : ℝ} (ht : t ∈ Icc 0 6) :
    (∃ j : Fin 7, t = j.val ∧ curve p t = p j) ∨
      ∃ (i : Fin 6) (u : ℝ), u ∈ Ioo 0 1 ∧ t = i.val+u ∧ curve p t = edge p i u := by
  have lo := Nat.floor_le ht.1
  have hi := Nat.lt_floor_add_one t
  have bound : ⌊t⌋₊ ≤ 6 := by exact_mod_cast lo.trans ht.2
  by_cases h : t = (⌊t⌋₊:ℝ)
  · let j : Fin 7 := ⟨⌊t⌋₊,by omega⟩
    exact Or.inl ⟨j,h,(congrArg (curve p) h).trans (vertex p j)⟩
  · have lt : (⌊t⌋₊:ℝ) < t := lt_of_le_of_ne lo (Ne.symm h)
    have small : ⌊t⌋₊ < 6 := by exact_mod_cast lt.trans_le ht.2
    let i : Fin 6 := ⟨⌊t⌋₊,small⟩
    let u := t-i.val
    have hu : u ∈ Ioo 0 1 := ⟨by dsimp [u,i]; linarith,by dsimp [u,i]; linarith⟩
    have ht' : t = i.val+u := by dsimp [u]; ring
    exact Or.inr ⟨i,u,hu,ht',ht' ▸ interpolate p i ⟨hu.1.le,hu.2.le⟩⟩

private lemma injectiveOn (p : Fin 7 → Plane) (hp : Function.Injective p)
    (hv : ∀ i : Fin 6, Disjoint (openSegment ℝ (p i.castSucc) (p i.succ)) (range p))
    (hd : ∀ i j : Fin 6, i ≠ j → Disjoint (openSegment ℝ (p i.castSucc) (p i.succ))
      (openSegment ℝ (p j.castSucc) (p j.succ))) : InjOn (curve p) (Icc 0 6) := by
  intro a ha b hb eq
  rcases classify p ha with ⟨i,ai,vi⟩|⟨i,u,hu,ai,vi⟩ <;>
    rcases classify p hb with ⟨j,bj,vj⟩|⟨j,v,hv',bj,vj⟩ <;> rw [vi,vj] at eq
  · rw [ai,bj,hp eq]
  · exact False.elim (Set.disjoint_left.mp (hv j) (lineMap_mem_openSegment ℝ _ _ hv') ⟨i,eq⟩)
  · exact False.elim (Set.disjoint_left.mp (hv i) (lineMap_mem_openSegment ℝ _ _ hu) ⟨j,eq.symm⟩)
  · by_cases he : i=j
    · subst j
      have ends : p i.castSucc ≠ p i.succ := by intro e; have := congrArg Fin.val (hp e); simp at this
      have coeff := lineMap_injective ℝ ends eq
      rw [ai,bj,coeff]
    · exact False.elim (Set.disjoint_left.mp (hd i j he) (lineMap_mem_openSegment ℝ _ _ hu)
        (by change edge p i u ∈ _; rw [eq]; exact lineMap_mem_openSegment ℝ _ _ hv'))

end PolygonalPath

open PolygonalPath OMA.S_mo_346655 Set in
theorem OMA.solution : OMA.R_mo_346655_R2.H2 := by
  intro p
  dsimp only
  intro hp hv hd
  let arc : C(unitInterval,Plane) := ⟨fun t => curve p (6*(t:ℝ)),by
    unfold curve weight
    fun_prop⟩
  have domain (t : unitInterval) : 6*(t:ℝ) ∈ Icc (0:ℝ) 6 := ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
  have inj : Function.Injective arc := by
    intro a b h
    have he := injectiveOn p hp hv hd (domain a) (domain b) h
    exact Subtype.ext (by linarith)
  have end0 : arc 0 = p 0 := by simpa [arc] using vertex p (0 : Fin 7)
  have end1 : arc 1 = p 6 := by simpa [arc] using vertex p (6 : Fin 7)
  refine ⟨arc,inj,end0,end1,Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨t,ht,rfl⟩
    rcases classify p (domain t) with ⟨j,eq,atV⟩|⟨i,u,hu,_,atE⟩
    · left
      have low : (0:ℝ) < j.val := by linarith [ht.1]
      have high : (j.val:ℝ) < 6 := by linarith [ht.2]
      have l : 0 < j.val := by exact_mod_cast low
      have h : j.val < 6 := by exact_mod_cast high
      let k : Fin 5 := ⟨j.val-1,by omega⟩
      have id : k.succ.castSucc = j := Fin.ext (by dsimp [k]; omega)
      exact ⟨k,(congrArg p id).trans atV.symm⟩
    · right
      exact mem_iUnion.mpr ⟨i,by change curve p (6*(t:ℝ)) ∈ _; rw [atE]; exact lineMap_mem_openSegment ℝ _ _ hu⟩
  · intro y hy
    have realize (s : ℝ) (hs : s ∈ Ioo 0 6) (he : curve p s = y) : y ∈ arcInterior arc := by
      let t : unitInterval := ⟨s/6,by constructor <;> linarith [hs.1,hs.2]⟩
      refine ⟨t,⟨by dsimp [t]; linarith [hs.1],by dsimp [t]; linarith [hs.2]⟩,?_⟩
      change curve p (6*(s/6)) = y
      convert he using 2 <;> ring
    rcases hy with ⟨k,rfl⟩|inside
    · apply realize k.succ.castSucc.val _ (vertex p _)
      have h : k.val < 5 := k.isLt
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,Set.mem_Ioo]
      exact ⟨by positivity,by exact_mod_cast (show k.val+1<6 by omega)⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp inside
      rw [openSegment_eq_image_lineMap] at hi
      obtain ⟨u,hu,rfl⟩ := hi
      apply realize (i.val+u) _ (interpolate p i ⟨hu.1.le,hu.2.le⟩)
      have h : (i.val:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
      exact ⟨by linarith [hu.1,Nat.cast_nonneg (α:=ℝ) i.val],by linarith [hu.2]⟩

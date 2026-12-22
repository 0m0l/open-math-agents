import OMAStatements.S_mo_488957
import Mathlib

/-!
Choose a maximal set disjoint from its image under a permutation. Three
colors then distinguish every moved point from its image. Simultaneously
using these colors for finitely many group elements extracts a common fixed
point from a thick partition cell. Conversely, combine witnesses against
all of the cells into one finite family. An ultrafilter extending the tail
filter on finite families yields the invariant-ultrafilter formulation.
-/
noncomputable section
namespace ThickActions
open OMA.S_mo_488957
section ThickPart
open Set Filter
variable {G X : Type*} [Group G] [MulAction G X]







theorem three {X : Type*} (f : X → X) (hf : Function.Injective f) :
    ∃ c : X → Fin 3, ∀ x, c x = c (f x) → f x = x := by
  classical
  let S := {s : Set X | ∀ x ∈ s, f x ∉ s}
  have chain (C : Set (Set X)) (hs : C ⊆ S) (hc : IsChain (· ⊆ ·) C) :
      ∃ s ∈ S, ∀ t ∈ C, t ⊆ s := by
    refine ⟨sUnion C,?_,fun t ht => subset_sUnion_of_mem ht⟩
    intro x hx hfx
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hx
    obtain ⟨B,hB,hfxB⟩ := mem_sUnion.mp hfx
    rcases hc.total hA hB with ab|ba
    · exact (hs hB x (ab hxA)) hfxB
    · exact (hs hA x hxA) (ba hfxB)
  obtain ⟨B,hB⟩ := zorn_subset S chain
  have ind : ∀ x ∈ B, f x ∉ B := hB.prop
  let c (x : X) : Fin 3 := if x ∈ B then 0 else if f x ∈ B then 1 else 2
  refine ⟨c,fun x he => ?_⟩
  by_contra moved
  by_cases hx : x ∈ B
  · have hh := ind x hx
    by_cases hff : f (f x) ∈ B <;> simp [c,hx,hh,hff] at he
  by_cases hy : f x ∈ B
  · simp [c,hx,hy] at he
  by_cases hz : f (f x) ∈ B
  · simp [c,hx,hy,hz] at he
  have ins : insert (f x) B ∈ S := by
    intro y h hy'
    rcases mem_insert_iff.mp h with rfl|h
    · rcases mem_insert_iff.mp hy' with fixed|mem
      · exact moved (hf fixed)
      · exact hz mem
    · rcases mem_insert_iff.mp hy' with eq|mem
      · exact hx (hf eq ▸ h)
      · exact ind y h mem
  exact hy ((hB.le_of_ge ins (subset_insert _ _)) (mem_insert _ _))

theorem partition_iff (A : Set X) : PartitionThick G A ↔ LocalFixed G A := by
  classical
  constructor
  · intro h F
    choose color sep using fun g : ↥F => three (fun x : X => g.val • x) (MulAction.injective _)
    let d (x : X) (g : ↥F) := color g x
    let eqv := Fintype.equivFin (↥F → Fin 3)
    let c (x : ↥A) := (eqv (d x.val)).castSucc
    obtain ⟨i,hi⟩ := h _ c
    obtain ⟨x,hx⟩ := hi (insert 1 F)
    obtain ⟨ha,hc⟩ : ∃ ha : x ∈ A, c ⟨x,ha⟩ = i := by
      simpa using hx 1 (Finset.mem_insert_self _ _)
    refine ⟨x,ha,fun g hg => ?_⟩
    obtain ⟨hb,hk⟩ := hx g (Finset.mem_insert_of_mem hg)
    have hh := Fin.castSucc_injective _ (hc.trans hk.symm)
    exact sep ⟨g,hg⟩ x (congrFun (eqv.injective hh) ⟨g,hg⟩)
  · intro h r c
    by_contra! hbad
    have single (i : Fin (r+1)) : ∃ F : Finset G, ¬∃ x : X, ∀ g ∈ F,
        g • x ∈ {y | ∃ h : y ∈ A, c ⟨y,h⟩=i} := by
      simpa only [Thick,not_forall] using hbad i
    choose F bad using single
    obtain ⟨x,hx,fixed⟩ := h (Finset.univ.biUnion F)
    let i := c ⟨x,hx⟩
    apply bad i
    refine ⟨x,fun g hg => ?_⟩
    have he := fixed g (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩)
    rw [he]
    exact ⟨hx,rfl⟩
end ThickPart

section UltraPart
open Set Filter
variable {G X : Type*} [Group G] [MulAction G X]



theorem fixed_iff_ultra (A : Set X) : LocalFixed G A ↔ InvariantAt G A := by
  classical
  constructor
  · intro h
    choose p pin fixed using h
    let U := Ultrafilter.of (atTop : Filter (Finset G))
    let u := Ultrafilter.map p U
    refine ⟨u,Ultrafilter.mem_map.mpr (Filter.univ_mem' pin),fun g => ?_⟩
    have ev : (fun x : X => g • x) =ᶠ[(u:Filter X)] id := by
      change {F : Finset G | g • p F = p F} ∈ U
      apply Ultrafilter.of_le atTop
      filter_upwards [eventually_ge_atTop ({g} : Finset G)] with F hF
      exact fixed F g (hF (by simp))
    exact (Filter.map_congr ev).trans Filter.map_id
  · rintro ⟨u,ha,inv⟩ F
    have fix (g : G) : ∀ᶠ x in (u:Filter X), g • x = x := by
      obtain ⟨c,sep⟩ := three (fun x : X => g • x) (MulAction.injective _)
      obtain ⟨i,hi⟩ := u.eventually_exists_iff.mp
        (Eventually.of_forall (fun x : X => (show ∃ i : Fin 3, c x = i from ⟨c x,rfl⟩)))
      have hi' : ∀ᶠ x in (u:Filter X), c (g • x)=i := by
        change {x | c x=i} ∈ Filter.map (g • ·) (u:Filter X)
        rw [inv]
        exact hi
      filter_upwards [hi,hi'] with x hx hx'
      exact sep x (hx.trans hx'.symm)
    have all : ∀ᶠ x in (u:Filter X), ∀ g ∈ F, g • x = x :=
      (eventually_all_finset F).mpr fun g _ => fix g
    have someA : ∀ᶠ x in (u:Filter X), x ∈ A := ha
    exact (someA.and all).exists

end UltraPart

section ExamplesPart
open Set


theorem swapMem (a b : ℕ) : Equiv.swap a b ∈ finiteMoves :=
  ⟨max a b +1,fun n h => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

theorem finitaryTransitive (x y : ℕ) : ∃ g : finiteMoves, g • x = y :=
  ⟨⟨Equiv.swap x y,swapMem _ _⟩,Equiv.swap_apply_left _ _⟩

theorem finitary_iff (A : Set ℕ) : PartitionThick finiteMoves A ↔ A.Infinite := by
  classical
  rw [partition_iff,Set.infinite_iff_exists_gt]
  constructor
  · intro h n
    let f (z : ℕ) : finiteMoves := ⟨Equiv.swap z (z+1),swapMem _ _⟩
    obtain ⟨x,hx,hf⟩ := h ((Finset.range (n+1)).image f)
    refine ⟨x,hx,?_⟩
    by_contra! hle
    have fixed := hf (f x) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    change Equiv.swap x (x+1) x = x at fixed
    rw [Equiv.swap_apply_left] at fixed
    omega
  · intro h F
    have bound (g : ↥F) : ∃ N : ℕ, ∀ n ≥ N, g.val.val n=n := g.val.property
    choose N hn using bound
    obtain ⟨x,hx,hbig⟩ := h (Finset.univ.sup N)
    exact ⟨x,hx,fun g hg => hn ⟨g,hg⟩ x ((Finset.le_sup (f:=N) (Finset.mem_univ ⟨g,hg⟩)).trans hbig.le)⟩

end ExamplesPart

section ExtraPart
open Set Filter
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X]

theorem translates (A : Set X) : Thick G A ↔
    ∀ F : Finset G, (⋂ g ∈ F, g • A).Nonempty := by
  classical
  constructor
  · intro h F
    obtain ⟨x,hx⟩ := h (F.image Inv.inv)
    refine ⟨x,mem_iInter.mpr fun g => mem_iInter.mpr fun hg => ?_⟩
    exact mem_smul_set_iff_inv_smul_mem.mpr (hx _ (Finset.mem_image_of_mem _ hg))
  · intro h F
    obtain ⟨x,hx⟩ := h (F.image Inv.inv)
    refine ⟨x,fun g hg => ?_⟩
    have hu := mem_iInter.mp (mem_iInter.mp hx g⁻¹) (Finset.mem_image_of_mem _ hg)
    simpa only [mem_smul_set_iff_inv_smul_mem,inv_inv] using hu

theorem fg (A : Set X) [Group.FG G] : PartitionThick G A ↔ ∃ x ∈ A, ∀ g : G, g • x=x := by
  classical
  rw [partition_iff]
  constructor
  · intro h
    obtain ⟨S,hs,hfin⟩ := (Group.fg_iff.mp (inferInstance : Group.FG G))
    obtain ⟨x,hx,hfix⟩ := h hfin.toFinset
    refine ⟨x,hx,fun g => ?_⟩
    have hl : Subgroup.closure S ≤ MulAction.stabilizer G x :=
      (Subgroup.closure_le _).mpr (fun k hk => hfix _ (hfin.mem_toFinset.mpr hk))
    exact hl (hs ▸ Subgroup.mem_top g)
  · rintro ⟨x,hx,hh⟩ F
    exact ⟨x,hx,fun g _ => hh g⟩

theorem finite_subset (A : Set X) (hA : A.Finite) :
    PartitionThick G A ↔ ∃ x ∈ A, ∀ g : G, g • x = x := by
  classical
  rw [partition_iff]
  constructor
  · intro h
    by_contra! no
    choose g moved using fun x : ↥A => no x.val x.property
    letI : Fintype A := hA.fintype
    obtain ⟨x,hx,hg⟩ := h (Finset.univ.image g)
    exact moved ⟨x,hx⟩ (hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : ↥A))))
  · rintro ⟨x,hx,hh⟩ F
    exact ⟨x,hx,fun g _ => hh g⟩

end ExtraPart
end ThickActions
end

open OMA.S_mo_488957 ThickActions in
theorem OMA.solution : type_of% @OMA.S_mo_488957.main := by
  refine ⟨?_,finitaryTransitive,finitary_iff⟩
  intro G X _ _ A
  exact ⟨translates A,partition_iff A,(partition_iff A).trans (fixed_iff_ultra A),
    finite_subset A,fun h => @fg G X _ _ A h⟩

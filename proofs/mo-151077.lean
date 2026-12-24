import OMAStatements.S_mo_151077
import Mathlib

/-!
# Short translates suffice in one degree

Take a finite subset of the homogeneous equations generating their
ideal. At a projective point multiply each generator by a power of a
nonvanishing coordinate, reaching any common degree above the cutoff.

In that one degree take the common kernel of restriction to translates
already selected. If any one-letter extension lowers its dimension,
add it. A repeated coset cannot lower dimension. The rank drop pays
for one extra list entry and one extra letter. At termination the kernel
is preserved by all pullbacks by letters, hence vanishes on the whole
orbit. This one list tests every prospective linear space.
-/

namespace OrbitPlanes
open OMA.S_mo_151077 MvPolynomial
noncomputable section
variable {n : ℕ}

lemma cutoff (A : Set (V n)) (zero : 0 ∈ A) :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ U : Set (V n), contained A U ↔ ann d A ≤ ann d U := by
  let E : Set (Poly n) :=
    {p | (∃ m : ℕ, p.IsHomogeneous m) ∧ ∀ x ∈ A, eval x p = 0}
  have fg : (Submodule.span (Poly n) E).FG := IsNoetherian.noetherian _
  obtain ⟨T,sub,sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp fg
  refine ⟨T.sup totalDegree + 1,Nat.succ_pos _,?_⟩
  intro d hd U
  constructor
  · intro u p hp x hx
    by_cases z : x = 0
    · rw [z];exact hp 0 zero
    exact u x hx z d p.val ((mem_homogeneousSubmodule _ _).mp p.property) hp
  intro a x hx ne m p hP van
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  have vanish (q : Poly n) (hq : q ∈ T) : eval x q = 0 := by
    by_cases qz : q = 0
    · rw [qz,map_zero]
    obtain ⟨⟨e,he⟩,hv⟩ := sub hq
    have bound : e ≤ d := by
      have w := Finset.le_sup (f:=totalDegree) hq
      rw [he.totalDegree qz] at w
      omega
    let f : Form n d := ⟨q * X i ^ (d-e),(mem_homogeneousSubmodule _ _).mpr
      (by simpa [Nat.add_sub_of_le bound] using he.mul (isHomogeneous_X_pow (R:=ℂ) i (d-e)))⟩
    have u : f ∈ ann d A := by
      intro y hy
      change eval y (q * X i ^ (d-e)) = 0
      rw [map_mul,hv y hy,zero_mul]
    have test : eval x (q * X i ^ (d-e)) = 0 := a u x hx
    rw [map_mul,map_pow,eval_X] at test
    exact (mul_eq_zero.mp test).resolve_right (pow_ne_zero _ hi)
  have h : Ideal.span E ≤ RingHom.ker (eval x) := by
    change Ideal.span E = Ideal.span (T : Set (Poly n)) at sp
    rw [sp]
    exact Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (vanish q hq)
  exact RingHom.mem_ker.mp (h (Ideal.subset_span (show p ∈ E from ⟨⟨m,hP⟩,van⟩)))

end
end OrbitPlanes

namespace OrbitPlanes
open OMA.S_mo_151077 MvPolynomial
noncomputable section
variable {n d : ℕ} {G : Subgroup (GroupV n)}

lemma pull (a : G) (f : Form n d) :
    ∃ p : Form n d, ∀ x, eval x p.val = eval (a.val x) f.val := by
  let M := LinearMap.toMatrix' a.val.toLinearMap
  let y : Fin n → Poly n := fun i => ∑ j, C (M i j) * X j
  have h : ∀ i, (y i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  have u := ((mem_homogeneousSubmodule _ _).mp f.property).aeval y h
  rw [one_mul] at u
  refine ⟨⟨aeval y f.val,(mem_homogeneousSubmodule _ _).mpr u⟩,?_⟩
  intro x
  have e : (aeval x).comp (aeval y) = aeval (a.val x) := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,y,map_sum,map_mul,aeval_C,Algebra.algebraMap_self_apply]
    exact congrFun (LinearMap.toMatrix'_mulVec a.val.toLinearMap x) i
  have z := DFunLike.congr_fun e f.val
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using z

lemma all_moves {S : Set G} {L : Submodule ℂ (V n)} {F : Finset G}
    (gen : ∀ g, ∃ m, word S g m) (one : 1 ∈ F) (h : finished L S d F) :
    ann d (sweep L (F:Set G)) = ann d (sweep L (Set.univ : Set G)) := by
  have red (w : List G) (ok : ∀ a ∈ w, a ∈ S) :
      ann d (sweep L (F:Set G)) ≤ ann d (plane L w.prod) := by
    induction w with
    | nil =>
      rw [List.prod_nil]
      exact fun _ hp x hx => hp x ⟨1,one,hx⟩
    | cons a w ih =>
      rw [List.prod_cons]
      intro f hf y hy
      obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨p,e⟩ := pull a f
      have u : p ∈ ann d (sweep L (F:Set G)) := by
        rintro _ ⟨g,hg,z,hz,rfl⟩
        rw [e]
        exact h a (ok a List.mem_cons_self) g hg hf _ ⟨z,hz,rfl⟩
      have v := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) u _ ⟨x,hx,rfl⟩
      rw [e] at v
      exact v
  apply le_antisymm
  · rintro f hf y ⟨g,_,u⟩
    obtain ⟨m,w,a,rfl,_⟩ := gen g
    exact red w a hf y u
  · rintro f hf y ⟨g,_,u⟩
    exact hf y ⟨g,Set.mem_univ _,u⟩

end
end OrbitPlanes

namespace OrbitPlanes
open OMA.S_mo_151077 MvPolynomial Module
noncomputable section
variable {n d : ℕ} {G : Subgroup (GroupV n)}

lemma at_one (L : Submodule ℂ (V n)) :
    sweep L ({1} : Set G) = (L : Set (V n)) := by
  ext y
  constructor
  · rintro ⟨g,rfl,x,hx,rfl⟩
    exact hx
  · exact fun h => ⟨1,rfl,y,h,rfl⟩

lemma limit (L : Submodule ℂ (V n)) (S : Set G) (d : ℕ) :
    ∃ F : Finset G, 1 ∈ F ∧ finished L S d F ∧
      (∀ g ∈ F, ∀ h ∈ F, plane L g = plane L h → g = h) ∧
      (∀ g ∈ F, word S g (cost L d)) ∧
      F.card + finrank ℂ (ann d (sweep L (F:Set G))) ≤ cost L d + 1 := by
  classical
  let _ : Module.Finite ℂ (Form n d) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let space := fun F : Finset G => ann d (sweep L (F:Set G))
  let ok (k : ℕ) := ∃ F : Finset G, F.card = k ∧ 1 ∈ F ∧
    (∀ g ∈ F, ∀ h ∈ F, plane L g = plane L h → g = h) ∧
    (∀ g ∈ F, word S g (k-1)) ∧ k + finrank ℂ (space F) ≤ cost L d + 1
  have start : ok 1 := by
    refine ⟨{1},Finset.card_singleton _,Finset.mem_singleton_self _,?_,?_,?_⟩
    · simp
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact ⟨[],by simp,rfl,by simp⟩
    · unfold space cost
      rw [Finset.coe_singleton,at_one,Nat.add_comm]
  let k := Nat.findGreatest ok (cost L d+1)
  have witness : ok k := Nat.findGreatest_spec (Nat.le_add_left _ _) start
  obtain ⟨F,c,one,dist,w,b⟩ := witness
  refine ⟨F,one,?_,dist,?_,by rw [c];exact b⟩
  · intro a ha g hg
    change space F ≤ _
    by_contra bad
    let z := a*g
    have different (h : G) (hh : h ∈ F) (e : plane L z = plane L h) : False := by
      apply bad
      change space F ≤ ann d (plane L z)
      rw [e]
      exact fun _ hp x hx => hp x ⟨h,hh,hx⟩
    have notin : z ∉ F := fun hz => different z hz rfl
    have less : space (insert z F) < space F := by
      refine lt_of_le_not_ge ?_ ?_
      · rintro p hp y ⟨h,hh,e⟩
        exact hp y ⟨h,Finset.mem_insert_of_mem hh,e⟩
      · intro h
        apply bad
        exact fun _ hp y hy => h hp y ⟨z,Finset.mem_insert_self _ _,hy⟩
    have drop := Submodule.finrank_lt_finrank_of_lt less
    have next : ok (k+1) := by
      refine ⟨insert z F,by rw [Finset.card_insert_of_notMem notin,c],
        Finset.mem_insert_of_mem one,?_,?_,by omega⟩
      · intro x hx y hy e
        rcases Finset.mem_insert.mp hx with rfl|xx <;> rcases Finset.mem_insert.mp hy with rfl|yy
        · rfl
        · exact (different _ yy e).elim
        · exact (different _ xx e.symm).elim
        · exact dist _ xx _ yy e
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|xx
        · obtain ⟨l,sl,pl,len⟩ := w g hg
          have kp := Finset.card_pos.mpr (show F.Nonempty from ⟨g,hg⟩)
          refine ⟨a::l,?_,by rw [List.prod_cons,pl],by rw [List.length_cons];omega⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · exact ha
          exact sl _ hu
        obtain ⟨l,sl,pl,len⟩ := w x xx
        exact ⟨l,sl,pl,by omega⟩
    have gt : k+1 ≤ k := Nat.le_findGreatest (by omega : k+1 ≤ cost L d+1) next
    omega
  · intro x hx
    obtain ⟨l,sl,pl,len⟩ := w x hx
    exact ⟨l,sl,pl,by omega⟩

end
end OrbitPlanes

open OMA.S_mo_151077 OrbitPlanes

theorem OMA.solution : type_of% @OMA.S_mo_151077.main := by
  intro n G L
  have z : 0 ∈ sweep L (Set.univ : Set G) :=
    ⟨1,Set.mem_univ _,0,L.zero_mem,rfl⟩
  obtain ⟨D,hD,c⟩ := cutoff _ z
  refine ⟨D,hD,?_⟩
  intro d hd S gen
  refine ⟨OrbitPlanes.limit L S d,?_⟩
  intro F one h U
  rw [all_moves gen one h]
  exact c d hd _

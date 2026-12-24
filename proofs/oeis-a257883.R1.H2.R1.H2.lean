import OMAReductions.R_oeis_a257883_R1_H2_R1

-- Credit: @ihor-sokoliuk
namespace KimberlingWindow
open OMA.S_oeis_a257883 OMA.R_oeis_a257883_R1_H2_R1 Finset
open scoped Classical

/-- A density violation forces the negative step by one past the last
sampling time. No knowledge about the infinite tail is required. -/
theorem window_bound_through {a d r L M : ℤ} {T : ℕ} {F : Finset ℕ} (hne : F.Nonempty)
    (absent : ∀ n ≤ T, y a d n ≠ -r) (before : ∀ i ∈ F, i < T)
    (H : ∀ i ∈ F, 0 < x a d i-r ∧ x a d i-r ≤ M ∧
      (∀ j ≤ i, x a d j ≠ x a d i-r) ∧
      ∀ t : ℤ, 0 < t → t ≤ L → ∃ j ≤ i, x a d j=t) :
    3*(F.card : ℤ)+1 ≤ 2*(M-L) := by
  let u (i : ℕ) := x a d (i+1)-L
  let v (i : ℕ) := x a d i-r-x a d (i+1)
  let w (i : ℕ) := M-(x a d i-r)+1
  have iu : Function.Injective u := by
    intro i j h
    change x a d (i+1)-L=x a d (j+1)-L at h
    have := injective_terms a d (show x a d (i+1)=x a d (j+1) by omega)
    omega
  have iv : Function.Injective v := by
    intro i j h
    change x a d i-r-x a d (i+1)=x a d j-r-x a d (j+1) at h
    rw [next_eq a d i,next_eq a d j] at h
    have := injective_steps a d (show y a d (i+1)=y a d (j+1) by omega)
    omega
  have iw : Function.Injective w := by
    intro i j h
    change M-(x a d i-r)+1=M-(x a d j-r)+1 at h
    exact injective_terms a d (by omega)
  have allpos (i) (hi : i ∈ F) : 0<u i ∧ 0<v i ∧ 0<w i := by
    obtain ⟨p,bd,fresh,filled⟩ := H i hi
    have less := overshoot (fun j hj => absent j (by have := before i hi; omega)) p fresh
    have pnext := (next_spec a d i).1
    have big : L < x a d (i+1) := by
      by_contra! low
      obtain ⟨j,hj,h⟩ := filled _ pnext low
      have := injective_terms a d h
      omega
    dsimp [u,v,w]; omega
  have eq (i) (_ : i∈F) : u i+v i+w i=M-L+1 := by dsimp [u,v,w]; ring
  have := three_coordinates hne u v w iu iv iw allpos eq
  omega

theorem window_bound : H2 := by
  intro a d r _ _ _ absent F L M hne H
  apply window_bound_through (T := F.sup id + 1) hne (fun j _ => absent j) _ H
  intro i hi
  have := Finset.le_sup (f := id) hi
  change i ≤ F.sup id at this
  omega

private theorem certify_next {a d v h : ℤ} {A D : List ℤ} {n : ℕ}
    (hs : state a d n=(v::A,D))
    (ok : -v<h ∧ h∉D ∧ v+h∉v::A)
    (blocks : ∀ j : ↥(Finset.Ioo (-v) h), j.val∈D ∨ v+j.val∈v::A) :
    state a d (n+1)=((v+h)::v::A,h::D) := by
  have least := least_step (v::A) D
  have eq : step (v::A) D=h := by
    apply le_antisymm (least.2 ok)
    by_contra! lt
    obtain ⟨hp,hd,ha⟩ := least.1
    exact (blocks ⟨_,mem_Ioo.mpr ⟨hp,lt⟩⟩).elim hd ha
  simp [state,hs,eq]

/-- In the standard seed, times 7 and 9 suffice to force −3 by time 10.
At time 7 the lower target 7 is above the least unvisited value 6; at
time 9 the target 8 is above the least unvisited value 7. -/
theorem example_neg_three : ∃ n ≤ 10, y 0 0 n = -3 := by
  have s0 : state 0 0 0=([0],[0]) := rfl
  have s1 : state 0 0 1=([1,0],[1,0]) :=
    certify_next (h := 1) s0 (by decide) (by decide)
  have s2 : state 0 0 2=([3,1,0],[2,1,0]) :=
    certify_next (h := 2) s1 (by decide) (by decide)
  have s3 : state 0 0 3=([2,3,1,0],[-1,2,1,0]) :=
    by convert certify_next (h := -1) s2 (by decide) (by decide) using 1; norm_num
  have s4 : state 0 0 4=([5,2,3,1,0],[3,-1,2,1,0]) :=
    certify_next (h := 3) s3 (by decide) (by decide)
  have s5 : state 0 0 5=([9,5,2,3,1,0],[4,3,-1,2,1,0]) :=
    certify_next (h := 4) s4 (by decide) (by decide)
  have s6 : state 0 0 6=([4,9,5,2,3,1,0],[-5,4,3,-1,2,1,0]) :=
    by convert certify_next (h := -5) s5 (by decide) (by decide) using 1; norm_num
  have s7 : state 0 0 7=([10,4,9,5,2,3,1,0],[6,-5,4,3,-1,2,1,0]) :=
    certify_next (h := 6) s6 (by decide) (by decide)
  have s8 : state 0 0 8=([6,10,4,9,5,2,3,1,0],[-4,6,-5,4,3,-1,2,1,0]) :=
    by convert certify_next (h := -4) s7 (by decide) (by decide) using 1; norm_num
  have s9 : state 0 0 9=([11,6,10,4,9,5,2,3,1,0],[5,-4,6,-5,4,3,-1,2,1,0]) :=
    certify_next (h := 5) s8 (by decide) (by decide)

  by_contra! absent
  let F : Finset ℕ := {7,9}
  have window (i : ℕ) (hi : i∈F) :
      0 < x 0 0 i-3 ∧ x 0 0 i-3 ≤ 8 ∧
      (∀ j ≤ i, x 0 0 j ≠ x 0 0 i-3) ∧
      ∀ t : ℤ, 0 < t → t ≤ 5 → ∃ j ≤ i, x 0 0 j=t := by
    have exact_window : 0 < x 0 0 i-3 ∧ x 0 0 i-3 ≤ 8 ∧
        x 0 0 i-3 ∉ (state 0 0 i).1 ∧
        ∀ t : ↥(Icc (1 : ℤ) 5), t.val ∈ (state 0 0 i).1 := by
      rcases (by simpa [F] using hi : i=7 ∨ i=9) with rfl|rfl
      · simp only [x,s7]; decide
      · simp only [x,s9]; decide
    obtain ⟨pos,bd,fresh,filled⟩ := exact_window
    exact ⟨pos,bd,fun j hj eq => fresh ((history 0 0 i _).1.mpr ⟨j,hj,eq⟩),
      fun t ht h => (history 0 0 i t).1.mp (filled ⟨t,mem_Icc.mpr ⟨ht,h⟩⟩)⟩
  have now := window_bound_through (F := F) (T := 10) (by decide) absent
    (by intro i hi; rcases (by simpa [F] using hi : i=7 ∨ i=9) with rfl|rfl <;> decide) window
  norm_num [F] at now

end KimberlingWindow

theorem OMA.solution : OMA.R_oeis_a257883_R1_H2_R1.H2 := KimberlingWindow.window_bound

import OMAStatements.S_mo_475304
import Mathlib

-- Problem: mo-475304
-- Upstream: https://mathoverflow.net/questions/475304
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_475304
open OMA.S_mo_475304 Set
open scoped InnerProductSpace
variable {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Group G] {U : G →* (H ≃ₗᵢ[ℂ] H)} {e : I → ℝ → G}
  {A : H →L[ℂ] H} {x : H}

lemma stable (hx : x ∈ core U e) (g : G) : U g x ∈ core U e := by
  obtain ⟨S,h,m,d⟩ := hx
  exact ⟨S,m x h g,m,d⟩

lemma diff (hx : x ∈ core U e) (i : I) :
    HasDerivAt (orbit U e i x) (gen U e i x) 0 ∧ gen U e i x ∈ core U e := by
  obtain ⟨S,h,m,d⟩ := hx
  exact ⟨(d x h i).1.hasDerivAt, S,(d x h i).2,m,d⟩

lemma intertwine (ha : A ∈ groupComm U) (hx : x ∈ core U e) (i : I) :
    HasDerivAt (orbit U e i (A x)) (A (gen U e i x)) 0 := by
  have he : orbit U e i (A x) = (A.restrictScalars ℝ) ∘ orbit U e i x :=
    funext fun t => (ha (e i t) x).symm
  rw [he]
  exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (diff hx i).1

lemma mapped (ha : A ∈ groupComm U) (hx : x ∈ core U e) : A x ∈ core U e := by
  refine ⟨A '' core U e, ⟨x,hx,rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩ g
    exact ⟨_,stable hy g,ha g y⟩
  · rintro _ ⟨y,hy,rfl⟩ i
    exact ⟨(intertwine ha hy i).differentiableAt, _, (diff hy i).2,
      (intertwine ha hy i).deriv.symm⟩

lemma words (ha : A ∈ groupComm U) (hx : x ∈ core U e) (l : List I) :
    word U e l (A x) = A (word U e l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : gen U e i (A x) = A (gen U e i x) := (intertwine ha hx i).deriv
    rw [word, word, h, ih (diff hx i).2]

lemma keep (ha : A ∈ groupComm U) (p : Expr I) {S : Set (H × H)}
    (hs : S = graph U e p ∨ S = closure (graph U e p)) : preserves A S := by
  have h : preserves A (graph U e p) := by
    rintro ⟨x,y⟩ ⟨hx,he⟩
    change eval U e p x = y at he
    subst y
    refine ⟨mapped ha hx, ?_⟩
    change eval U e p (A x) = A (eval U e p x)
    clear hs
    change x ∈ core U e at hx
    induction p with
    | nil => simp [eval]
    | cons a p ih =>
      obtain ⟨c,l⟩ := a
      simp only [eval, words ha hx, ih, map_add, map_smul]
  rcases hs with rfl | rfl
  · exact h
  · exact MapsTo.closure h (by fun_prop)

open ContinuousLinearMap in
lemma reverseDir [CompleteSpace H] (ha : A ∈ groupComm U)
    (T : Expr I → Set (H × H))
    (ht : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p)) :
    A ∈ derivedComm T := by
  have hb : adjoint A ∈ groupComm U := by
    intro g x
    apply ext_inner_right ℂ
    intro y
    obtain ⟨z,rfl⟩ := (U g).surjective y
    rw [adjoint_inner_left, ha g z, (U g).inner_map_map, (U g).inner_map_map,
      adjoint_inner_left]
  intro p
  refine ⟨keep ha p (ht p), ?_⟩
  intro z hz x y hxy
  change ⟪x,A z.2⟫_ℂ = ⟪y,A z.1⟫_ℂ
  rw [← adjoint_inner_left, ← adjoint_inner_left A z.1]
  exact hz _ _ (keep hb p (ht p) hxy)

lemma shifted (hm : ∀ i s t, e i (s+t) = e i s * e i t)
    (hx : x ∈ core U e) (i : I) (t : ℝ) :
    HasDerivAt (orbit U e i x) (gen U e i (orbit U e i x t)) t := by
  have h := (diff (stable hx (e i t)) i).1
  rw [← sub_self t, sub_eq_add_neg] at h
  have k := h.comp_add_const t (-t)
  have he : (fun s => orbit U e i (U (e i t) x) (s + -t)) = orbit U e i x := by
    funext s
    unfold orbit
    conv => rhs; rw [← neg_add_cancel_right s t]
    rw [hm i (s + -t) t, map_mul]
    rfl
  rw [he] at k
  exact k

lemma weak (h0 : ∀ i, e i 0 = 1) (i : I) (hx : x ∈ core U e) {y : H} (hy : y ∈ core U e)
    (T : Expr I → Set (H × H))
    (ht : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p))
    (ha : A ∈ derivedComm T) :
    ⟪A x,gen U e i y⟫_ℂ + ⟪A (gen U e i x),y⟫_ℂ = 0 := by
  let p : Expr I := [(1,[i])]
  have hp (w : H) : eval U e p w = gen U e i w := by simp [p, eval, word]
  let S : Set (H × H) := {z | ⟪z.1,gen U e i y⟫_ℂ + ⟪z.2,y⟫_ℂ = 0}
  have sub : graph U e p ⊆ S := by
    rintro ⟨w,v⟩ ⟨hw,hv⟩
    change eval U e p w = v at hv
    rw [hp] at hv
    subst v
    have d := (diff hw i).1.inner ℂ (diff hy i).1
    have c : (fun t => ⟪orbit U e i w t,orbit U e i y t⟫_ℂ) =
        fun _ => ⟪w,y⟫_ℂ := funext fun t => (U (e i t)).inner_map_map w y
    rw [c] at d
    have eq := d.unique (hasDerivAt_const (0 : ℝ) ⟪w,y⟫_ℂ)
    simpa [S,orbit, h0] using eq
  have h : (x,gen U e i x) ∈ graph U e p := ⟨hx,hp x⟩
  have k := (ha p).1
  rcases ht p with ht' | ht' <;> rw [ht'] at k
  · exact sub (k h)
  · have cl : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    exact closure_minimal sub cl (k (subset_closure h))

lemma forwardDir (h0 : ∀ i, e i 0 = 1)
    (hm : ∀ i s t, e i (s+t) = e i s * e i t)
    (hg : ∀ g, ∃ l : List (I × ℝ), (l.map (fun z => e z.1 z.2)).prod = g)
    (hd : Dense (core U e)) (T : Expr I → Set (H × H))
    (ht : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p))
    (ha : A ∈ derivedComm T) : A ∈ groupComm U := by
  have oneParam (i : I) (t : ℝ) (x : H) :
      A (U (e i t) x) = U (e i t) (A x) := by
    suffices h : (fun w => A (U (e i t) w)) = fun w => U (e i t) (A w) from congrFun h x
    apply Continuous.ext_on hd (by fun_prop) (by fun_prop)
    intro w hw
    apply ext_inner_right ℂ
    intro v
    obtain ⟨z,rfl⟩ := (U (e i t)).surjective v
    suffices h : (fun y => ⟪A (U (e i t) w),U (e i t) y⟫_ℂ) =
        fun y => ⟪U (e i t) (A w),U (e i t) y⟫_ℂ from congrFun h z
    apply Continuous.ext_on hd (by fun_prop) (by fun_prop)
    intro y hy
    let f := fun s => ⟪A (orbit U e i w s),orbit U e i y s⟫_ℂ
    have d (s : ℝ) : HasDerivAt f 0 s := by
      have k := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (shifted hm hw i s)
      have q := weak h0 i (stable hw (e i s)) (stable hy (e i s)) T ht ha
      rw [← q]
      exact k.inner ℂ (shifted hm hy i s)
    have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simpa [f,orbit,h0] using c
  intro g x
  obtain ⟨l,rfl⟩ := hg g
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact (oneParam a.1 a.2 _).trans (congrArg (U (e a.1 a.2)) ih)

end OMA.Aux_mo_475304

open OMA.Aux_mo_475304 in
theorem OMA.solution : type_of% @OMA.S_mo_475304.main := by
  intro H G I _ _ _ _ U e h0 hm hg hd T ht
  have h := Set.Subset.antisymm
    (fun _ ha => forwardDir h0 hm hg hd T ht ha)
    (fun _ ha => reverseDir ha T ht)
  exact ⟨h, congrArg OMA.S_mo_475304.comm h⟩

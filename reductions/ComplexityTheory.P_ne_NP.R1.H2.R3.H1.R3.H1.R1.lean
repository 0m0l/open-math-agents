import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1
-- Credit: @rara-error

/-!
A sampler from worst-case inversion hardness alone. The first seed bit
chooses a completion. The rest splits into a preimage and a tag. Both
valid completions reveal the same indexed bit of the preimage. A selector
therefore inverts the original map using one query per bit. The tag is
unrestricted for sampling, even at odd lengths. Only the inverter uses
canonical tags. H2 and H3 isolate the two machine constructions.
Related approach with a given hard predicate: PR 281519 by @zxcipo753.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1
open ComplexityTheory
open scoped BigOperators

/-- No single polynomial-time machine inverts this permutation everywhere. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ (∀ x, (f x).length = x.length) ∧
    Function.Injective f ∧ ∀ I : List Bool → List Bool, IsPolyTime I → ¬ Function.LeftInverse I f

/-- Machine closure for the indexed sampler. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun s : List Bool =>
      let x := s.tail.take (s.tail.length / 2)
      let t := s.tail.drop (s.tail.length / 2)
      (f x ++ t) ++ [(x[t.count true]?).getD false, s.headD false] |>.take (s.length + 1))

/-- Assemble a string by evaluating the selector at unary position tags. -/
def H3 : Prop :=
  ∀ D : List Bool → List Bool, IsPolyTime D →
    IsPolyTime (fun y : List Bool => List.ofFn fun i : Fin y.length =>
      (D (y ++ (List.replicate i.val true ++ List.replicate (y.length-i.val) false))).headD false)

lemma uniform (m : ℕ) (g : List Bool → List Bool) (len : ∀ s, (g s).length = s.length)
    (inj : Function.Injective g) (T : List Bool → ℚ) :
    (𝔼 s : Fin m → Bool, T (g (List.ofFn s))) = 𝔼 y : Fin m → Bool, T (List.ofFn y) := by
  have points (s : Fin m → Bool) : ∃ y : Fin m → Bool, List.ofFn y = g (List.ofFn s) := by
    have aux (w : List Bool) (h : w.length = m) : ∃ y : Fin m → Bool, List.ofFn y = w := by
      subst m
      exact ⟨w.get,List.ofFn_get w⟩
    exact aux _ (by simp [len])
  choose p hp using points
  have hi : Function.Injective p := by
    intro x y h
    exact List.ofFn_injective (inj ((hp x).symm.trans ((congrArg List.ofFn h).trans (hp y))))
  exact Fintype.expect_bijective p (Finite.injective_iff_bijective.mp hi) _ _ (fun s => by rw [hp])

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3.H1 := by
  rintro ⟨f,ft,len,inj,hard⟩ sample assemble
  let front := fun s : List Bool => s.take (s.length / 2)
  let tag := fun s : List Bool => s.drop (s.length / 2)
  let g := fun s => f (front s) ++ tag s
  let bit := fun s => ((front s)[(tag s).count true]?).getD false
  have split (x t : List Bool) (h : (x.length+t.length)/2 = x.length) :
      front (x++t) = x ∧ tag (x++t) = t := by simp [front,tag,h]
  have gl (s) : (g s).length = s.length := by
    simp only [g,List.length_append,len,front,tag,List.length_take,List.length_drop]
    omega
  have pair (s) : front (g s) = f (front s) ∧ tag (g s) = tag s := by
    apply split
    rw [len]
    simp only [front,tag,List.length_take,List.length_drop]
    omega
  have gi : Function.Injective g := by
    intro x y h
    have a := inj ((pair x).1.symm.trans ((congrArg front h).trans (pair y).1))
    have b := (pair x).2.symm.trans ((congrArg tag h).trans (pair y).2)
    have join (s) : front s ++ tag s = s := List.take_append_drop _ _
    exact (join x).symm.trans ((congrArg₂ List.append a b).trans (join y))
  let read := fun y => bit (Function.invFun g y)
  have readback (s) : read (g s) = bit s := congrArg bit (Function.leftInverse_invFun gi s)
  let G := fun s : List Bool => (g s.tail ++ [bit s.tail,s.headD false]).take (s.length+1)
  have cons (a : Bool) (s : List Bool) : G (a::s) = g s ++ [bit s,a] := by
    simp only [G,List.tail_cons,List.headD_cons,List.length_cons]
    apply List.take_of_length_le
    simp [gl]
  refine ⟨G,fun y => (read y,true),fun y => (read y,false),sample f ft,?_,by simp,?_,?_⟩
  · rintro (_|⟨a,s⟩)
    · simp [G,gl]
    · rw [cons]; simp [gl]
  · intro m F
    rw [OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.split_coin m (fun s => F (G s))]
    let T := fun y : List Bool =>
      (F (y ++ [read y,true]) + F (y ++ [read y,false])) / 2
    simpa only [T,cons,readback] using uniform m g gl gi T
  · intro D hd
    by_contra! ok
    have head (s) : (D (g s)).headD false = bit s := by
      by_cases h : D (g s) = [read (g s),true]
      · rw [h]; exact readback s
      · rw [ok (g s) h]; exact readback s
    apply hard _ (assemble D hd)
    intro x
    simp only [len]
    conv => rhs; rw [← List.ofFn_get x]
    apply congrArg List.ofFn
    funext i
    let t := List.replicate i.val true ++ List.replicate (x.length-i.val) false
    have l : t.length = x.length := by simp [t]
    obtain ⟨a,b⟩ := split x t (by rw [l]; omega)
    have e := head (x++t)
    simp only [g,bit,a,b] at e
    have ct : t.count true = i.val := by simp [t,List.count_replicate]
    change (D (f x ++ t)).headD false = x.get i
    rw [e,ct,List.getElem?_eq_getElem i.isLt]
    rfl

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1

import Mathlib.Init

/-!
Mirror quintic example. On a maximal cone of the polar simplex the
four rays are 5 eᵢ - (1,1,1,1). Thus a regular toric monomial has
nonnegative exponents pairing its character with those rays. We compute
the semigroup, including unique reduced normal forms: the four fifth
powers and their product of first powers t generate, with t⁵=abcd the
only relation. The anticanonical equation in the chart y₀=1 is
1+a+b+c+d+φt=0. The second part computes its actual singular locus
by the complete-intersection Jacobian test in homogeneous coordinates
(y₀,y₁,y₂,y₃,y₄,t). A nonzero coordinate can always be normalized to
y₀=1 by permutation. The gradient of y₀⋯y₄−t⁵ is proportional to that
of the linear equation exactly when two y coordinates vanish. This gives
the ten lines cut by t=yᵢ=yⱼ=0, with their triple intersections.
-/
namespace OMA.S_mo_184648

def onCone (a b c d : Nat) : Prop :=
  ∃ i j k l : Int, let s := i+j+k+l
                  (a:Int) = 5*i-s ∧ (b:Int) = 5*j-s ∧
                  (c:Int) = 5*k-s ∧ (d:Int) = 5*l-s

def normal (a b c d r i j k l : Nat) : Prop :=
  r < 5 ∧ a = 5*i+r ∧ b = 5*j+r ∧ c = 5*k+r ∧ d = 5*l+r

def twoZero {K : Type} [Lean.Grind.CommRing K] (a b c d : K) : Prop :=
  (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (a=0 ∧ d=0) ∨
  (b=0 ∧ c=0) ∨ (b=0 ∧ d=0) ∨ (c=0 ∧ d=0)

theorem main :
    (∀ a b c d : Nat, onCone a b c d ↔
      ∃ r i j k l, normal a b c d r i j k l ∧
        ∀ r' i' j' k' l', normal a b c d r' i' j' k' l' →
          r'=r ∧ i'=i ∧ j'=j ∧ k'=k ∧ l'=l) ∧
    (∀ {K : Type} [Lean.Grind.CommRing K],
      (∀ x y : K, x*y=0 ↔ x=0 ∨ y=0) →
      (∀ x y z : K, z ≠ 0 → x*z=y*z → x=y) →
      ∀ φ a b c d t : K, φ^5 ≠ (-5:K)^5 →
      1+a+b+c+d+φ*t=0 → t^5=a*b*c*d →
      ((∃ w : K, a*b*c*d=w ∧ b*c*d=w ∧ a*c*d=w ∧ a*b*d=w ∧ a*b*c=w ∧
          -(5*t^4)=φ*w) ↔ t=0 ∧ twoZero a b c d)) := by
  sorry
end OMA.S_mo_184648

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Posterior means for two latent categorical strategies

Source: DirichletPoker, https://mathoverflow.net/questions/176580 (20 July 2014).
Credit: @DanielSiwecki (AI-assisted).

The question's likelihood corresponds to fixed independent strategy
vectors X,Y, with a new unobserved binary state in each observation.
With independent Dirichlet priors of positive parameters a,b (the
uniform priors in the displayed kernel have all parameters one),
expand each likelihood factor by the binomial theorem. An allocation
u_i between 0 and c_i counts observations of category i from the first
state. Its coefficient is the product of binomial coefficients and
powers of p and 1-p. Its integrated weight is this coefficient times
the Dirichlet monomial moments of u and c-u. The normalized weights
sum to one. Conditional on an allocation the two posterior means are
(a_i+u_i)/(sum a+sum u) and (b_i+c_i-u_i)/(sum b+sum(c-u)).
The finite mixture yields the exact posterior normalizer and means.
We specify Dirichlet laws by their simplex support and standard
monomial moment identity, expressed using rising factorials so no
special function implementation is needed. The result includes the
endpoints p=0 and p=1 and makes no efficiency claim for large counts.
This is a statement formalisation, not a verified proof.
-/

namespace OMA.S_mo_176580

open MeasureTheory

abbrev Vec (n : Nat) := Fin n -> Real
abbrev Count (n : Nat) := Fin n -> Nat

noncomputable def rise (a : Real) (k : Nat) : Real :=
  (Finset.range k).prod (fun j => a + (j : Real))

noncomputable def mom (n : Nat) (a : Vec n) (u : Count n) : Real :=
  (Finset.univ.prod (fun i : Fin n => rise (a i) (u i))) /
    rise (Finset.univ.sum a) (Finset.univ.sum u)

def dirLaw (n : Nat) (a : Vec n) (mu : Measure (Vec n)) : Prop :=
  IsProbabilityMeasure mu /\
  mu (fun x => (forall i, 0 <= x i) /\ Finset.univ.sum x = 1) = 1 /\
  forall u : Count n, integral mu (fun x => Finset.univ.prod (fun i : Fin n => (x i)^(u i))) = mom n a u

abbrev Allocation (n : Nat) (c : Count n) := (i : Fin n) -> Fin (c i+1)

def first (n : Nat) (c : Count n) (u : Allocation n c) : Count n := fun i => (u i).val

def second (n : Nat) (c : Count n) (u : Allocation n c) : Count n := fun i => c i - (u i).val

noncomputable def weight (n : Nat) (a b : Vec n) (c : Count n) (p : Real)
    (u : Allocation n c) : Real :=
  (Finset.univ.prod (fun i : Fin n => ((c i).choose (u i).val : Real) *
    p^((u i).val) * (1-p)^(c i-(u i).val))) *
    mom n a (first n c u) * mom n b (second n c u)

noncomputable def zsum (n : Nat) (a b : Vec n) (c : Count n) (p : Real) : Real :=
  Finset.univ.sum (weight n a b c p)

noncomputable def likelihood (n : Nat) (c : Count n) (p : Real) (x y : Vec n) : Real :=
  Finset.univ.prod (fun i : Fin n => (p*x i+(1-p)*y i)^(c i))

theorem main : forall (n : Nat) (a b : Vec n) (c : Count n) (p : Real)
    (mu nu : Measure (Vec n)), 0 < n -> (forall i, 0 < a i /\ 0 < b i) ->
    0 <= p -> p <= 1 -> dirLaw n a mu -> dirLaw n b nu ->
    let L := fun xy : Vec n × Vec n => likelihood n c p xy.1 xy.2
    let Z := integral (mu.prod nu) L
    0 < Z /\ Z = zsum n a b c p /\
    (forall i : Fin n,
      integral (mu.prod nu) (fun xy => xy.1 i * L xy) / Z =
        (Finset.univ.sum (fun u : Allocation n c => weight n a b c p u *
          ((a i + ((u i).val : Real)) / (Finset.univ.sum a + (Finset.univ.sum (fun j : Fin n => (first n c u j : Real))))))) / Z /\
      integral (mu.prod nu) (fun xy => xy.2 i * L xy) / Z =
        (Finset.univ.sum (fun u : Allocation n c => weight n a b c p u *
          ((b i + (second n c u i : Real)) / (Finset.univ.sum b + (Finset.univ.sum (fun j : Fin n => (second n c u j : Real))))))) / Z) := by
  sorry

end OMA.S_mo_176580
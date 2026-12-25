import OMAReductions.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1

-- Credit: @billylubanski
-- Pudlak, Incompleteness in the finite domain, Proposition 5.3.
-- A decoder bit on all solutions of a total search query gives a disjoint
-- pair. The machine-level requirements are separated from this argument.
namespace OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1_H2_R1
open ComplexityTheory PudlakFiniteDomain

-- DisjCoNP, expanding the definitions of disjointness and pair reduction.
def H1 : Prop :=
  ¬ ∃ A B : DecisionProblem, A ∈ coNP ∧ B ∈ coNP ∧
    (∀ x, ¬ (A x = true ∧ B x = true)) ∧
    ∀ C D : DecisionProblem, C ∈ coNP → D ∈ coNP →
      (∀ x, ¬ (C x = true ∧ D x = true)) →
      ∃ e : List Bool → List Bool, IsPolyTime e ∧
        (∀ x, C x = true → A (e x) = true) ∧
        (∀ x, D x = true → B (e x) = true)

-- Compile a query and a bounded decoder circuit into a single word.
-- Only the first output bit on witnesses of admissible length is needed.
def H2 : Prop :=
  ∀ p : Polynomial ℕ, ∃ (q : List Bool → List Bool) (V : List Bool × List Bool → Bool),
    IsPolyTime q ∧ IsPolyTime V ∧ (∀ z, (q z).length ≤ z.length) ∧
    ∀ (f : List Bool → List Bool) (g : List Bool × List Bool → List Bool),
      IsPolyTime f → IsPolyTime g → ∃ e : List Bool → List Bool, IsPolyTime e ∧
        (∀ x, q (e x) = f x) ∧
        ∀ x y, y.length ≤ p.eval (f x).length → V (e x,y) = (g (x,y)).headD false

-- Two closure properties for bounded verifiers, under query composition and tags.
def H3 : Prop :=
  (∀ (p : Polynomial ℕ) (q : List Bool → List Bool)
    (R V : List Bool × List Bool → Bool) (bit : Bool),
    IsPolyTime q → IsPolyTime R → IsPolyTime V →
    IsPolyTime (fun z : List Bool × List Bool =>
      decide (z.2.length ≤ p.eval (q z.1).length) && R (q z.1,z.2) && decide (V z ≠ bit))) ∧
  (∀ (p q : Polynomial ℕ) (R S : List Bool × List Bool → Bool),
    IsPolyTime R → IsPolyTime S →
    IsPolyTime (fun z : List Bool × List Bool =>
      if z.2.headD false then decide (z.2.tail.length ≤ p.eval z.1.length) && R (z.1,z.2.tail)
      else decide (z.2.tail.length ≤ q.eval z.1.length) && S (z.1,z.2.tail)))

lemma tagged (ht : H3) (A B : DecisionProblem) (ha : A ∈ coNP) (hb : B ∈ coNP)
    (hd : ∀ x, ¬ (A x = true ∧ B x = true)) :
    ∃ U : TFNPProblem, ∀ x y, U.R (x,y) = true →
      (A x = true → y.headD false = false) ∧ (B x = true → y.headD false = true) := by
  obtain ⟨p,R,hR,hA⟩ := ha
  obtain ⟨q,S,hS,hB⟩ := hb
  let W := fun z : List Bool × List Bool =>
    if z.2.headD false then decide (z.2.tail.length ≤ p.eval z.1.length) && R (z.1,z.2.tail)
    else decide (z.2.tail.length ≤ q.eval z.1.length) && S (z.1,z.2.tail)
  have hA' (x) : A x = false ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) := by
    simpa using hA x
  have hB' (x) : B x = false ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ S (x,w) := by
    simpa using hB x
  have total (x : List Bool) : ∃ y : List Bool,
      y.length ≤ (p+q+1).eval x.length ∧ W (x,y) := by
    cases h : A x with
    | false =>
      obtain ⟨w,hw,hr⟩ := (hA' x).mp h
      refine ⟨true :: w,?_,?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simp [W,hw,hr]
    | true =>
      have h' : B x = false := Bool.eq_false_iff.mpr (fun b => hd x ⟨h,b⟩)
      obtain ⟨w,hw,hs⟩ := (hB' x).mp h'
      refine ⟨false :: w,?_,?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simp [W,hw,hs]
  refine ⟨⟨W,p+q+1,ht.2 p q R S hR hS,total⟩,?_⟩
  intro x y hy
  change W (x,y) = true at hy
  cases h : y.headD false with
  | false =>
    simp only [W,h,Bool.false_eq_true, if_false,Bool.and_eq_true,decide_eq_true_eq] at hy
    exact ⟨fun _ => rfl, fun b => by have := (hB' x).mpr ⟨y.tail,hy⟩; simp [b] at this⟩
  | true =>
    simp only [W,h,if_true,Bool.and_eq_true,decide_eq_true_eq] at hy
    exact ⟨fun a => by have := (hA' x).mpr ⟨y.tail,hy⟩; simp [a] at this, fun _ => rfl⟩

lemma universal_side (ht : H3) (T : TFNPProblem) (q : List Bool → List Bool)
    (V : List Bool × List Bool → Bool) (hq : IsPolyTime q) (hv : IsPolyTime V)
    (hlen : ∀ z, (q z).length ≤ z.length)
    (hmono : Monotone (fun n => T.p.eval n)) (b : Bool)
    (A : DecisionProblem)
    (ha : ∀ z, A z = true ↔ ∀ y : List Bool, y.length ≤ T.p.eval (q z).length →
      T.R (q z,y) → V (z,y) = b) : A ∈ coNP := by
  let W := fun z : List Bool × List Bool =>
    decide (z.2.length ≤ T.p.eval (q z.1).length) && T.R (q z.1,z.2) && decide (V z ≠ b)
  refine ⟨T.p,W,ht.1 T.p q T.R V b hq T.polyTime hv,?_⟩
  intro z
  have he : (Aᶜ z = true) ↔ ¬ A z = true := by simp
  rw [he,ha]
  push Not
  constructor
  · rintro ⟨y,hy,hr,hne⟩
    exact ⟨y,hy.trans (hmono (hlen z)),by simp [W,hy,hr,hne]⟩
  · rintro ⟨y,_,hw⟩
    simp only [W,Bool.and_eq_true,decide_eq_true_eq] at hw
    exact ⟨y,hw.1.1,hw.1.2,hw.2⟩

theorem main : H1 → H2 → H3 → OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1.H2 := by
  classical
  rintro no_pair compiler check ⟨T,⟨d,hd⟩,complete⟩
  obtain ⟨q,V,hq,hv,hlen,encode⟩ := compiler T.p
  have hmono : Monotone (fun n => T.p.eval n) := by
    intro m n h
    simp only [hd, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left h d) _
  let L : Bool → DecisionProblem := fun b z =>
    decide (∀ y : List Bool, y.length ≤ T.p.eval (q z).length → T.R (q z,y) → V (z,y) = b)
  have spec (b : Bool) (z : List Bool) : L b z = true ↔
      ∀ y : List Bool, y.length ≤ T.p.eval (q z).length → T.R (q z,y) → V (z,y) = b :=
    decide_eq_true_iff
  have mem (b : Bool) := universal_side check T q V hq hv hlen hmono b (L b) (spec b)
  apply no_pair
  refine ⟨L false,L true,mem false,mem true,?_,?_⟩
  · rintro z ⟨hf,ht⟩
    obtain ⟨y,hy,hr⟩ := T.total (q z)
    exact Bool.false_ne_true (((spec false z).mp hf y hy hr).symm.trans
      ((spec true z).mp ht y hy hr))
  · intro A B ha hb hab
    obtain ⟨U,hu⟩ := tagged check A B ha hb hab
    obtain ⟨f,g,hf,hg,red⟩ := complete U
    obtain ⟨e,he,qe,ve⟩ := encode f g hf hg
    refine ⟨e,he,?_,?_⟩
    · intro x ax
      apply (spec false _).mpr
      rw [qe]
      intro y hy hr
      rw [ve x y hy]
      exact (hu x _ (red x y hy hr).2).1 ax
    · intro x bx
      apply (spec true _).mpr
      rw [qe]
      intro y hy hr
      rw [ve x y hy]
      exact (hu x _ (red x y hy hr).2).2 bx

end OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1_H2_R1

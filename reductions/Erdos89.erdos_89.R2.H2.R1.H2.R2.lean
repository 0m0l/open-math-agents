import OMAReductions.R_Erdos89_erdos_89_R2_H2_R1

/-!
# Circumradii of triangles in the displacement set

Choose any nonempty set of distinct displacement vectors. Three different
vectors of the same length form a triangle whose circumradius is that
length. Count a triangle at its first vertex whenever its circumradius
equals the length of that vertex, even if the other two lengths differ.
The chord identity below makes this test polynomial.

Two applications of the sum of squares inequality bound the cube of
the sample size by the squared number of distances times a linear term
and the triangle count. This proves the first input. The second asks for
the packing estimate only when every sample has many such incidences.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R2_H2_R1_H2_R2

private lemma moment {α : Type} (A : Finset α) (f : α → ℝ) (hn : A.Nonempty) :
    A.card ^ 3 ≤ (A.image f).card ^ 2 *
      ∑ x ∈ A, (A.filter fun y => f y = f x).card ^ 2 := by
  let m := fun r => (A.filter fun y => f y = r).card
  have hm : A.card = ∑ r ∈ A.image f, m r :=
    card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)
  have h1 : A.card ^ 2 ≤ (A.image f).card * ∑ x ∈ A, m (f x) := by
    have bound := sum_mul_sq_le_sq_mul_sq (A.image f) (fun _ => 1) m
    have split : ∑ x ∈ A, m (f x) = ∑ r ∈ A.image f, m r ^ 2 := by
      rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image f) (g := f)
        (fun _ hx => mem_image_of_mem _ hx)]
      refine sum_congr rfl fun r _ => ?_
      calc
        _ = ∑ _x ∈ A.filter (fun y => f y = r), m r :=
          sum_congr rfl fun x hx => congrArg m (mem_filter.mp hx).2
        _ = m r ^ 2 := by rw [sum_const, smul_eq_mul, sq]
    rw [split, hm]
    simpa using bound
  have h2 : (∑ x ∈ A, m (f x)) ^ 2 ≤ A.card * ∑ x ∈ A, m (f x) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => 1) (fun x => m (f x))
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hn)
  calc
    A.card * A.card ^ 3 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ ((A.image f).card * ∑ x ∈ A, m (f x)) ^ 2 := Nat.pow_le_pow_left h1 _
    _ = (A.image f).card ^ 2 * (∑ x ∈ A, m (f x)) ^ 2 := mul_pow _ _ _
    _ ≤ (A.image f).card ^ 2 * (A.card * ∑ x ∈ A, m (f x) ^ 2) :=
      Nat.mul_le_mul_left _ h2
    _ = _ := by rw [mul_left_comm]

private lemma chord (x y z : ℝ²) (ey : ‖y‖ = ‖x‖) (ez : ‖z‖ = ‖x‖) :
    let a := y-x
    let b := z-x
    ‖a‖^2 * ‖b‖^2 * ‖y-z‖^2 = 4 * ‖x‖^2 * (a 0*b 1-a 1*b 0)^2 := by
  intro a b
  let q := fun v : ℝ² => v 0^2 + v 1^2
  let dot := fun u v : ℝ² => u 0*v 0 + u 1*v 1
  have norm (u : ℝ²) : ‖u‖^2 = q u := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, q]
  have ea : q a + 2*dot x a = 0 := by
    have h : q y = q x := by rw [← norm, ← norm, ey]
    dsimp only [q, dot, a, PiLp.sub_apply] at h ⊢
    linear_combination h
  have eb : q b + 2*dot x b = 0 := by
    have h : q z = q x := by rw [← norm, ← norm, ez]
    dsimp only [q, dot, b, PiLp.sub_apply] at h ⊢
    linear_combination h
  rw [show y-z = a-b by dsimp [a,b]; abel, norm, norm, norm, norm]
  generalize a = u at ea ⊢
  generalize b = v at eb ⊢
  dsimp only [q, dot, PiLp.sub_apply] at ea eb ⊢
  linear_combination
    (q v * (q u - 2*dot x u - 2*dot u v)) * ea +
    (q u * (q v - 2*dot x v) + 4*dot u v*dot x u) * eb

/-- Cubic sample bound from the triangle count, for arbitrary planar displacements. -/
def H1 : Prop :=
  ∀ (S A : Finset ℝ²), A.Nonempty → A ⊆ S.offDiag.image (fun p => p.1-p.2) →
    let cost := ∑ x ∈ A, ∑ y ∈ A.erase x, (((A.erase x).erase y).filter fun z =>
      let a := y-x
      let b := z-x
      ‖a‖^2 * ‖b‖^2 * ‖y-z‖^2 = 4 * ‖x‖^2 * (a 0*b 1-a 1*b 0)^2).card
    A.card^3 ≤ (distinctDistances S)^2 * (4*A.card + 3*cost)

theorem sample_bound : H1 := by
  intro S A hn hA cost
  let inc := fun x y : ℝ² => (((A.erase x).erase y).filter fun z =>
    let a := y-x
    let b := z-x
    ‖a‖^2 * ‖b‖^2 * ‖y-z‖^2 = 4 * ‖x‖^2 * (a 0*b 1-a 1*b 0)^2).card
  have labels : (A.image (fun x => ‖x‖)).card ≤ distinctDistances S := by
    apply card_le_card (t := distanceSet S)
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp (hA hx)
    exact mem_image.mpr ⟨(p,q),hpq,dist_eq_norm p q⟩
  have point (x : ℝ²) (hx : x ∈ A) :
      (A.filter fun y => ‖y‖ = ‖x‖).card ^ 2 ≤ 4 + 3 * ∑ y ∈ A.erase x, inc x y := by
    let T := A.filter fun y => ‖y‖ = ‖x‖
    have hxT : x ∈ T := mem_filter.mpr ⟨hx,rfl⟩
    have hs : T.erase x ⊆ A.erase x := erase_subset_erase _ (filter_subset _ _)
    have total : (T.erase x).card * ((T.erase x).card - 1) ≤ ∑ y ∈ A.erase x, inc x y := by
      calc
        _ = ∑ _y ∈ T.erase x, ((T.erase x).card - 1) := by simp
        _ ≤ ∑ y ∈ T.erase x, inc x y := by
          apply sum_le_sum
          intro y hy
          rw [← card_erase_of_mem hy]
          apply card_le_card
          intro z hz
          exact mem_filter.mpr ⟨erase_subset_erase _ hs hz,
            chord x y z (mem_filter.mp (mem_of_mem_erase hy)).2
              (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2⟩
        _ ≤ _ := sum_le_sum_of_subset hs
    change T.card ^ 2 ≤ _
    rw [← card_erase_add_one hxT]
    obtain h | h := le_or_gt (T.erase x).card 1
    · exact (Nat.pow_le_pow_left (show (T.erase x).card + 1 ≤ 2 by omega) 2).trans
        (by omega)
    · have e : (T.erase x).card * ((T.erase x).card - 1) + (T.erase x).card =
          (T.erase x).card ^ 2 := by
        rw [sq, ← mul_add_one, Nat.sub_add_cancel (by omega)]
      nlinarith
  refine (moment A (fun x => ‖x‖) hn).trans (Nat.mul_le_mul (Nat.pow_le_pow_left labels 2) ?_)
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm A.card, ← mul_sum]

/-- Residual packing estimate under hereditary circumradius concentration. -/
def H2 : Prop :=
  ∃ C:ℕ, ∀ (k:ℕ) (F:Finset (Finset ℝ²)), 0<k →
    (F:Set (Finset ℝ²)).PairwiseDisjoint id →
    (∀ T∈F, T.card=k ∧ ∃ a b c:ℝ, (a≠0∨b≠0) ∧ ∀ p∈T, a*p 0+b*p 1=c) →
    let S := F.biUnion id
    (S.card:ℝ)≤Real.exp ((k:ℝ)^2) →
    (∀ G:Finset (Finset ℝ²), G.card≤k →
      (∀ T∈G, T⊆S ∧ (Collinear ℝ (T:Set ℝ²)∨Cospherical (T:Set ℝ²))) →
      2*(G.biUnion id).card<S.card) →
    (∀ G:Finset (Finset ℝ²), G.card≤k →
      (∀ T∈G, T⊆S ∧ ∃ u v w:ℝ², ∀ x∈T, ∃ t:ℝ,
        ∀ i, x i=u i + v i*t + w i*t^2) →
      2*(G.biUnion id).card<S.card) →
    (∀ T∈F, ∀ p∈T,
      let G := F.erase T
      ∀ B⊆G.biUnion id, (G.biUnion id).card≤2*B.card →
      k*B.card<∑ U∈G, ∑ x∈U.filter (·∈B),
        let s := (B.filter fun y => dist p y=dist p x).card
        let t := ((B \ U).filter fun y => dist p y=dist p x).card
        t*(t-1)/(s-2)) →
    (let W := fun x y:ℝ² => S.filter fun p => dist p y=dist p x
      ∀ G:ℝ² → Finset ℝ², (∀ x∈S, G x⊆S.erase x) →
        (∀ r∈S.offDiag, (∑ x∈S, ((G x).filter fun y => r∈(W x y).offDiag).card)≤k^2) →
        ∀ H:ℝ² → Finset ℝ², (∀ x∈S, H x⊆S.erase x \ G x) →
          (∀ x∈S, ∃ J:Finset (Finset ℝ²), J.card≤k ∧ H x⊆J.biUnion id ∧
            ∀ T∈J, Collinear ℝ (insert x (T:Set ℝ²))) →
          2*k*S.card^2<∑ x∈S, ∑ y∈(S.erase x \ G x) \ H x, if k<(W x y).card then (W x y).card else 0) →
    (let z := fun p:ℝ² => Complex.mk (p 0) (p 1)
      let E := S.offDiag
      let f := fun e t:ℝ² × ℝ² => (z t.2-z t.1)/(z e.2-z e.1)
      ∀ A:Finset ℂ, A.card≤k → k*S.card^3 <
        ∑ e∈E, (E.filter fun t => dist t.1 t.2=dist e.1 e.2 ∧ f e t ∉ A).card) →
    (∀ A:Finset ℝ², A.Nonempty → A⊆S.offDiag.image (fun p => p.1-p.2) →
        let cost := ∑ x∈A, ∑ y∈A.erase x, (((A.erase x).erase y).filter fun z =>
          let a := y-x
          let b := z-x
          ‖a‖^2 * ‖b‖^2 * ‖y-z‖^2=4 * ‖x‖^2 * (a 0*b 1-a 1*b 0)^2).card
        A.card^3<F.card^2 * (4*A.card + 3*cost)) →
    F.card≤C * (distinctDistances S+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R2_H2_R1.H2 := by
  rintro count ⟨C, pack⟩
  refine ⟨max C 1, ?_⟩
  intro k F hk hd blocks size spread curves pins bisectors rotations
  let S := F.biUnion id
  by_cases h : F.card ≤ distinctDistances S
  · exact h.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (le_max_right C 1)))
  refine le_trans (pack k F hk hd blocks size spread curves pins bisectors rotations ?_)
    (Nat.mul_le_mul_right _ (le_max_left C 1))
  intro A hn hA cost
  have pos : 0 < 4*A.card + 3*cost := by
    have := card_pos.mpr hn
    omega
  exact (count S A hn hA).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (lt_of_not_ge h) (by decide)) pos)

end OMA.R_Erdos89_erdos_89_R2_H2_R1_H2_R2

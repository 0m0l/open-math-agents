import OMAStatements.S_mo_52961
/- References:
Stanley Yao Xiao, A question about Erdős thin bases (2011), https://mathoverflow.net/questions/52961
Paul Erdős and Prasad Tetali, Representations of integers as the sum of k terms (1990), https://doi.org/10.1002/rsa.3240010302
Svante Janson, Tomasz Łuczak and Andrzej Ruciński, Random Graphs (2000), Section 2.2, https://doi.org/10.1002/9781118032718
Herman Chernoff, A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the Sum of Observations (1952), https://doi.org/10.1214/aoms/1177729330
Stefano Galatolo, Mathieu Hoyrup and Cristóbal Rojas, A constructive Borel-Cantelli Lemma (2007), https://arxiv.org/abs/0711.1478
-/

-- Problem: A question about Erdős thin bases
-- Upstream: formal-conjectures statements/mo-52961.lean:0 (declaration OMA.S_mo_52961.main)

open Finset

namespace OMA.S_mo_52961

section
variable {β R : Type} [DecidableEq β] [CommRing R]

def cubeWeight (p : β → R) (A w : Finset β) : R :=
  ∏ i ∈ A, if i ∈ w then p i else 1 - p i

def cubeMean (p : β → R) (A : Finset β) (f : Finset β → R) : R :=
  ∑ w ∈ A.powerset, cubeWeight p A w * f w

theorem cubeMean_congr (p : β → R) (A : Finset β) {f g : Finset β → R}
    (h : ∀ w ⊆ A, f w = g w) : cubeMean p A f = cubeMean p A g := by
  exact sum_congr rfl (fun w hw => by rw [h w (mem_powerset.mp hw)])

theorem cubeMean_empty (p : β → R) (f : Finset β → R) :
    cubeMean p ∅ f = f ∅ := by simp [cubeMean, cubeWeight]

theorem cubeMean_insert (p : β → R) {i : β} {A : Finset β} (hi : i ∉ A)
    (f : Finset β → R) :
    cubeMean p (insert i A) f =
      (1 - p i) * cubeMean p A f + p i * cubeMean p A (fun w => f (insert i w)) := by
  unfold cubeMean
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro w hw
    have hiw : i ∉ w := fun h => hi (mem_powerset.mp hw h)
    simp only [cubeWeight, prod_insert hi, hiw, if_false, mul_assoc]
  · apply sum_congr rfl
    intro w hw
    simp only [cubeWeight, prod_insert hi, mem_insert_self, if_true, mul_assoc]
    congr 2
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hji]

theorem cubeMean_const (p : β → R) (A : Finset β) (x : R) :
    cubeMean p A (fun _ => x) = x := by
  induction A using Finset.induction_on with
  | empty => exact cubeMean_empty p _
  | insert i A hi ih =>
    rw [cubeMean_insert p hi]
    change (1 - p i) * cubeMean p A (fun _ => x) + p i * cubeMean p A (fun _ => x) = x
    rw [ih]
    ring

theorem cubeMean_add (p : β → R) (A : Finset β) (f g : Finset β → R) :
    cubeMean p A (fun w => f w + g w) = cubeMean p A f + cubeMean p A g := by
  simp only [cubeMean, mul_add, sum_add_distrib]

theorem cubeMean_sub (p : β → R) (A : Finset β) (f g : Finset β → R) :
    cubeMean p A (fun w => f w - g w) = cubeMean p A f - cubeMean p A g := by
  simp only [cubeMean, mul_sub, sum_sub_distrib]

theorem cubeMean_smul (p : β → R) (A : Finset β) (r : R) (f : Finset β → R) :
    cubeMean p A (fun w => r * f w) = r * cubeMean p A f := by
  simp only [cubeMean, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem cubeMean_sum {ι : Type} (p : β → R) (A : Finset β) (s : Finset ι)
    (f : ι → Finset β → R) :
    cubeMean p A (fun w => ∑ j ∈ s, f j w) = ∑ j ∈ s, cubeMean p A (f j) := by
  simpa only [cubeMean, mul_sum] using
    (sum_comm (s := A.powerset) (t := s) (f := fun w j => cubeWeight p A w * f j w))

theorem cubeMean_marginal_union (p : β → R) {A T : Finset β} (hd : Disjoint A T)
    (f : Finset β → R) :
    cubeMean p (A ∪ T) (fun w => f (w ∩ A)) = cubeMean p A f := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty]
    apply cubeMean_congr
    intro w h
    rw [inter_eq_left.mpr h]
  | insert i T hi ih =>
    have hni : i ∉ A := fun h => (Finset.disjoint_left.mp hd h) (mem_insert_self i T)
    have hdt : Disjoint A T := disjoint_of_subset_right (subset_insert i T) hd
    rw [union_insert, cubeMean_insert p (by simp [hni, hi]), ih hdt]
    have hins (w : Finset β) : insert i w ∩ A = w ∩ A := by
      ext j
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hj, hA⟩
        · exact (hni hA).elim
        · exact ⟨hj, hA⟩
      · exact fun ⟨hj, hA⟩ => ⟨Or.inr hj, hA⟩
    simp_rw [hins]
    rw [ih hdt]
    ring

theorem cubeMean_marginal (p : β → R) {A T : Finset β} (hA : A ⊆ T)
    (f : Finset β → R) :
    cubeMean p T (fun w => f (w ∩ A)) = cubeMean p A f := by
  have h := cubeMean_marginal_union p (disjoint_sdiff (s := A) (t := T)) f
  rwa [union_sdiff_of_subset hA] at h

theorem cubeMean_force_union (p : β → R) {S T : Finset β} (hd : Disjoint S T)
    (f : Finset β → R) :
    cubeMean p (S ∪ T) (fun w => (if S ⊆ w then 1 else 0) * f w) =
      (∏ i ∈ S, p i) * cubeMean p T (fun w => f (S ∪ w)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | insert i S hi ih =>
    have hni : i ∉ T := Finset.disjoint_left.mp hd (mem_insert_self i S)
    have hds : Disjoint S T := disjoint_of_subset_left (subset_insert i S) hd
    rw [insert_union, cubeMean_insert p (by simp [hni, hi])]
    have hzero : cubeMean p (S ∪ T) (fun w => (if insert i S ⊆ w then 1 else 0) * f w) = 0 := by
      calc
        _ = cubeMean p (S ∪ T) (fun _ => 0) := by
          apply cubeMean_congr
          intro w hw
          have h : ¬ insert i S ⊆ w := fun h =>
            (show i ∉ S ∪ T by simp [hi, hni]) (hw (h (mem_insert_self i S)))
          simp [h]
        _ = 0 := cubeMean_const p _ _
    have hsecond : cubeMean p (S ∪ T)
        (fun w => (if insert i S ⊆ insert i w then 1 else 0) * f (insert i w)) =
        cubeMean p (S ∪ T) (fun w => (if S ⊆ w then 1 else 0) * f (insert i w)) := by
      apply cubeMean_congr
      intro w _
      have h : insert i S ⊆ insert i w ↔ S ⊆ w := by
        constructor
        · intro hs j hj
          exact (mem_insert.mp (hs (mem_insert_of_mem hj))).resolve_left (fun e => hi (e ▸ hj))
        · exact fun hs => insert_subset_insert _ hs
      simp only [h]
    rw [hzero, hsecond, ih hds, mul_zero, zero_add, prod_insert hi, mul_assoc]
    simp only [insert_union]

theorem cubeMean_force (p : β → R) {S A : Finset β} (hS : S ⊆ A)
    (f : Finset β → R) :
    cubeMean p A (fun w => (if S ⊆ w then 1 else 0) * f w) =
      (∏ i ∈ S, p i) * cubeMean p A (fun w => f (S ∪ w)) := by
  have h := cubeMean_force_union p (disjoint_sdiff (s := S) (t := A)) f
  rw [union_sdiff_of_subset hS] at h
  have hm : cubeMean p A (fun w => f (S ∪ w)) = cubeMean p (A \ S) (fun w => f (S ∪ w)) := by
    rw [← cubeMean_marginal p (sdiff_subset : A \ S ⊆ A)]
    apply cubeMean_congr
    intro w hw
    congr 1
    ext j
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (hj | hj)
      · exact Or.inl hj
      · by_cases hjs : j ∈ S
        · exact Or.inl hjs
        · exact Or.inr ⟨hj, hw hj, hjs⟩
    · exact fun h => h.imp_right And.left
  rw [h, hm]

theorem cubeMean_hit (p : β → R) {S A : Finset β} (hS : S ⊆ A) :
    cubeMean p A (fun w => if S ⊆ w then 1 else 0) = ∏ i ∈ S, p i := by
  simpa only [mul_one, cubeMean_const] using cubeMean_force p hS (fun _ => 1)

end

section
variable {β R : Type} [DecidableEq β] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem cubeWeight_nonneg (p : β → R) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A w : Finset β) : 0 ≤ cubeWeight p A w := by
  apply prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem cubeMean_mono (p : β → R) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A : Finset β) {f g : Finset β → R} (h : ∀ w ⊆ A, f w ≤ g w) :
    cubeMean p A f ≤ cubeMean p A g :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w (mem_powerset.mp hw))
    (cubeWeight_nonneg p hp A w)

end

end OMA.S_mo_52961


open Finset

namespace OMA.S_mo_52961

section
variable {β : Type} [DecidableEq β]

private theorem cubeMean_list (p : β → ℝ) (A : Finset β) (l : List (Finset β))
    (f : Finset β → Finset β → ℝ) :
    cubeMean p A (fun w => (l.map (fun S => f S w)).sum) =
      (l.map (fun S => cubeMean p A (f S))).sum := by
  induction l with
  | nil => exact cubeMean_const p A 0
  | cons S l ih => simp only [List.map_cons, List.sum_cons, cubeMean_add, ih]

noncomputable def hit (S w : Finset β) : ℝ := if S ⊆ w then 1 else 0

private theorem hit_nonneg (S w : Finset β) : 0 ≤ hit S w := by
  unfold hit
  split_ifs <;> norm_num

private theorem hit_mul (S T w : Finset β) : hit S w * hit T w = hit (S ∪ T) w := by
  by_cases hS : S ⊆ w <;> by_cases hT : T ⊆ w <;> simp [hit, union_subset_iff, hS, hT]

noncomputable def discount (θ : ℝ) (l : List (Finset β)) (w : Finset β) : ℝ :=
  (l.map (fun S => 1 - θ * hit S w)).prod

private def independentOf (S : Finset β) (l : List (Finset β)) : List (Finset β) :=
  l.filter (fun T => decide (Disjoint S T))

private def dependentOn (S : Finset β) (l : List (Finset β)) : List (Finset β) :=
  l.filter (fun T => decide (¬Disjoint S T))

private theorem discount_cons (θ : ℝ) (S : Finset β) (l : List (Finset β)) (w : Finset β) :
    discount θ (S :: l) w = (1 - θ * hit S w) * discount θ l w := rfl

private theorem discount_nonneg {θ : ℝ} (hθ : θ ≤ 1) (l : List (Finset β)) (w : Finset β) :
    0 ≤ discount θ l w := by
  induction l with
  | nil => simp [discount]
  | cons S l ih =>
    rw [discount_cons]
    apply mul_nonneg _ ih
    unfold hit
    split_ifs <;> linarith

private theorem discount_antitone {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1)
    (l : List (Finset β)) {v w : Finset β} (hvw : v ⊆ w) :
    discount θ l w ≤ discount θ l v := by
  induction l with
  | nil => exact le_rfl
  | cons S l ih =>
    rw [discount_cons, discount_cons]
    have hh : hit S v ≤ hit S w := by
      by_cases hS : S ⊆ v
      · simp [hit, hS, hS.trans hvw]
      · simpa [hit, hS] using hit_nonneg S w
    have hv : 0 ≤ 1 - θ * hit S v := by unfold hit; split_ifs <;> linarith
    exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hh hθ₀) _)
      ih (discount_nonneg hθ l w) hv

private theorem discount_force_indep (θ : ℝ) (S : Finset β)
    (l : List (Finset β)) (w : Finset β) :
    discount θ (independentOf S l) (S ∪ w) = discount θ (independentOf S l) w := by
  induction l with
  | nil => rfl
  | cons T l ih =>
    by_cases hst : Disjoint S T
    · have hsub : T ⊆ S ∪ w ↔ T ⊆ w := by
        constructor
        · intro h i hi
          exact (mem_union.mp (h hi)).resolve_left
            (Finset.disjoint_left.mp hst.symm hi)
        · exact fun h => h.trans subset_union_right
      simp [independentOf, hst, discount_cons, hit, hsub,
        show discount θ (l.filter fun T => decide (Disjoint S T)) (S ∪ w) =
          discount θ (l.filter fun T => decide (Disjoint S T)) w from ih]
    · simpa [independentOf, hst] using ih

private theorem discount_split {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1)
    (S : Finset β) (l : List (Finset β)) (w : Finset β) :
    discount θ (independentOf S l) w *
      (1 - θ * ((dependentOn S l).map (fun T => hit T w)).sum) ≤ discount θ l w := by
  induction l with
  | nil => simp [independentOf, dependentOn, discount]
  | cons T l ih =>
    have hd : 0 ≤ 1 - θ * hit T w := by unfold hit; split_ifs <;> linarith
    by_cases hst : Disjoint S T
    · have hi : independentOf S (T :: l) = T :: independentOf S l := by
        simp [independentOf, hst]
      have hj : dependentOn S (T :: l) = dependentOn S l := by
        simp [dependentOn, hst]
      rw [hi, hj, discount_cons, discount_cons, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hd
    · have hi : independentOf S (T :: l) = independentOf S l := by
        simp [independentOf, hst]
      have hj : dependentOn S (T :: l) = T :: dependentOn S l := by
        simp [dependentOn, hst]
      rw [hi, hj, discount_cons, List.map_cons, List.sum_cons]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih hd)
      have hs : 0 ≤ ((dependentOn S l).map (fun T => hit T w)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
        exact hit_nonneg U w
      have hcross := mul_nonneg (discount_nonneg hθ (independentOf S l) w)
        (mul_nonneg (mul_nonneg hθ₀ (hit_nonneg T w)) (mul_nonneg hθ₀ hs))
      linarith only [show
        (1 - θ * hit T w) *
            (discount θ (independentOf S l) w *
              (1 - θ * ((dependentOn S l).map (fun T => hit T w)).sum)) -
          discount θ (independentOf S l) w *
            (1 - θ * (hit T w + ((dependentOn S l).map (fun T => hit T w)).sum)) =
          discount θ (independentOf S l) w *
            ((θ * hit T w) * (θ * ((dependentOn S l).map (fun T => hit T w)).sum)) by ring,
        hcross]

private theorem discount_le_indep {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1)
    (S : Finset β) (l : List (Finset β)) (w : Finset β) :
    discount θ l w ≤ discount θ (independentOf S l) w := by
  induction l with
  | nil => exact le_rfl
  | cons T l ih =>
    rw [discount_cons]
    have hd : 0 ≤ 1 - θ * hit T w := by unfold hit; split_ifs <;> linarith
    by_cases hst : Disjoint S T
    · have hi : independentOf S (T :: l) = T :: independentOf S l := by
        simp [independentOf, hst]
      rw [hi, discount_cons]
      exact mul_le_mul_of_nonneg_left ih hd
    · have hi : independentOf S (T :: l) = independentOf S l := by
        simp [independentOf, hst]
      rw [hi]
      calc
        _ ≤ 1 * discount θ l w :=
          mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hθ₀ (hit_nonneg T w)])
            (discount_nonneg hθ l w)
        _ ≤ _ := by simpa only [one_mul] using ih

noncomputable def overlaps (p : β → ℝ) (A : Finset β) (S : Finset β)
    (l : List (Finset β)) : ℝ :=
  ((dependentOn S l).map (fun T => cubeMean p A (hit (S ∪ T)))).sum

noncomputable def overlapSum (p : β → ℝ) (A : Finset β) : List (Finset β) → ℝ
  | [] => 0
  | S :: l => overlaps p A S l + overlapSum p A l

private theorem discount_step (p : β → ℝ) (A : Finset β) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1) (S : Finset β) (l : List (Finset β))
    (hS : S ⊆ A) (hl : ∀ T ∈ l, T ⊆ A) :
    cubeMean p A (discount θ (S :: l)) ≤
      Real.exp (-θ * cubeMean p A (hit S) + θ ^ 2 * overlaps p A S l) *
        cubeMean p A (discount θ l) := by
  have hforce (T : Finset β) (hT : T ⊆ A) (f : Finset β → ℝ) :
      cubeMean p A (fun w => hit T w * f w) =
        cubeMean p A (hit T) * cubeMean p A (fun w => f (T ∪ w)) := by
    have hh : cubeMean p A (hit T) = ∏ i ∈ T, p i := cubeMean_hit p hT
    rw [hh]
    exact cubeMean_force p hT f
  have hnonneg {f : Finset β → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ cubeMean p A f := by
    rw [← cubeMean_const p A (0 : ℝ)]
    exact cubeMean_mono p hp A (fun w _ => hf w)
  let d (w : Finset β) := discount θ (independentOf S l) w
  have hds (w : Finset β) : discount θ l w ≤ d w := discount_le_indep hθ₀ hθ S l w
  have hfirst : cubeMean p A (fun w => hit S w * d w) =
      cubeMean p A (hit S) * cubeMean p A d := by
    rw [hforce S hS, show (fun w => d (S ∪ w)) = d by
      funext w
      exact discount_force_indep θ S l w]
  have hpair (T : Finset β) (hT : T ∈ l) :
      cubeMean p A (fun w => hit S w * d w * hit T w) ≤
        cubeMean p A (hit (S ∪ T)) * cubeMean p A d := by
    have hfun : (fun w => hit S w * d w * hit T w) = fun w => hit (S ∪ T) w * d w := by
      funext w
      rw [← hit_mul]
      ring
    rw [hfun, hforce (S ∪ T) (union_subset hS (hl T hT))]
    exact mul_le_mul_of_nonneg_left
      (cubeMean_mono p hp A (fun w _ => discount_antitone hθ₀ hθ _ subset_union_right))
      (hnonneg (hit_nonneg _))
  have hloss :
      cubeMean p A (fun w => hit S w * d w * ((dependentOn S l).map (fun T => hit T w)).sum)
        ≤ overlaps p A S l * cubeMean p A d := by
    simp_rw [← List.sum_map_mul_left]
    rw [cubeMean_list, overlaps, ← List.sum_map_mul_right]
    exact List.sum_le_sum (fun T hT => hpair T (List.mem_of_mem_filter hT))
  let c := cubeMean p A (hit S) - θ * overlaps p A S l
  have hlow : c * cubeMean p A d ≤ cubeMean p A (fun w => hit S w * discount θ l w) := by
    calc
      _ ≤ cubeMean p A (fun w => hit S w * d w) -
          θ * cubeMean p A (fun w =>
            hit S w * d w * ((dependentOn S l).map (fun T => hit T w)).sum) := by
        rw [hfirst]
        dsimp [c]
        linarith only [mul_le_mul_of_nonneg_left hloss hθ₀]
      _ = cubeMean p A (fun w =>
          hit S w * (d w * (1 - θ * ((dependentOn S l).map (fun T => hit T w)).sum))) := by
        rw [← cubeMean_smul, ← cubeMean_sub]
        congr 1
        funext w
        ring
      _ ≤ _ := cubeMean_mono p hp A (fun w _ =>
        mul_le_mul_of_nonneg_left (discount_split hθ₀ hθ S l w) (hit_nonneg _ _))
  have hmul : c * cubeMean p A (discount θ l) ≤
      cubeMean p A (fun w => hit S w * discount θ l w) := by
    by_cases hc : 0 ≤ c
    · exact (mul_le_mul_of_nonneg_left (cubeMean_mono p hp A (fun w _ => hds w)) hc).trans hlow
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
          (hnonneg (discount_nonneg hθ l))).trans
        (hnonneg (fun w => mul_nonneg (hit_nonneg _ _) (discount_nonneg hθ l w)))
  have hfun : discount θ (S :: l) =
      fun w => discount θ l w - θ * (hit S w * discount θ l w) := by
    funext w
    rw [discount_cons]
    ring
  have hexp : 1 - θ * c ≤ Real.exp (-θ * cubeMean p A (hit S) + θ ^ 2 * overlaps p A S l) := by
    have harg : -θ * c = -θ * cubeMean p A (hit S) + θ ^ 2 * overlaps p A S l := by
      dsimp [c]
      ring
    rw [← harg]
    linarith only [Real.add_one_le_exp (-θ * c)]
  rw [hfun, cubeMean_sub, cubeMean_smul]
  calc
    _ ≤ (1 - θ * c) * cubeMean p A (discount θ l) := by
      linarith only [mul_le_mul_of_nonneg_left hmul hθ₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (hnonneg (discount_nonneg hθ l))

theorem finite_janson_laplace (p : β → ℝ) (A : Finset β) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1) (l : List (Finset β))
    (hl : ∀ T ∈ l, T ⊆ A) :
    cubeMean p A (discount θ l) ≤
      Real.exp (-θ * (l.map (fun S => cubeMean p A (hit S))).sum + θ ^ 2 * overlapSum p A l) := by
  induction l with
  | nil =>
    change cubeMean p A (fun _ => 1) ≤ Real.exp (-θ * 0 + θ ^ 2 * 0)
    simp [cubeMean_const]
  | cons S l ih =>
    have hS := hl S (List.mem_cons_self)
    have hrest (T : Finset β) (hT : T ∈ l) := hl T (List.mem_cons_of_mem _ hT)
    apply (discount_step p A hp hθ₀ hθ S l hS hrest).trans
    simp only [List.map_cons, List.sum_cons, overlapSum]
    rw [show -θ * (cubeMean p A (hit S) + (l.map fun S => cubeMean p A (hit S)).sum) +
        θ ^ 2 * (overlaps p A S l + overlapSum p A l) =
          (-θ * cubeMean p A (hit S) + θ ^ 2 * overlaps p A S l) +
          (-θ * (l.map fun S => cubeMean p A (hit S)).sum + θ ^ 2 * overlapSum p A l) by ring]
    conv_rhs => rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (ih hrest) (Real.exp_nonneg _)

end

end OMA.S_mo_52961

open Finset

namespace OMA.S_mo_52961

def sumSupports (A : Finset ℕ) (s n : ℕ) : Finset (Finset ℕ) :=
  (A.powersetCard s).filter (fun S => S.sum id = n)

theorem mem_sumSupports {A : Finset ℕ} {s n : ℕ} {S : Finset ℕ} :
    S ∈ sumSupports A s n ↔ S ⊆ A ∧ S.card = s ∧ S.sum id = n := by
  simp [sumSupports, and_assoc]

theorem sumSupports_card_le (A : Finset ℕ) (s n : ℕ) :
    (sumSupports A (s + 1) n).card ≤ A.card ^ s := by
  classical
  let pick (S : ↥(sumSupports A (s + 1) n)) : ℕ :=
    S.val.min' (card_pos.mp (by rw [(mem_sumSupports.mp S.property).2.1]; omega))
  have hpick (S : ↥(sumSupports A (s + 1) n)) : pick S ∈ S.val := min'_mem _ _
  let drop (S : ↥(sumSupports A (s + 1) n)) : ↥(A.powersetCard s) :=
    ⟨S.val.erase (pick S), mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans (mem_sumSupports.mp S.property).1, by
        rw [card_erase_of_mem (hpick S), (mem_sumSupports.mp S.property).2.1]
        omega⟩⟩
  have hinj : Function.Injective drop := by
    intro S T h
    have h' : S.val.erase (pick S) = T.val.erase (pick T) := congrArg Subtype.val h
    have hS := sum_erase_add S.val id (hpick S)
    have hT := sum_erase_add T.val id (hpick T)
    change (∑ x ∈ S.val.erase (pick S), id x) + pick S = S.val.sum id at hS
    change (∑ x ∈ T.val.erase (pick T), id x) + pick T = T.val.sum id at hT
    rw [(mem_sumSupports.mp S.property).2.2, h'] at hS
    rw [(mem_sumSupports.mp T.property).2.2] at hT
    have hp : pick S = pick T := Nat.add_left_cancel (hS.trans hT.symm)
    apply Subtype.ext
    rw [← insert_erase (hpick S), ← insert_erase (hpick T)]
    change insert (pick S) (S.val.erase (pick S)) = insert (pick T) (T.val.erase (pick T))
    rw [h', hp]
  have hc := Fintype.card_le_of_injective drop hinj
  simp only [Fintype.card_coe, card_powersetCard] at hc
  exact hc.trans (Nat.choose_le_pow _ _)

private def firstValues {r q : ℕ} (u : Fin r → Fin q) (i : Fin r) : ℕ :=
  q * (i.val + 1) + (u i).val

private def lastValue (n : ℕ) {r q : ℕ} (u : Fin r → Fin q) : ℕ :=
  n - ∑ i, firstValues u i

private def supportOfChoices (n : ℕ) {r q : ℕ} (u : Fin r → Fin q) : Finset ℕ :=
  insert (lastValue n u) (univ.image (firstValues u))

private theorem firstValues_lt {r q : ℕ} (u : Fin r → Fin q) (i : Fin r) :
    firstValues u i < q * (r + 1) := by
  have hi : i.val + 1 ≤ r := i.isLt
  have hu : (u i).val < q := (u i).isLt
  unfold firstValues
  apply lt_of_lt_of_le (Nat.add_lt_add_left hu _)
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)

private theorem firstValues_disjoint {r q : ℕ} (u v : Fin r → Fin q)
    {i j : Fin r} (hij : firstValues u i = firstValues v j) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs := (u i).isLt
    have hlt : firstValues u i < q * (i.val + 1) + q := Nat.add_lt_add_left hs _
    rw [← Nat.mul_succ] at hlt
    have hw : q * (i.val + 1).succ ≤ q * (j.val + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold firstValues at hij
    unfold firstValues at hlt
    omega
  · exact h
  · have hs := (v j).isLt
    have hlt : firstValues v j < q * (j.val + 1) + q := Nat.add_lt_add_left hs _
    rw [← Nat.mul_succ] at hlt
    have hw : q * (j.val + 1).succ ≤ q * (i.val + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold firstValues at hij
    unfold firstValues at hlt
    omega

private theorem firstValues_sum_bound {r q : ℕ} (u : Fin r → Fin q) :
    (∑ i, firstValues u i) ≤ (r + 1) * (q * (r + 1)) := by
  calc
    _ ≤ ∑ _i : Fin r, q * (r + 1) :=
      sum_le_sum (fun i _ => (firstValues_lt u i).le)
    _ = r * (q * (r + 1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem lastValue_large {n r q : ℕ} (hr : 1 ≤ r)
    (hn : 2 * ((r + 1) * (q * (r + 1))) ≤ n) (u : Fin r → Fin q) :
    q * (r + 1) ≤ lastValue n u := by
  have hs := firstValues_sum_bound u
  have hq : q * (r + 1) ≤ (r + 1) * (q * (r + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold lastValue
  omega

private theorem supportOfChoices_mem {n r q : ℕ} (hr : 1 ≤ r)
    (hn : 2 * ((r + 1) * (q * (r + 1))) ≤ n) (u : Fin r → Fin q) :
    supportOfChoices n u ∈ sumSupports (Icc q n) (r + 1) n := by
  have hlarge := lastValue_large hr hn u
  have hsum := firstValues_sum_bound u
  have hq : q ≤ q * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hfirst_lo (i : Fin r) : q ≤ firstValues u i := by
    have hi := Nat.le_mul_of_pos_right q (by omega : 0 < (i.val + 1))
    unfold firstValues
    omega
  have hx : lastValue n u ∉ univ.image (firstValues u) := by
    intro hx
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    have := firstValues_lt u i
    omega
  have hinj : Function.Injective (firstValues u) := fun _ _ he => firstValues_disjoint u u he
  rw [mem_sumSupports]
  constructor
  · intro x hx
    obtain hx | hx := mem_insert.mp hx
    · subst x
      exact mem_Icc.mpr ⟨hq.trans hlarge, Nat.sub_le _ _⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨hfirst_lo i, (firstValues_lt u i).le.trans
        (hlarge.trans (Nat.sub_le _ _))⟩
  · constructor
    · simp only [supportOfChoices, card_insert_of_notMem hx,
        card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · rw [supportOfChoices, sum_insert hx, sum_image hinj.injOn]
      unfold lastValue
      simp only [id_eq]
      omega

theorem sumSupports_card_ge {n r q : ℕ} (hr : 1 ≤ r)
    (hn : 2 * ((r + 1) * (q * (r + 1))) ≤ n) :
    q ^ r ≤ (sumSupports (Icc q n) (r + 1) n).card := by
  let f (u : Fin r → Fin q) : ↥(sumSupports (Icc q n) (r + 1) n) :=
    ⟨supportOfChoices n u, supportOfChoices_mem hr hn u⟩
  have hinj : Function.Injective f := by
    intro u v he
    have he' : supportOfChoices n u = supportOfChoices n v := congrArg Subtype.val he
    funext i
    apply Fin.ext
    have hi : firstValues u i ∈ supportOfChoices n u :=
      mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    rw [he'] at hi
    obtain bad | hh := mem_insert.mp hi
    · have hlt := firstValues_lt u i
      have hge := lastValue_large hr hn v
      omega
    · obtain ⟨j, _, hj⟩ := mem_image.mp hh
      have hij : j = i := firstValues_disjoint v u hj
      subst j
      unfold firstValues at hj
      omega
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_pi, prod_const, Fintype.card_fin, card_univ] using hc

open Classical in
theorem selected_supports_le_representations (B : Set ℕ) {q h n : ℕ} :
    ((sumSupports (Icc q n) h n).filter (fun (S : Finset ℕ) => ∀ x ∈ S, x ∈ B)).card ≤
      representations B h n := by
  let sources := (sumSupports (Icc q n) h n).filter
    (fun (S : Finset ℕ) => ∀ x ∈ S, x ∈ B)
  let targets : Finset (Fin h → Fin (n+1)) :=
    univ.filter (fun f => Monotone f ∧ (∀ i, (f i).val ∈ B) ∧ (∑ i, (f i).val) = n)
  change sources.card ≤ targets.card
  have hprop (S : ↥sources) := mem_sumSupports.mp (mem_filter.mp S.property).1
  let sorted (S : ↥sources) : Fin h ↪o ℕ := S.val.orderEmbOfFin (hprop S).2.1
  have hsorted (S : ↥sources) : image (sorted S) univ = S.val :=
    S.val.image_orderEmbOfFin_univ _
  have hsmem (S : ↥sources) (i : Fin h) : sorted S i ∈ S.val :=
    S.val.orderEmbOfFin_mem _ i
  let f (S : ↥sources) : ↥targets := by
    let rep (i : Fin h) : Fin (n+1) :=
      ⟨sorted S i, Nat.lt_succ_of_le (mem_Icc.mp ((hprop S).1 (hsmem S i))).2⟩
    refine ⟨rep, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · exact (sorted S).monotone
    · intro i
      exact (mem_filter.mp S.property).2 _ (hsmem S i)
    · change (∑ i, sorted S i) = n
      have hs := (hprop S).2.2
      rw [← hsorted S, sum_image (sorted S).injective.injOn] at hs
      exact hs
  have hinj : Function.Injective f := by
    intro S T he
    have hf : (⇑(sorted S)) = ⇑(sorted T) :=
      congrArg (fun x : ↥targets => fun i => (x.val i).val) he
    apply Subtype.ext
    calc
      S.val = image (sorted S) univ := (hsorted S).symm
      _ = image (sorted T) univ := congrArg (fun g : Fin h → ℕ => image g univ) hf
      _ = T.val := hsorted T
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end OMA.S_mo_52961

namespace OMA.S_mo_52961

theorem support_weight_sum_upper (A : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s n : ℕ) {P : ℝ} (hP : 0 ≤ P) (hbound : ∀ i ∈ A, p i ≤ P) :
    (∑ S ∈ sumSupports A (s + 1) n, ∏ i ∈ S, p i) ≤
      P * ((A.card : ℝ) * P) ^ s := by
  have hc : ((sumSupports A (s + 1) n).card : ℝ) ≤ (A.card : ℝ) ^ s := by
    exact_mod_cast sumSupports_card_le A s n
  calc
    _ ≤ ∑ S ∈ sumSupports A (s + 1) n, P ^ (s + 1) := by
      apply sum_le_sum
      intro S hS
      calc
        _ ≤ ∏ _i ∈ S, P :=
          Finset.prod_le_prod (fun i _ => hp i) (fun i hi => hbound i ((mem_sumSupports.mp hS).1 hi))
        _ = _ := by rw [prod_const, (mem_sumSupports.mp hS).2.1]
    _ = ((sumSupports A (s + 1) n).card : ℝ) * P ^ (s + 1) := by
      simp
    _ ≤ (A.card : ℝ) ^ s * P ^ (s + 1) :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg hP _)
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem overlap_at_support (A : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    {h n : ℕ} (hh : 2 ≤ h) {P : ℝ} (hP : 0 ≤ P) (hAP : 1 ≤ (A.card : ℝ) * P)
    (hbound : ∀ i ∈ A, p i ≤ P) {S : Finset ℕ} (hS : S ∈ sumSupports A h n) :
    (∑ T ∈ (sumSupports A h n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
      ∏ i ∈ S ∪ T, p i) ≤
      (∏ i ∈ S, p i) * ((2 : ℝ) ^ h * P * ((A.card : ℝ) * P) ^ (h - 2)) := by
  let G := (sumSupports A h n).filter (fun T => T ≠ S ∧ ¬Disjoint S T)
  let J := S.powerset.filter (fun I => 0 < I.card ∧ I.card < h)
  let I (T : Finset ℕ) := S ∩ T
  have hI (T : Finset ℕ) (hT : T ∈ G) : I T ∈ J := by
    have hT' := mem_filter.mp hT
    have hs := (mem_sumSupports.mp hS).2.1
    have ht := (mem_sumSupports.mp hT'.1).2.1
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, ?_, ?_⟩
    · by_contra! h
      exact hT'.2.2 (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega : (I T).card = 0)))
    · by_contra! h
      have heS : I T = S := eq_of_subset_of_card_le inter_subset_left (hs ▸ h)
      have heT : I T = T := eq_of_subset_of_card_le inter_subset_right (ht ▸ h)
      exact hT'.2.1 (heT.symm.trans heS)
  let b := (∏ i ∈ S, p i) * (P * ((A.card : ℝ) * P) ^ (h - 2))
  have hb : 0 ≤ b := by
    dsimp [b]
    exact mul_nonneg (prod_nonneg (fun i _ => hp i)) (by positivity)
  have hpiece (R : Finset ℕ) (hR : R ∈ J) :
      (∑ T ∈ G.filter (fun T => I T = R), ∏ i ∈ S ∪ T, p i) ≤ b := by
    let s := h - R.card
    have hRs : R.card < h := (mem_filter.mp hR).2.2
    have hR0 : 0 < R.card := (mem_filter.mp hR).2.1
    have hs : 1 ≤ s := by dsimp [s]; omega
    have hs₂ : s - 1 ≤ h - 2 := by dsimp [s]; omega
    let H := G.filter (fun T => I T = R)
    have hRT (T : Finset ℕ) (hT : T ∈ H) : R ⊆ T := by
      have hx := (mem_filter.mp hT).2
      rw [← hx]
      exact inter_subset_right
    have hdrop (T : Finset ℕ) (hT : T ∈ H) : T \ R ∈ sumSupports A s (n - R.sum id) := by
      have ht := mem_sumSupports.mp (mem_filter.mp (mem_filter.mp hT).1).1
      refine mem_sumSupports.mpr ⟨sdiff_subset.trans ht.1, ?_, ?_⟩
      · rw [card_sdiff_of_subset (hRT T hT), ht.2.1]
      · have he := sum_sdiff (f := id) (hRT T hT)
        rw [ht.2.2] at he
        change (∑ x ∈ T \ R, id x) = n - ∑ x ∈ R, id x
        omega
    have hcard : H.card ≤ A.card ^ (s - 1) := by
      apply le_trans (card_le_card_of_injOn (fun T => T \ R) hdrop ?_)
      · have hc := sumSupports_card_le A (s - 1) (n - R.sum id)
        rwa [Nat.sub_add_cancel hs] at hc
      · intro T hT U hU he
        change T \ R = U \ R at he
        have ht := union_sdiff_of_subset (hRT T hT)
        have hu := union_sdiff_of_subset (hRT U hU)
        rw [he, hu] at ht
        exact ht.symm
    have hpt (T : Finset ℕ) (hT : T ∈ H) :
        (∏ i ∈ S ∪ T, p i) ≤ (∏ i ∈ S, p i) * P ^ s := by
      have hR' : I T = R := (mem_filter.mp hT).2
      have hdiff : (S ∪ T) \ S = T \ R := by
        ext j
        rw [← hR']
        simp only [I, mem_sdiff, mem_union, mem_inter]
        tauto
      rw [← prod_sdiff (f := p) (subset_union_left : S ⊆ S ∪ T), hdiff, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => hp i))
      have hsupp := mem_sumSupports.mp (hdrop T hT)
      calc
        _ ≤ ∏ _i ∈ T \ R, P :=
          Finset.prod_le_prod (fun i _ => hp i) (fun i hi => hbound i (hsupp.1 hi))
        _ = _ := by rw [prod_const, hsupp.2.1]
    have hpow : (A.card : ℝ) ^ (s - 1) * P ^ s ≤ P * (A.card * P) ^ (h - 2) := by
      calc
        _ = P * (A.card * P) ^ (s - 1) := by
          rw [mul_pow]
          have hc : P ^ s = P ^ (s - 1) * P := by rw [← pow_succ, Nat.sub_add_cancel hs]
          rw [hc]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hAP hs₂) hP
    change (∑ T ∈ H, ∏ i ∈ S ∪ T, p i) ≤ b
    calc
      _ ≤ ∑ _T ∈ H, ((∏ i ∈ S, p i) * P ^ s) := sum_le_sum fun T hT => hpt T hT
      _ = (H.card : ℝ) * ((∏ i ∈ S, p i) * P ^ s) := by simp
      _ ≤ (A.card : ℝ) ^ (s - 1) * ((∏ i ∈ S, p i) * P ^ s) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (prod_nonneg (fun i _ => hp i)) (pow_nonneg hP _))
      _ ≤ _ := by
        dsimp [b]
        nlinarith only [mul_le_mul_of_nonneg_left hpow (prod_nonneg (fun i _ => hp i)
          : 0 ≤ ∏ i ∈ S, p i)]
  have hJ : (J.card : ℝ) ≤ (2 : ℝ) ^ h := by
    have h := card_le_card (filter_subset (fun I : Finset ℕ => 0 < I.card ∧ I.card < h) S.powerset)
    rw [card_powerset, (mem_sumSupports.mp hS).2.1] at h
    exact_mod_cast h
  change (∑ T ∈ G, ∏ i ∈ S ∪ T, p i) ≤ _
  calc
    _ = ∑ R ∈ J, ∑ T ∈ G.filter (fun T => I T = R), ∏ i ∈ S ∪ T, p i :=
      (sum_fiberwise_of_maps_to hI _).symm
    _ ≤ ∑ _R ∈ J, b := sum_le_sum fun R hR => hpiece R hR
    _ = J.card * b := by simp
    _ ≤ _ := by
      dsimp [b] at *
      nlinarith only [mul_le_mul_of_nonneg_right hJ hb]

theorem overlapSum_le_supportWeight (A U : Finset ℕ) (hAU : A ⊆ U)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) {h n : ℕ} (hh : 2 ≤ h)
    {P : ℝ} (hP : 0 ≤ P) (hAP : 1 ≤ (A.card : ℝ) * P) (hPbound : ∀ i ∈ A, p i ≤ P)
    (l : List (Finset ℕ)) (hnd : l.Nodup) (hl : ∀ S ∈ l, S ∈ sumSupports A h n) :
    overlapSum p U l ≤ ((2 : ℝ) ^ h * P * (A.card * P) ^ (h - 2)) *
      (l.map (fun S => ∏ i ∈ S, p i)).sum := by
  let d := (2 : ℝ) ^ h * P * (A.card * P) ^ (h - 2)
  change overlapSum p U l ≤ d * (l.map fun S => ∏ i ∈ S, p i).sum
  induction l with
  | nil => simp [overlapSum]
  | cons S l ih =>
    have hS := hl S List.mem_cons_self
    have hlo (T : Finset ℕ) (hT : T ∈ l) := hl T (List.mem_cons_of_mem _ hT)
    let G := (dependentOn S l).toFinset
    have hGF : G ⊆ (sumSupports A h n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T) := by
      intro T hT
      have hT' := List.mem_filter.mp (List.mem_toFinset.mp hT)
      exact mem_filter.mpr ⟨hlo T hT'.1,
        fun he => (List.nodup_cons.mp hnd).1 (he ▸ hT'.1), of_decide_eq_true hT'.2⟩
    have hstep : overlaps p U S l ≤ (∏ i ∈ S, p i) * d := by
      unfold overlaps
      have hnd' : (dependentOn S l).Nodup := (List.nodup_cons.mp hnd).2.filter _
      rw [← List.sum_toFinset (fun T => cubeMean p U (hit (S ∪ T))) hnd']
      change (∑ T ∈ G, cubeMean p U (hit (S ∪ T))) ≤ _
      calc
        _ = ∑ T ∈ G, ∏ i ∈ S ∪ T, p i := by
          apply sum_congr rfl
          intro T hT
          have ht := (mem_sumSupports.mp (mem_filter.mp (hGF hT)).1).1
          exact cubeMean_hit p ((union_subset (mem_sumSupports.mp hS).1 ht).trans hAU)
        _ ≤ ∑ T ∈ (sumSupports A h n).filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
            ∏ i ∈ S ∪ T, p i :=
          sum_le_sum_of_subset_of_nonneg hGF (fun T _ _ => prod_nonneg (fun i _ => hp i))
        _ ≤ _ := overlap_at_support A p hp hh hP hAP hPbound hS
    rw [overlapSum, List.map_cons, List.sum_cons, mul_add]
    linarith only [hstep, ih (List.nodup_cons.mp hnd).2 hlo]

private theorem discount_half (l : List (Finset ℕ)) (w : Finset ℕ) :
    discount (1 / 2) l w =
      Real.exp (-(l.countP (fun S => decide (S ⊆ w)) : ℝ) * Real.log 2) := by
  induction l with
  | nil => simp [discount]
  | cons S l ih =>
    rw [discount_cons, ih, List.countP_cons]
    by_cases hS : S ⊆ w
    · simp only [hS, decide_true, if_true, hit, mul_one, Nat.cast_add, Nat.cast_one]
      rw [show -(↑(List.countP (fun S => decide (S ⊆ w)) l) + 1 : ℝ) * Real.log 2 =
        -Real.log 2 + -(↑(List.countP (fun S => decide (S ⊆ w)) l) : ℝ) * Real.log 2 by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    · simp [hS, hit]

theorem cubeMean_too_few_supports (A U : Finset ℕ) (hAU : A ⊆ U)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {h n : ℕ} (hh : 2 ≤ h)
    {P : ℝ} (hP : 0 ≤ P) (hAP : 1 ≤ (A.card : ℝ) * P) (hPbound : ∀ i ∈ A, p i ≤ P)
    (threshold : ℝ) :
    let F := sumSupports A h n
    let μ := ∑ S ∈ F, ∏ i ∈ S, p i
    let d := (2 : ℝ) ^ h * P * (A.card * P) ^ (h - 2)
    cubeMean p U (fun w => if ((F.filter (· ⊆ w)).card : ℝ) < threshold then 1 else 0) ≤
      Real.exp (threshold * Real.log 2 - μ / 2 + d * μ / 4) := by
  let F := sumSupports A h n
  let μ := ∑ S ∈ F, ∏ i ∈ S, p i
  let d := (2 : ℝ) ^ h * P * (A.card * P) ^ (h - 2)
  change cubeMean p U (fun w => if ((F.filter (· ⊆ w)).card : ℝ) < threshold then 1 else 0) ≤
    Real.exp (threshold * Real.log 2 - μ / 2 + d * μ / 4)
  let l := F.toList
  have hl (S : Finset ℕ) (hS : S ∈ l) : S ∈ sumSupports A h n := mem_toList.mp hS
  have hsub (S : Finset ℕ) (hS : S ∈ l) : S ⊆ U := (mem_sumSupports.mp (hl S hS)).1.trans hAU
  have hprod : (l.map (fun S => ∏ i ∈ S, p i)).sum = μ := by
    rw [← List.sum_toFinset _ F.nodup_toList, Finset.toList_toFinset]
  have hμ : (l.map (fun S => cubeMean p U (hit S))).sum = μ := by
    rw [← hprod]
    exact congrArg List.sum (List.map_congr_left (fun S hS => cubeMean_hit p (hsub S hS)))
  have hΔ := overlapSum_le_supportWeight A U hAU p (fun i => (hp i).1) hh hP hAP hPbound
    l F.nodup_toList hl
  rw [hprod] at hΔ
  have hcount (w : Finset ℕ) : (F.filter (· ⊆ w)).card = l.countP (fun S => decide (S ⊆ w)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (F.nodup_toList.filter _)]
    congr 1
    ext S
    simp [l]
  have hpoint (w : Finset ℕ) :
      (if ((F.filter (· ⊆ w)).card : ℝ) < threshold then (1 : ℝ) else 0) ≤
        Real.exp (threshold * Real.log 2) * discount (1 / 2) l w := by
    rw [discount_half, ← Real.exp_add, hcount]
    split_ifs with hlt
    · rw [← Real.exp_zero, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hlt.le
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    · exact Real.exp_nonneg _
  apply (cubeMean_mono p hp U (fun w _ => hpoint w)).trans
  rw [cubeMean_smul]
  have hB := finite_janson_laplace p U hp (θ := 1 / 2) (by norm_num) (by norm_num) l hsub
  rw [hμ] at hB
  apply (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hΔ]

end OMA.S_mo_52961


open Finset Filter
open scoped Topology

namespace OMA.S_mo_52961

def harmonicData : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := harmonicData n
    (a * (n + 1) + b, b * (n + 1))

theorem harmonicData_den (n : ℕ) : 0 < (harmonicData n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (harmonicData n).2 * (n + 1)
    positivity

theorem harmonicData_value (n : ℕ) :
    (((harmonicData n).1 : ℕ) : ℝ) / (harmonicData n).2 = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonicData, harmonic_zero]
  | succ n ih =>
    have hd : (0 : ℝ) < (harmonicData n).2 := by exact_mod_cast harmonicData_den n
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ← ih]
    change (((harmonicData n).1 * (n + 1) + (harmonicData n).2 : ℕ) : ℝ) /
      ((harmonicData n).2 * (n + 1) : ℕ) = _
    push_cast
    field_simp

theorem harmonicData_primrec : Primrec harmonicData := by
  have hi : Primrec (fun x : ℕ × (ℕ × ℕ) => x.1 + 1) := Primrec.succ.comp Primrec.fst
  have hfst : Primrec (fun x : ℕ × (ℕ × ℕ) => x.2.1) := Primrec.fst.comp Primrec.snd
  have hsnd : Primrec (fun x : ℕ × (ℕ × ℕ) => x.2.2) := Primrec.snd.comp Primrec.snd
  have hp : Primrec (fun x : ℕ × (ℕ × ℕ) =>
      (x.2.1 * (x.1 + 1) + x.2.2, x.2.2 * (x.1 + 1))) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hfst hi) hsnd).pair (Primrec.nat_mul.comp hsnd hi)
  have hstep : Primrec₂ (fun (_ : ℕ) (x : ℕ × (ℕ × ℕ)) =>
      (x.2.1 * (x.1 + 1) + x.2.2, x.2.2 * (x.1 + 1))) := hp.comp Primrec.snd
  have hc : Primrec (fun a : ℕ =>
      @Nat.rec (fun _ => ℕ × ℕ) (0, 1) (fun n x => (x.1 * (n + 1) + x.2, x.2 * (n + 1))) a) :=
    Primrec.nat_rec' Primrec.id (Primrec.const (0, 1)) hstep
  refine hc.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change (let x := @Nat.rec (fun _ => ℕ × ℕ) (0, 1) (fun n (x : ℕ × ℕ) =>
      (x.1 * (n + 1) + x.2, x.2 * (n + 1))) n
      (x.1 * (n + 1) + x.2, x.2 * (n + 1))) = harmonicData (n + 1)
    rw [ih]
    rfl

theorem harmonic_mono_real : Monotone fun n : ℕ => (harmonic n : ℝ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

theorem harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simpa [harmonic_zero] using harmonic_mono_real (Nat.zero_le n)

theorem one_le_harmonic_real {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (harmonic n : ℝ) := by
  simpa [show harmonic 1 = 1 by norm_num [harmonic_succ, harmonic_zero]]
    using harmonic_mono_real hn

theorem harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := inv_le_one_of_one_le₀ hn
    linarith

noncomputable def idealCount (h n : ℕ) : ℝ :=
  ((n : ℝ) * (harmonic n : ℝ)) ^ (1 / (h : ℝ))

theorem idealCount_nonneg (h n : ℕ) : 0 ≤ idealCount h n :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (harmonic_nonneg_real n)) _

theorem idealCount_pow {h : ℕ} (hh : 0 < h) (n : ℕ) :
    idealCount h n ^ h = (n : ℝ) * (harmonic n : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  rw [idealCount, ← Real.rpow_natCast, ← Real.rpow_mul
    (mul_nonneg (Nat.cast_nonneg _) (harmonic_nonneg_real _)),
    one_div_mul_cancel hhR.ne', Real.rpow_one]

theorem idealCount_mono (h : ℕ) : Monotone (idealCount h) := by
  intro m n hmn
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (harmonic_nonneg_real _))
    (mul_le_mul (by exact_mod_cast hmn) (harmonic_mono_real hmn)
      (harmonic_nonneg_real _) (Nat.cast_nonneg _)) (by positivity)

theorem idealCount_ge_one (h : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ idealCount h n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hnR (one_le_harmonic_real hn)) (by positivity)

theorem idealCount_le (h n : ℕ) (hh : 0 < h) : idealCount h n ≤ (n : ℝ) ^ 2 := by
  cases n with
  | zero =>
    rw [idealCount, Nat.cast_zero, zero_mul,
      Real.zero_rpow (show (1 / (h : ℝ)) ≠ 0 by positivity)]
    norm_num
  | succ n =>
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hH := harmonic_le_nat (n + 1)
    push_cast at hH
    simp only [idealCount, Nat.cast_succ]
    calc
      _ ≤ ((n + 1 : ℝ) ^ 2) ^ (1 / (h : ℝ)) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (harmonic_nonneg_real _))
          (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hH (by positivity))
          (by positivity)
      _ ≤ ((n + 1 : ℝ) ^ 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hn)
          (by simpa using one_div_le_one_div_of_le zero_lt_one hhR)
      _ = _ := Real.rpow_one _

def approxDen (n : ℕ) : ℕ := (n + 1) * (n + 1)

theorem approxDen_pos (n : ℕ) : 0 < approxDen n := by unfold approxDen; positivity

def approxNum (h n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun a => a ^ h * (harmonicData n).2 ≤ approxDen n ^ h * n * (harmonicData n).1)
    (approxDen n * (n * n + 1))

noncomputable def approxCount (h n : ℕ) : ℝ := (approxNum h n : ℝ) / approxDen n

theorem approxDen_primrec : Primrec approxDen := Primrec.nat_mul.comp Primrec.succ Primrec.succ

theorem primrec_nat_exp : Primrec₂ (fun b e : ℕ => b ^ e) := by
  have hstep : Primrec₂ (fun (b : ℕ) (p : ℕ × ℕ) => p.2 * b) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hc : Primrec (fun x : ℕ × ℕ =>
      @Nat.rec (fun _ => ℕ) 1 (fun _ y => y * x.1) x.2) := Primrec.nat_rec (Primrec.const 1) hstep
  exact hc.of_eq (fun x => by
    rcases x with ⟨b, e⟩
    change @Nat.rec (fun _ => ℕ) 1 (fun _ y => y * b) e = b ^ e
    induction e with
    | zero => rfl
    | succ e ih => exact congrArg (· * b) ih)

theorem approxNum_primrec (h : ℕ) : Primrec (approxNum h) := by
  let hm := approxDen_primrec
  let hH₁ := Primrec.fst.comp harmonicData_primrec
  let hH₂ := Primrec.snd.comp harmonicData_primrec
  have hb : Primrec (fun n : ℕ => approxDen n * (n * n + 1)) :=
    Primrec.nat_mul.comp hm (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id Primrec.id))
  have hR : Primrec (fun n : ℕ => approxDen n ^ h * n * (harmonicData n).1) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (primrec_nat_exp.comp hm (Primrec.const h)) Primrec.id) hH₁
  apply Primrec.nat_findGreatest hb
  exact Primrec.nat_le.comp
    (Primrec.nat_mul.comp (primrec_nat_exp.comp Primrec.snd (Primrec.const h))
      (hH₂.comp Primrec.fst)) (hR.comp Primrec.fst)

private theorem approx_condition {h n a : ℕ} (hh : 0 < h) :
    a ^ h * (harmonicData n).2 ≤ approxDen n ^ h * n * (harmonicData n).1 ↔
      (a : ℝ) / approxDen n ≤ idealCount h n := by
  have hd : (0 : ℝ) < approxDen n := by exact_mod_cast approxDen_pos n
  have hH : (0 : ℝ) < (harmonicData n).2 := by exact_mod_cast harmonicData_den n
  rw [← pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) hd.le)
    (idealCount_nonneg _ _) (Nat.ne_of_gt hh), div_pow, idealCount_pow hh,
    ← harmonicData_value]
  have hcast :
      ((a ^ h * (harmonicData n).2 : ℕ) : ℝ) ≤
          ((approxDen n ^ h * n * (harmonicData n).1 : ℕ) : ℝ) ↔
          a ^ h * (harmonicData n).2 ≤ approxDen n ^ h * n * (harmonicData n).1 := by
    exact_mod_cast (Iff.rfl :
      (a ^ h * (harmonicData n).2 ≤ approxDen n ^ h * n * (harmonicData n).1) ↔ _)
  rw [← hcast]
  push_cast
  rw [div_le_iff₀ (pow_pos hd _)]
  rw [← mul_div_assoc]
  rw [div_mul_eq_mul_div, le_div_iff₀ hH]
  ring_nf

theorem approxCount_bounds {h : ℕ} (hh : 0 < h) (n : ℕ) :
    approxCount h n ≤ idealCount h n ∧
      idealCount h n < approxCount h n + 1 / (approxDen n : ℝ) := by
  let D := approxDen n
  let cap := D * (n * n + 1)
  let P (a : ℕ) := a ^ h * (harmonicData n).2 ≤ D ^ h * n * (harmonicData n).1
  have hd : (0 : ℝ) < D := by exact_mod_cast approxDen_pos n
  have h0 : P 0 := (approx_condition hh).2 (by simpa using idealCount_nonneg h n)
  have ha : P (approxNum h n) := Nat.findGreatest_spec (Nat.zero_le cap) h0
  have hap := (approx_condition hh).1 ha
  refine ⟨hap, ?_⟩
  have hcap : ¬ P cap := by
    intro hb
    have hx := (approx_condition hh).1 hb
    change (cap : ℝ) / D ≤ idealCount h n at hx
    have hcapval : (cap : ℝ) / D = (n : ℝ) ^ 2 + 1 := by
      dsimp [cap]
      push_cast
      rw [mul_comm, mul_div_cancel_right₀ _ hd.ne', pow_two]
    rw [hcapval] at hx
    linarith [idealCount_le h n hh]
  have ham : approxNum h n ≤ cap := Nat.findGreatest_le cap
  have hal : approxNum h n < cap := lt_of_le_of_ne ham (fun e => hcap (e ▸ ha))
  have hnext : ¬ P (approxNum h n + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hal
  have ht := lt_of_not_ge (fun h => hnext ((approx_condition hh).2 h))
  push_cast at ht
  simpa only [add_div, approxCount] using ht

theorem idealCount_succ_bounds {h : ℕ} (hh : 0 < h) (n : ℕ) :
    idealCount h (n + 1) / ((h : ℝ) * (n + 1)) ≤
      idealCount h (n + 1) - idealCount h n ∧
    idealCount h (n + 1) - idealCount h n ≤
      2 * idealCount h (n + 1) / (n + 1) := by
  let x := idealCount h (n + 1)
  let y := idealCount h n
  let H : ℝ := harmonic (n + 1)
  have hy : 0 ≤ y := idealCount_nonneg _ _
  have hyx : y ≤ x := idealCount_mono h (Nat.le_succ n)
  have hx1 : 1 ≤ x := idealCount_ge_one h (by omega)
  have hx : 0 < x := by linarith
  have hH : 1 ≤ H := one_le_harmonic_real (by omega)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hxp : x ^ h = (n + 1 : ℝ) * H := by
    simpa [x, H] using idealCount_pow hh (n + 1)
  have hyp : y ^ h = (n : ℝ) * (H - ((n : ℝ) + 1)⁻¹) := by
    rw [idealCount_pow hh]
    dsimp [H]
    simp [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  have hdiff : x ^ h - y ^ h = H + n / ((n : ℝ) + 1) := by
    rw [hxp, hyp, div_eq_mul_inv]
    ring
  let S := ∑ i ∈ range h, x ^ i * y ^ (h - 1 - i)
  have heq : S * (x - y) = x ^ h - y ^ h := geom_sum₂_mul x y h
  have hlo : x ^ (h - 1) ≤ S := by
    have hlast : h - 1 ∈ range h := mem_range.mpr (by omega)
    have ht := single_le_sum (f := fun i => x ^ i * y ^ (h - 1 - i))
      (fun _ _ => by positivity) hlast
    simpa using ht
  have hhi : S ≤ (h : ℝ) * x ^ (h - 1) := by
    calc
      _ ≤ ∑ i ∈ range h, x ^ (h - 1) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ x ^ i * x ^ (h - 1 - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx _) (by positivity)
          _ = _ := by
            rw [← pow_add]
            congr 1
            have := mem_range.mp hi
            omega
      _ = _ := by simp
  have hc : x ^ h = x ^ (h - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hcancel : (n + 1 : ℝ) * H = x ^ (h - 1) * x := hxp.symm.trans hc
  have ht₁ : H ≤ ((h : ℝ) * x ^ (h - 1)) * (x - y) := by
    have hd := mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hyx)
    rw [heq, hdiff] at hd
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (n : ℝ) / (n + 1))).trans hd
  have ht₂ : x ^ (h - 1) * (x - y) ≤ 2 * H := by
    have hd := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hyx)
    rw [heq, hdiff] at hd
    have hn' : (n : ℝ) / (n + 1) ≤ 1 :=
      (div_le_one hn).mpr (by linarith)
    linarith
  change x / ((h : ℝ) * (n + 1)) ≤ x - y ∧ x - y ≤ 2 * x / (n + 1)
  constructor
  · apply (div_le_iff₀ (mul_pos hhR hn)).mpr
    apply (mul_le_mul_iff_right₀ (pow_pos hx (h - 1))).mp
    nlinarith only [mul_le_mul_of_nonneg_left ht₁ hn.le, hcancel]
  · apply (le_div_iff₀ hn).mpr
    apply (mul_le_mul_iff_right₀ (pow_pos hx (h - 1))).mp
    nlinarith only [mul_le_mul_of_nonneg_left ht₂ hn.le, hcancel]

theorem log_nat_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem harmonic_atTop : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ log_nat_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) _).trans
    (log_add_one_le_harmonic n)
  exact_mod_cast Nat.le_succ n

theorem harmonic_pow_div_limit (r : ℕ) :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) ^ r / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ r / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' (g := fun n : ℕ => (2 : ℝ) ^ r * (Real.log (n : ℝ) ^ r / n))
  · exact Eventually.of_forall fun n =>
      div_nonneg (pow_nonneg (harmonic_nonneg_real n) _) (Nat.cast_nonneg _)
  · filter_upwards [log_nat_atTop.eventually_ge_atTop 1] with n hn
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (harmonic_nonneg_real n)
      (by linarith [harmonic_le_one_add_log n]) _) (Nat.cast_nonneg _)
  · simpa using hlog.const_mul ((2 : ℝ) ^ r)

theorem idealCount_div_nat_limit {h : ℕ} (hh : 2 ≤ h) :
    Tendsto (fun n : ℕ => idealCount h n / (n : ℝ)) atTop (𝓝 0) := by
  have hh0 : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hp : Tendsto (fun n : ℕ => (idealCount h n / (n : ℝ)) ^ h) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n => (harmonic n : ℝ) / n)
    · exact Eventually.of_forall fun n =>
        pow_nonneg (div_nonneg (idealCount_nonneg _ _) (Nat.cast_nonneg _)) _
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hexp : h - 1 + 1 = h := Nat.sub_add_cancel (by omega)
      rw [div_pow, idealCount_pow hh0, ← hexp, pow_succ']
      change (n : ℝ) * (harmonic n : ℝ) / ((n : ℝ) * (n : ℝ) ^ (h - 1)) ≤ _
      rw [mul_div_mul_left _ _ hn0.ne']
      exact div_le_div_of_nonneg_left (harmonic_nonneg_real n) hn0
        (le_self_pow₀ hnR (by omega : h - 1 ≠ 0))
    · simpa using harmonic_pow_div_limit 1
  let u : ℝ := 1 / (h : ℝ)
  have hu : 0 < u := one_div_pos.mpr hhR
  have hc := (Real.continuousAt_rpow_const 0 u (Or.inr hu.le)).tendsto.comp hp
  rw [Real.zero_rpow hu.ne'] at hc
  refine hc.congr (fun n => ?_)
  dsimp [Function.comp_def]
  rw [← Real.rpow_natCast_mul
    (div_nonneg (idealCount_nonneg _ _) (Nat.cast_nonneg _)),
    mul_one_div_cancel hhR.ne', Real.rpow_one]

theorem idealCount_atTop {h : ℕ} (hh : 0 < h) : Tendsto (idealCount h) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((max a 0) ^ h)] with n hn ha
  apply (le_max_left a 0).trans
  apply (pow_le_pow_iff_left₀ (le_max_right a 0) (idealCount_nonneg _ _) (Nat.ne_of_gt hh)).mp
  rw [idealCount_pow hh]
  exact ha.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_harmonic_real hn))

theorem idealCount_growth_ratio {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => idealCount h n / growth h n) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_nat_atTop
  have hH : Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
    have h := (Real.tendsto_harmonic_sub_log.mul hInv).add_const 1
    simp only [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    field_simp
    <;> ring
  let u : ℝ := 1 / (h : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h := (Real.continuousAt_rpow_const 1 u (Or.inr hu)).tendsto.comp hH
  rw [Real.one_rpow] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  change ((harmonic n : ℝ) / Real.log n) ^ u =
    ((n : ℝ) * (harmonic n : ℝ)) ^ u / ((n : ℝ) * Real.log n) ^ u
  rw [← Real.div_rpow (mul_nonneg hn0.le (harmonic_nonneg_real n)) (mul_nonneg hn0.le hlog),
    mul_div_mul_left _ _ hn0.ne']

def probabilityDen (n : ℕ) : ℕ := approxDen n * approxDen (n - 1)

def probabilityNum (h K n : ℕ) : ℕ :=
  min (probabilityDen n)
    (K * (approxNum h n * approxDen (n - 1) - approxNum h (n - 1) * approxDen n))

noncomputable def probability (h K n : ℕ) : ℝ := (probabilityNum h K n : ℝ) / probabilityDen n

theorem probabilityDen_pos (n : ℕ) : 0 < probabilityDen n := by
  exact Nat.mul_pos (approxDen_pos _) (approxDen_pos _)

theorem probability_nonneg_le (h K n : ℕ) :
    0 ≤ probability h K n ∧ probability h K n ≤ 1 := by
  have hd : (0 : ℝ) < probabilityDen n := by exact_mod_cast probabilityDen_pos n
  refine ⟨by unfold probability; positivity, (div_le_one hd).mpr ?_⟩
  exact_mod_cast min_le_left (probabilityDen n) _

theorem probabilityDen_primrec : Primrec probabilityDen :=
  Primrec.nat_mul.comp approxDen_primrec
    (approxDen_primrec.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))

theorem probabilityNum_primrec (h K : ℕ) : Primrec (probabilityNum h K) := by
  let hprev : Primrec (fun n : ℕ => n - 1) := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  let hA := approxNum_primrec h
  let hD := approxDen_primrec
  exact Primrec.nat_min.comp probabilityDen_primrec
    (Primrec.nat_mul.comp (Primrec.const K) (Primrec.nat_sub.comp
      (Primrec.nat_mul.comp hA (hD.comp hprev)) (Primrec.nat_mul.comp (hA.comp hprev) hD)))

theorem approxCount_diff_bounds {h n : ℕ} (hh : 0 < h) (hn : 2 * h ≤ n) :
    idealCount h n / (2 * (h : ℝ) * (n : ℝ)) ≤ approxCount h n - approxCount h (n - 1) ∧
    approxCount h n - approxCount h (n - 1) ≤ 3 * (idealCount h n / (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hpredR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn'
  have hscale : 2 * (h : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 1 ≤ idealCount h n := idealCount_ge_one h (by omega)
  have hdiff := idealCount_succ_bounds hh (n - 1)
  rw [hn', hpredR] at hdiff
  obtain ⟨hnlo, hnhi⟩ := approxCount_bounds hh n
  obtain ⟨hplo, hphi⟩ := approxCount_bounds hh (n - 1)
  have hd₀ : (0 : ℝ) < approxDen n := by exact_mod_cast approxDen_pos n
  have hd : (n : ℝ) ^ 2 ≤ approxDen n := by
    simp [approxDen, pow_two]
    gcongr
    all_goals linarith
  have hdp : (approxDen (n - 1) : ℝ) = (n : ℝ) ^ 2 := by
    simp [approxDen, hn', pow_two]
  have he : 1 / ((n : ℝ) ^ 2) ≤ idealCount h n / (2 * (h : ℝ) * (n : ℝ)) := by
    have hw : 1 / ((n : ℝ) ^ 2) ≤ 1 / (2 * (h : ℝ) * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by rw [pow_two]; gcongr)
    exact hw.trans (div_le_div_of_nonneg_right hg (by positivity))
  have he₀ : 1 / (approxDen n : ℝ) ≤
      idealCount h n / (2 * (h : ℝ) * (n : ℝ)) :=
    (one_div_le_one_div_of_le (by positivity) hd).trans he
  have hep : 1 / (approxDen (n - 1) : ℝ) ≤ idealCount h n / n := by
    rw [hdp]
    refine (one_div_le_one_div_of_le hnR ?_).trans (div_le_div_of_nonneg_right hg hnR.le)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    exact le_self_pow₀ hn1 (by decide)
  have htwo : idealCount h n / ((h : ℝ) * n) =
      2 * (idealCount h n / (2 * (h : ℝ) * n)) := by ring
  rw [htwo] at hdiff
  constructor
  · linarith only [hdiff.1, hnhi, hplo, he₀]
  · rw [mul_div_assoc] at hdiff
    linarith only [hdiff.2, hnlo, hphi, hep]

theorem probability_of_diff {h K n : ℕ}
    (hn : approxCount h (n - 1) ≤ approxCount h n)
    (hp : (K : ℝ) * (approxCount h n - approxCount h (n - 1)) ≤ 1) :
    probability h K n = (K : ℝ) * (approxCount h n - approxCount h (n - 1)) := by
  have hd : (0 : ℝ) < approxDen n := by exact_mod_cast approxDen_pos n
  have hdp : (0 : ℝ) < approxDen (n - 1) := by exact_mod_cast approxDen_pos (n - 1)
  have ht : approxNum h (n - 1) * approxDen n ≤ approxNum h n * approxDen (n - 1) := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (div_le_div_iff₀ hdp hd).mp hn
  let z := K * (approxNum h n * approxDen (n - 1) - approxNum h (n - 1) * approxDen n)
  have hq : (z : ℝ) / probabilityDen n =
      (K : ℝ) * (approxCount h n - approxCount h (n - 1)) := by
    dsimp [z, probabilityDen, approxCount]
    rw [Nat.cast_mul, Nat.cast_sub ht]
    push_cast
    field_simp
  have hle : z ≤ probabilityDen n := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hp' := (div_le_one (show (0 : ℝ) < probabilityDen n by
      exact_mod_cast probabilityDen_pos n)).mp (hq.le.trans hp)
    exact hp'
  show ((min (probabilityDen n) z : ℕ) : ℝ) / probabilityDen n = _
  rw [min_eq_right hle, hq]

theorem probability_eventually {h : ℕ} (hh : 2 ≤ h) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (K : ℝ) * (idealCount h n / (2 * (h : ℝ) * n)) ≤ probability h K n ∧
      probability h K n ≤ (3 * (K : ℝ)) * (idealCount h n / n) ∧
      probability h K n = (K : ℝ) * (approxCount h n - approxCount h (n - 1)) := by
  have hzero : Tendsto (fun n => (3 * (K : ℝ)) * (idealCount h n / n)) atTop (𝓝 0) := by
    simpa using (idealCount_div_nat_limit hh).const_mul (3 * (K : ℝ))
  filter_upwards [eventually_ge_atTop (2 * h), hzero.eventually_lt_const zero_lt_one] with n hn hp
  obtain ⟨hl, hu⟩ := approxCount_diff_bounds (by omega : 0 < h) hn
  have hdiff : approxCount h (n - 1) ≤ approxCount h n := by
    have hva : 0 ≤ idealCount h n / (2 * (h : ℝ) * n) :=
      div_nonneg (idealCount_nonneg _ _) (by positivity)
    exact sub_nonneg.mp (hva.trans hl)
  have hhi : (K : ℝ) * (approxCount h n - approxCount h (n - 1)) ≤
      (3 * (K : ℝ)) * (idealCount h n / n) := by
    have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) K)
    nlinarith only [hu']
  have he := probability_of_diff (K := K) hdiff (hhi.trans hp.le)
  exact ⟨he ▸ mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _), he ▸ hhi, he⟩

noncomputable def meanCount (h K n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, probability h K j

theorem meanCount_ratio {h : ℕ} (hh : 2 ≤ h) (K : ℕ) :
    Tendsto (fun n => meanCount h K n / idealCount h n) atTop (𝓝 (K : ℝ)) := by
  have hh0 : 0 < h := by omega
  obtain ⟨N, hN⟩ := eventually_atTop.mp (probability_eventually hh K)
  let b := meanCount h K N - K * approxCount h N
  have heq (n : ℕ) (hn : N ≤ n) : meanCount h K n = K * approxCount h n + b := by
    induction n with
    | zero =>
      have hz : N = 0 := by omega
      simp [b, hz]
    | succ n ih =>
      by_cases hn' : N ≤ n
      · have hs := (hN (n + 1) hn).2.2
        rw [Nat.add_sub_cancel] at hs
        rw [meanCount, sum_Icc_succ_top (by omega), ← meanCount, ih hn', hs]
        ring
      · have he : n + 1 = N := by omega
        rw [he]
        dsimp [b]
        ring
  have hinv : Tendsto (fun n => (idealCount h n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (idealCount_atTop hh0)
  have hsmall : Tendsto (fun n => (idealCount h n - approxCount h n) / idealCount h n)
      atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n => (idealCount h n)⁻¹)
    · exact Eventually.of_forall fun n =>
        div_nonneg (sub_nonneg.mpr (approxCount_bounds hh0 n).1) (idealCount_nonneg _ _)
    · apply Eventually.of_forall
      intro n
      rw [← one_div]
      apply div_le_div_of_nonneg_right _ (idealCount_nonneg _ _)
      have hp : (1 : ℝ) ≤ approxDen n := by exact_mod_cast approxDen_pos n
      have hx := (div_le_one (show (0 : ℝ) < approxDen n by positivity)).mpr hp
      linarith only [(approxCount_bounds hh0 n).2, hx]
    · exact hinv
  have happrox : Tendsto (fun n => approxCount h n / idealCount h n) atTop (𝓝 1) := by
    have hs := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsmall
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hg : idealCount h n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (idealCount_ge_one h hn))
    field_simp
    <;> ring
  have hs := (happrox.const_mul (K : ℝ)).add (hinv.const_mul b)
  rw [mul_one, mul_zero, add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [heq n hn, add_div, mul_div_assoc, div_eq_mul_inv]
  rfl

theorem harmonic_gap_bound {j n : ℕ} (hjn : j ≤ n) :
    (harmonic n : ℝ) - (harmonic j : ℝ) ≤ ((n - j : ℕ) : ℝ) / (j + 1 : ℝ) := by
  have hsub : Icc 1 j ⊆ Icc 1 n := fun _ hi =>
    mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hjn⟩
  have he (k : ℕ) : (harmonic k : ℝ) = ∑ i ∈ Icc 1 k, ((i : ℝ)⁻¹) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have hsum := sum_sdiff (f := fun i : ℕ => ((i : ℝ)⁻¹)) hsub
  have hc : ((Icc 1 n) \ (Icc 1 j)).card = n - j := by
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
    omega
  rw [he n, he j, ← hsum, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ (Icc 1 n) \ (Icc 1 j), (1 / ((j : ℝ) + 1)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hin, hni⟩ := mem_sdiff.mp hi
      have hji : j + 1 ≤ i := by
        have hi1 := (mem_Icc.mp hin).1
        by_contra! h
        exact hni (mem_Icc.mpr ⟨hi1, by omega⟩)
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hji)
    _ = _ := by
      simp only [sum_const, hc, nsmul_eq_mul]
      ring

theorem probability_scale {h : ℕ} (hh : 2 ≤ h) (K c : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n → n ≤ c * j →
      ((K : ℝ) / (4 * h * c)) * (idealCount h n / n) ≤ probability h K j ∧
        probability h K j ≤ (3 * (K : ℝ) * c) * (idealCount h n / n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (probability_eventually hh K)
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hh0 : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hc0 : (0 : ℝ) < c := by linarith
  filter_upwards [eventually_ge_atTop (c * max 1 N),
    harmonic_atTop.eventually_ge_atTop (2 * (c : ℝ))] with n hn hH j hjn hnj
  have hj : max 1 N ≤ j := by
    have hp : 0 < c := by omega
    exact Nat.le_of_mul_le_mul_left (hn.trans hnj) hp
  have hj1 : 1 ≤ j := (le_max_left _ _).trans hj
  have hJN : N ≤ j := (le_max_right _ _).trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hj1.trans hjn)
  have hjnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hnjR : (n : ℝ) ≤ c * (j : ℝ) := by exact_mod_cast hnj
  have hHg := harmonic_gap_bound hjn
  have hgap : (harmonic n : ℝ) - (harmonic j : ℝ) ≤ c := by
    apply hHg.trans
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    rw [Nat.cast_sub hjn]
    nlinarith only [hnjR, hjR.le, hc0.le]
  have hHj : (harmonic n : ℝ) ≤ 2 * (harmonic j : ℝ) := by linarith only [hH, hgap]
  have hg₁ : idealCount h n ≤ (2 * (c : ℝ)) * idealCount h j := by
    apply (pow_le_pow_iff_left₀ (idealCount_nonneg _ _) (by
      exact mul_nonneg (by positivity) (idealCount_nonneg _ _)) (Nat.ne_of_gt hh0)).mp
    rw [mul_pow, idealCount_pow hh0, idealCount_pow hh0]
    calc
      _ ≤ (c * (j : ℝ)) * (2 * (harmonic j : ℝ)) :=
        mul_le_mul hnjR hHj (harmonic_nonneg_real _) (by positivity)
      _ = (2 * (c : ℝ)) * ((j : ℝ) * (harmonic j : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega))
        (mul_nonneg hjR.le (harmonic_nonneg_real _))
  have hg₂ := idealCount_mono h hjn
  obtain ⟨hlo, hhi, _⟩ := hN j hJN
  constructor
  · apply le_trans _ hlo
    rw [← mul_div_assoc, ← div_div, ← div_div]
    -- Compare the normalized counts and then clear the fixed constants.
    have hg : idealCount h n / (2 * (c : ℝ)) ≤ idealCount h j :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hg₁])
    have hdiv : (idealCount h n / n) / (2 * (c : ℝ)) ≤ idealCount h j / j := by
      rw [div_right_comm]
      exact (div_le_div_of_nonneg_right hg hnR.le).trans
        (div_le_div_of_nonneg_left (idealCount_nonneg _ _) hjR hjnR)
    calc
      _ = ((K : ℝ) / (2 * h)) * ((idealCount h n / n) / (2 * c)) := by ring
      _ ≤ ((K : ℝ) / (2 * h)) * (idealCount h j / j) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by ring
  · apply hhi.trans
    have hratio : idealCount h j / j ≤ (c : ℝ) * (idealCount h n / n) := by
      apply (div_le_iff₀ hjR).mpr
      rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hnR]
      exact (mul_le_mul_of_nonneg_right hg₂ hnR.le).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hnjR (idealCount_nonneg h n)])
    nlinarith only [mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 3 * K by positivity)]

end OMA.S_mo_52961


open Finset

namespace OMA.S_mo_52961

def IsMatching {α : Type} (M : Finset (Finset α)) : Prop :=
  ∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T

theorem matching_cover {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (hpos : ∀ S ∈ F, S.Nonempty) :
    ∃ M ⊆ F, IsMatching M ∧ ∀ S ∈ F, ∃ x ∈ S, x ∈ M.biUnion id := by
  classical
  let fam := F.powerset.filter IsMatching
  have hempty : ∅ ∈ fam := by simp [fam, IsMatching]
  obtain ⟨M, hM, hmax⟩ := exists_max_image fam card ⟨∅, hempty⟩
  have hMF : M ⊆ F := mem_powerset.mp (mem_filter.mp hM).1
  have hMd : IsMatching M := (mem_filter.mp hM).2
  refine ⟨M, hMF, hMd, ?_⟩
  intro S hS
  by_contra! h
  have hdisj (T : Finset α) (hT : T ∈ M) : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    exact h x hx (mem_biUnion.mpr ⟨T, hT, hxT⟩)
  have hSM : S ∉ M := by
    intro hs
    obtain ⟨x, hx⟩ := hpos S hS
    exact Finset.disjoint_left.mp (hdisj S hs) hx hx
  have hdim : IsMatching (insert S M) := by
    intro T hT U hU hTU
    obtain rfl | ht := mem_insert.mp hT
    · obtain rfl | hu := mem_insert.mp hU
      · exact (hTU rfl).elim
      · exact hdisj U hu
    · obtain rfl | hu := mem_insert.mp hU
      · exact (hdisj T ht).symm
      · exact hMd T ht U hu hTU
  have hbig : insert S M ∈ fam := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hS hMF), hdim⟩
  have hc := hmax _ hbig
  rw [card_insert_of_notMem hSM] at hc
  omega

noncomputable def weightedSupports (B : Set ℕ) (h s n : ℕ) : Finset (Finset ℕ) :=
  open Classical in ((range (n + 1)).powersetCard s).filter (fun S =>
    (∀ x ∈ S, x ∈ B) ∧
      ∃ w : ℕ → ℕ, (∀ x ∈ S, 0 < w x ∧ w x ≤ h) ∧ (∑ x ∈ S, w x * x) = n)

theorem mem_weightedSupports {B : Set ℕ} {h s n : ℕ} {S : Finset ℕ} :
    S ∈ weightedSupports B h s n ↔ S.card = s ∧ (∀ x ∈ S, x ∈ B) ∧
      ∃ w : ℕ → ℕ, (∀ x ∈ S, 0 < w x ∧ w x ≤ h) ∧ (∑ x ∈ S, w x * x) = n := by
  classical
  constructor
  · intro hS
    exact ⟨(mem_powersetCard.mp (mem_filter.mp hS).1).2, (mem_filter.mp hS).2⟩
  · rintro ⟨hcard, hB, w, hw, hsum⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hcard⟩, hB, w, hw, hsum⟩
    intro x hx
    have hl : x ≤ w x * x := Nat.le_mul_of_pos_left _ (hw x hx).1
    have hr := single_le_sum (f := fun k => w k * k) (fun _ _ => Nat.zero_le _) hx
    rw [hsum] at hr
    exact mem_range.mpr (Nat.lt_succ_of_le (hl.trans hr))

theorem weightedSupports_zero (B : Set ℕ) (h n : ℕ) :
    (weightedSupports B h 0 n).card ≤ 1 := by
  apply le_trans _ (show ({∅} : Finset (Finset ℕ)).card ≤ 1 by simp)
  apply card_le_card
  intro S hs
  have hS := (mem_weightedSupports.mp hs).1
  simpa using card_eq_zero.mp hS

theorem weightedSupports_cover_bound (B : Set ℕ) (h s n : ℕ) (H : Finset ℕ)
    (hH : ∀ S ∈ weightedSupports B h (s + 1) n, ∃ x ∈ S, x ∈ H)
    (k : ℕ) (hk : ∀ m, (weightedSupports B h s m).card ≤ k) :
    (weightedSupports B h (s + 1) n).card ≤ H.card * (h * k) := by
  classical
  let F := weightedSupports B h (s + 1) n
  let label (S : ↥F) : ↥H :=
    ⟨(hH S.val S.property).choose, (hH S.val S.property).choose_spec.2⟩
  have hl (S : ↥F) : (label S).val ∈ S.val := (hH S.val S.property).choose_spec.1
  let weight (S : ↥F) : ℕ → ℕ := (mem_weightedSupports.mp S.property).2.2.choose
  have hw (S : ↥F) := (mem_weightedSupports.mp S.property).2.2.choose_spec
  let coeff (S : ↥F) : ↥(Icc 1 h) :=
    ⟨weight S (label S).val, mem_Icc.mpr ((hw S).1 _ (hl S))⟩
  let tailSum (x : ↥H) (d : ↥(Icc 1 h)) := n - d.val * x.val
  let pack (S : ↥F) : Σ x : ↥H, Σ d : ↥(Icc 1 h),
      ↥(weightedSupports B h s (tailSum x d)) := by
    refine ⟨label S, coeff S, ⟨S.val.erase (label S).val, mem_weightedSupports.mpr ?_⟩⟩
    obtain ⟨hcard, hB, _⟩ := mem_weightedSupports.mp S.property
    refine ⟨?_, fun x hx => hB x (mem_of_mem_erase hx), weight S,
      fun x hx => (hw S).1 x (mem_of_mem_erase hx), ?_⟩
    · rw [card_erase_of_mem (hl S), hcard]
      omega
    · have hh := sum_erase_add S.val (fun x => weight S x * x) (hl S)
      rw [(hw S).2] at hh
      change (∑ x ∈ S.val.erase (label S).val, weight S x * x) =
        n - weight S (label S).val * (label S).val
      omega
  have hinj : Function.Injective pack := by
    intro S T he
    apply Subtype.ext
    have hv := congrArg (fun x : Σ X : ↥H, Σ d : ↥(Icc 1 h),
      ↥(weightedSupports B h s (tailSum X d)) => insert x.1.val x.2.2.val) he
    change insert (label S).val (S.val.erase (label S).val) =
      insert (label T).val (T.val.erase (label T).val) at hv
    rwa [insert_erase (hl S), insert_erase (hl T)] at hv
  have hc : Fintype.card ↥F ≤ Fintype.card
      (Σ x : ↥H, Σ d : ↥(Icc 1 h), ↥(weightedSupports B h s (tailSum x d))) :=
    Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  apply hc.trans
  calc
    _ = ∑ x : ↥H, ∑ d : ↥(Icc 1 h), (weightedSupports B h s (tailSum x d)).card := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe]
    _ ≤ ∑ _x : ↥H, ∑ _d : ↥(Icc 1 h), k :=
      sum_le_sum (fun x _ => sum_le_sum (fun d _ => hk (tailSum x d)))
    _ = _ := by simp [Nat.card_Icc]

theorem weightedSupports_matching_bound (B : Set ℕ) (h s n D : ℕ)
    (hM : ∀ M ⊆ weightedSupports B h (s + 1) n, IsMatching M → M.card ≤ D)
    (k : ℕ) (hk : ∀ m, (weightedSupports B h s m).card ≤ k) :
    (weightedSupports B h (s + 1) n).card ≤ ((s + 1) * D) * (h * k) := by
  let F := weightedSupports B h (s + 1) n
  have hpos (S : Finset ℕ) (hS : S ∈ F) : S.Nonempty := by
    apply card_pos.mp
    rw [(mem_weightedSupports.mp hS).1]
    omega
  obtain ⟨M, hm, hd, hcover⟩ := matching_cover F hpos
  have hcard : (M.biUnion id).card ≤ (s + 1) * D := by
    calc
      _ ≤ ∑ T ∈ M, T.card := card_biUnion_le
      _ = ∑ _T ∈ M, (s + 1) := by
        apply sum_congr rfl
        intro T ht
        exact (mem_weightedSupports.mp (hm ht)).1
      _ = (s + 1) * M.card := by
        simp only [sum_const, nsmul_eq_mul]
        exact Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (hM M hm hd)
  exact (weightedSupports_cover_bound B h s n _ hcover k hk).trans
    (Nat.mul_le_mul_right _ hcard)

theorem weightedSupports_matching_patch (B : Set ℕ) (T : Finset ℕ) (h s n D : ℕ)
    (hM : ∀ M ⊆ weightedSupports B h s n, IsMatching M → M.card ≤ D) :
    ∀ M ⊆ weightedSupports (B ∪ T) h s n, IsMatching M → M.card ≤ D + T.card := by
  classical
  intro M hm hmatch
  let fresh := M.filter (fun S => ¬ ∀ x ∈ S, x ∈ B)
  let old := M.filter (fun S => ∀ x ∈ S, x ∈ B)
  have hold : old.card ≤ D := by
    apply hM old
    · intro S hS
      obtain ⟨hsm, hsB⟩ := mem_filter.mp hS
      obtain ⟨hcard, _, hw⟩ := mem_weightedSupports.mp (hm hsm)
      exact mem_weightedSupports.mpr ⟨hcard, hsB, hw⟩
    · intro S hS U hU hSU
      exact hmatch _ (mem_filter.mp hS).1 _ (mem_filter.mp hU).1 hSU
  have hnew (S : ↥fresh) : ∃ x ∈ S.val, x ∈ T := by
    have h := (mem_filter.mp S.property).2
    push Not at h
    obtain ⟨x, hx, hb⟩ := h
    have hS := (mem_weightedSupports.mp (hm (mem_filter.mp S.property).1)).2.1 x hx
    exact ⟨x, hx, hS.resolve_left hb⟩
  let pick (S : ↥fresh) : ↥T := ⟨(hnew S).choose, (hnew S).choose_spec.2⟩
  have hpick : Function.Injective pick := by
    intro S U he
    apply Subtype.ext
    by_contra! hne
    have hd := hmatch _ (mem_filter.mp S.property).1 _ (mem_filter.mp U.property).1 hne
    have he' : (pick S).val = (pick U).val := congrArg Subtype.val he
    have hu : (pick U).val ∈ U.val := (hnew U).choose_spec.1
    rw [← he'] at hu
    exact Finset.disjoint_left.mp hd (hnew S).choose_spec.1 hu
  have hfresh : fresh.card ≤ T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hpick
  have ht : old.card + fresh.card = M.card := by
    exact card_filter_add_card_filter_not (s := M) (p := fun S => ∀ x ∈ S, x ∈ B)
  omega

theorem representations_le_weightedSupports (B : Set ℕ) (h n : ℕ) :
    representations B h n ≤ h ^ h * ∑ s : Fin (h + 1), (weightedSupports B h s n).card := by
  classical
  let source : Finset (Fin h → Fin (n + 1)) :=
    univ.filter (fun f => Monotone f ∧ (∀ i, (f i).val ∈ B) ∧ (∑ i, (f i).val) = n)
  let v (f : ↥source) (i : Fin h) := (f.val i).val
  let supp (f : ↥source) := univ.image (v f)
  have hv (f : ↥source) (i : Fin h) : v f i ∈ supp f := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hcard (f : ↥source) : (supp f).card ≤ h :=
    card_image_le.trans (by simp)
  let size (f : ↥source) : Fin (h + 1) := ⟨(supp f).card, Nat.lt_succ_of_le (hcard f)⟩
  have hgood (f : ↥source) : supp f ∈ weightedSupports B h (size f).val n := by
    let w (x : ℕ) := (univ.filter (fun i : Fin h => v f i = x)).card
    have hm := (mem_filter.mp f.property).2
    refine mem_weightedSupports.mpr ⟨rfl, ?_, w, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hm.2.1 i
    · intro x hx
      obtain ⟨i, _, hi⟩ := mem_image.mp hx
      exact ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩,
        (card_le_univ _).trans_eq (Fintype.card_fin h)⟩
    · calc
        _ = ∑ x ∈ supp f, ∑ i ∈ univ.filter (fun i : Fin h => v f i = x), v f i := by
          apply sum_congr rfl
          intro x _
          calc
            _ = ∑ i ∈ univ.filter (fun i : Fin h => v f i = x), x := by simp [w]
            _ = _ := sum_congr rfl (fun i hi => (mem_filter.mp hi).2.symm)
        _ = ∑ i, v f i := sum_fiberwise_of_maps_to (fun i _ => hv f i) _
        _ = n := hm.2.2
  let pack (f : ↥source) : Σ s : Fin (h + 1),
      ↥(weightedSupports B h s n) × (Fin h → Fin s) :=
    ⟨size f, ⟨supp f, hgood f⟩,
      fun i => ((supp f).orderIsoOfFin rfl).symm ⟨v f i, hv f i⟩⟩
  let unpack (z : Σ s : Fin (h + 1), ↥(weightedSupports B h s n) × (Fin h → Fin s))
      (i : Fin h) : ℕ :=
    (z.2.1.val.orderIsoOfFin (mem_weightedSupports.mp z.2.1.property).1 (z.2.2 i)).val
  have hback (f : ↥source) : unpack (pack f) = v f := by
    funext i
    exact congrArg Subtype.val (((supp f).orderIsoOfFin rfl).apply_symm_apply ⟨v f i, hv f i⟩)
  have hinj : Function.Injective pack := by
    intro f f' he
    have hvv : v f = v f' := by rw [← hback f, ← hback f', he]
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun hvv i)
  have hc := Fintype.card_le_of_injective pack hinj
  change source.card ≤ _
  simp only [Fintype.card_coe] at hc
  apply hc.trans
  rw [Fintype.card_sigma, mul_sum]
  apply sum_le_sum
  intro s _
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt_succ s.isLt) _)

end OMA.S_mo_52961

namespace OMA.S_mo_52961

theorem sum_le_via_injective {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (g : α → ℝ) (j : β → ℝ)
    (hg : ∀ a, g a ≤ j (f a)) (hj : ∀ b, 0 ≤ j b) :
    ∑ a, g a ≤ ∑ b, j b := by
  classical
  calc
    _ ≤ ∑ a, j (f a) := sum_le_sum (fun a _ => hg a)
    _ = ∑ b ∈ univ.image f, j b := (sum_image hf.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hj b)

theorem sum_powerset_prod_eq {β : Type} [DecidableEq β] (A : Finset β) (p : β → ℝ) :
    (∑ w ∈ A.powerset, ∏ i ∈ w, p i) = ∏ i ∈ A, (1 + p i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [sum_powerset_insert hj, prod_insert hj, ← ih, add_mul, one_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro w hw
    exact prod_insert (fun h => hj (mem_powerset.mp hw h))

theorem fixed_size_weight_bound {β : Type} [DecidableEq β] (A : Finset β) (p : β → ℝ)
    (hp : ∀ a ∈ A, 0 ≤ p a) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    (∑ w ∈ A.powersetCard k, ∏ i ∈ w, p i) ≤
      Real.exp (z * ∑ i ∈ A, p i) / z ^ k := by
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  calc
    _ = ∑ w ∈ A.powersetCard k, ∏ i ∈ w, z * p i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w hw
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hw).2, mul_comm]
    _ ≤ ∑ w ∈ A.powerset, ∏ i ∈ w, z * p i := by
      apply sum_le_sum_of_subset_of_nonneg (fun w hw => mem_powerset.mpr (mem_powersetCard.mp hw).1)
      intro w hw _
      exact prod_nonneg (fun i hi => mul_nonneg hz.le (hp _ (mem_powerset.mp hw hi)))
    _ = ∏ i ∈ A, (1 + z * p i) := sum_powerset_prod_eq A _
    _ ≤ ∏ i ∈ A, Real.exp (z * p i) := by
      apply Finset.prod_le_prod
      · exact fun i hi => add_nonneg zero_le_one (mul_nonneg hz.le (hp i hi))
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (z * p i)
    _ = _ := by rw [← Real.exp_sum, mul_sum]

theorem cubeMean_matching_bound (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ S ∈ F, S ⊆ A)
    (k : ℕ) {z : ℝ} (hz : 0 < z) :
    (open Classical in
      cubeMean p A (fun w => if ∃ M ⊆ F, M.card = k ∧ IsMatching M ∧
        (∀ S ∈ M, S ⊆ w) then 1 else 0)) ≤
      Real.exp (z * ∑ S ∈ F, ∏ i ∈ S, p i) / z ^ k := by
  classical
  let L := (F.powersetCard k).filter IsMatching
  have hloc (M : Finset (Finset ℕ)) (hM : M ∈ L) : M.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, hT, hx⟩ := mem_biUnion.mp hx
    exact hF T ((mem_powersetCard.mp (mem_filter.mp hM).1).1 hT) hx
  have hpoint (w : Finset ℕ) :
      (if ∃ M ⊆ F, M.card = k ∧ IsMatching M ∧ (∀ S ∈ M, S ⊆ w)
        then (1 : ℝ) else 0) ≤ ∑ M ∈ L, if M.biUnion id ⊆ w then 1 else 0 := by
    split_ifs with h
    · obtain ⟨M, hMF, hMk, hMd, hMw⟩ := h
      have hM : M ∈ L := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hMF, hMk⟩, hMd⟩
      have hMb : M.biUnion id ⊆ w := by
        intro x hx
        obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
        exact hMw S hS hxS
      have := single_le_sum (f := fun M : Finset (Finset ℕ) =>
        if M.biUnion id ⊆ w then (1 : ℝ) else 0) (fun M _ => by split_ifs <;> norm_num) hM
      simpa [hMb] using this
    · apply sum_nonneg
      intro M _
      split_ifs <;> norm_num
  calc
    _ ≤ cubeMean p A (fun w => ∑ M ∈ L, if M.biUnion id ⊆ w then 1 else 0) :=
      cubeMean_mono p hp A (fun w _ => hpoint w)
    _ = ∑ M ∈ L, ∏ S ∈ M, ∏ i ∈ S, p i := by
      rw [cubeMean_sum]
      apply sum_congr rfl
      intro M hM
      rw [cubeMean_hit p (hloc M hM)]
      exact prod_biUnion (t := id) ((mem_filter.mp hM).2)
    _ ≤ ∑ M ∈ F.powersetCard k, ∏ S ∈ M, ∏ i ∈ S, p i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun M _ _ =>
        prod_nonneg (fun S _ => prod_nonneg (fun i _ => (hp i).1)))
    _ ≤ _ := fixed_size_weight_bound _ _ (fun S _ => prod_nonneg (fun i _ => (hp i).1)) k hz

theorem weightedSupports_mean_le (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Finset ℕ)
    (h s n : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hscale : ∀ x ≤ n, n ≤ (h * (s + 1)) * x → p x ≤ P)
    {z : ℝ} (hz : 0 < z) :
    (∑ S ∈ weightedSupports (↑A : Set ℕ) h (s + 1) n, ∏ x ∈ S, p x) ≤
      (P * ((h + 1 : ℕ) : ℝ) ^ (s + 1)) *
        (Real.exp (z * ∑ x ∈ A, p x) / z ^ s) := by
  classical
  let F := weightedSupports (↑A : Set ℕ) h (s + 1) n
  have hprop (S : ↥F) := mem_weightedSupports.mp S.property
  have hnonempty (S : ↥F) : S.val.Nonempty :=
    card_pos.mp (by rw [(hprop S).1]; omega)
  let x (S : ↥F) := S.val.max' (hnonempty S)
  have hx (S : ↥F) : x S ∈ S.val := S.val.max'_mem _
  have hxA (S : ↥F) : x S ∈ A := (hprop S).2.1 _ (hx S)
  let w (S : ↥F) := (hprop S).2.2.choose
  have hw (S : ↥F) := (hprop S).2.2.choose_spec
  let drop (S : ↥F) : ↥(A.powersetCard s) :=
    ⟨S.val.erase (x S), mem_powersetCard.mpr
      ⟨fun i hi => (hprop S).2.1 i (mem_of_mem_erase hi), by
        rw [card_erase_of_mem (hx S), (hprop S).1]
        omega⟩⟩
  let enum (R : ↥(A.powersetCard s)) := R.val.orderIsoOfFin (mem_powersetCard.mp R.property).2
  let d (S : ↥F) : Fin (h + 1) :=
    ⟨w S (x S), Nat.lt_succ_of_le ((hw S).1 _ (hx S)).2⟩
  let coeff (S : ↥F) (i : Fin s) : Fin (h + 1) :=
    ⟨w S ((enum (drop S) i).val), Nat.lt_succ_of_le
      ((hw S).1 _ (mem_of_mem_erase (enum (drop S) i).property)).2⟩
  let pack (S : ↥F) : ↥(A.powersetCard s) × (Fin (h + 1) × (Fin s → Fin (h + 1))) :=
    ⟨drop S, d S, coeff S⟩
  have htail (S : ↥F) :
      (∑ i, (coeff S i).val * (enum (drop S) i).val) + (d S).val * x S = n := by
    have hsum := sum_erase_add S.val (fun j => w S j * j) (hx S)
    rw [(hw S).2] at hsum
    change (∑ j ∈ (drop S).val, w S j * j) + (d S).val * x S = n at hsum
    rw [← sum_coe_sort] at hsum
    rw [← (enum (drop S)).toEquiv.sum_comp] at hsum
    exact hsum
  have hinj : Function.Injective pack := by
    intro S T he
    have hΔ : drop S = drop T := congrArg Prod.fst he
    have hd : d S = d T := congrArg (fun e => e.2.1) he
    have hw' : coeff S = coeff T := congrArg (fun e => e.2.2) he
    have hs := htail S
    rw [hΔ, hd, hw'] at hs
    have hm : (d T).val * x S = (d T).val * x T :=
      Nat.add_left_cancel (hs.trans (htail T).symm)
    have hxst : x S = x T := Nat.eq_of_mul_eq_mul_left ((hw T).1 _ (hx T)).1 hm
    apply Subtype.ext
    calc
      S.val = insert (x S) (drop S).val := (insert_erase (hx S)).symm
      _ = insert (x T) (drop T).val := by rw [hxst, hΔ]
      _ = T.val := insert_erase (hx T)
  have hmax (S : ↥F) : p (x S) ≤ P := by
    apply hscale
    · have ht := single_le_sum (f := fun i => w S i * i) (fun _ _ => Nat.zero_le _) (hx S)
      rw [(hw S).2] at ht
      exact (Nat.le_mul_of_pos_left _ ((hw S).1 _ (hx S)).1).trans ht
    · rw [← (hw S).2]
      calc
        _ ≤ ∑ _i ∈ S.val, (h * x S) := by
          apply sum_le_sum
          intro i hi
          exact Nat.mul_le_mul ((hw S).1 _ hi).2 (S.val.le_max' _ hi)
        _ = (h * (s + 1)) * x S := by
          simp only [sum_const, nsmul_eq_mul, (hprop S).1]
          change (s + 1) * (h * x S) = (h * (s + 1)) * x S
          ac_rfl
  have hs := sum_le_via_injective pack hinj
      (fun S => ∏ i ∈ S.val, p i)
      (fun y => P * ∏ i ∈ y.1.val, p i)
      (fun S => by
        change _ ≤ P * ∏ i ∈ S.val.erase (x S), p i
        rw [← mul_prod_erase S.val p (hx S)]
        exact mul_le_mul_of_nonneg_right (hmax S) (prod_nonneg (fun i _ => hp i)))
      (fun y => mul_nonneg hP (prod_nonneg (fun i _ => hp i)))
  rw [sum_coe_sort F (fun S : Finset ℕ => ∏ i ∈ S, p i)] at hs
  have hprod :
      (∑ y : ↥(A.powersetCard s) × (Fin (h + 1) × (Fin s → Fin (h + 1))),
        P * ∏ i ∈ y.1.val, p i) =
      (P * ((h + 1 : ℕ) : ℝ) ^ (s + 1)) * ∑ w ∈ A.powersetCard s, ∏ i ∈ w, p i := by
    rw [Fintype.sum_prod_type, mul_sum]
    let c := P * ((h + 1 : ℕ) : ℝ) ^ (s + 1)
    rw [← sum_coe_sort (A.powersetCard s) (fun R : Finset ℕ => c * ∏ i ∈ R, p i)]
    apply sum_congr rfl
    intro R _
    change (∑ _y : Fin (h + 1) × (Fin s → Fin (h + 1)), (P * ∏ i ∈ R.val, p i)) =
      c * ∏ i ∈ R.val, p i
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    simp only [prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    dsimp [c]
    push_cast
    rw [pow_succ]
    ring
  rw [hprod] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (fixed_size_weight_bound A p (fun x _ => hp x) s hz)
    (mul_nonneg hP (by positivity)))

end OMA.S_mo_52961


namespace OMA.S_mo_52961

section
variable {β : Type} [DecidableEq β]

theorem cubeMean_exp_card (p : β → ℝ) (A : Finset β) (t : ℝ) :
    cubeMean p A (fun w => Real.exp (t * w.card)) =
      ∏ i ∈ A, (1 - p i + p i * Real.exp t) := by
  induction A using Finset.induction_on with
  | empty => simp [cubeMean_empty]
  | insert i A hi ih =>
    have he : cubeMean p A (fun w => Real.exp (t * (insert i w).card)) =
        Real.exp t * cubeMean p A (fun w => Real.exp (t * w.card)) := by
      rw [← cubeMean_smul]
      apply cubeMean_congr
      intro w hw
      rw [card_insert_of_notMem (fun h => hi (hw h)), Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, Real.exp_add, mul_comm]
    rw [cubeMean_insert p hi, he, ih, prod_insert hi]
    ring

theorem cubeMean_exp_centered (p : β → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Finset β)
    {t : ℝ} (ht : |t| ≤ 1) :
    cubeMean p A (fun w => Real.exp (t * ((w.card : ℝ) - ∑ i ∈ A, p i))) ≤
      Real.exp (t ^ 2 * ∑ i ∈ A, p i) := by
  let M := ∑ i ∈ A, p i
  have hM : 0 ≤ M := sum_nonneg fun i _ => (hp i).1
  change cubeMean p A (fun w => Real.exp (t * ((w.card : ℝ) - M))) ≤
    Real.exp (t ^ 2 * M)
  have he : (fun w : Finset β => Real.exp (t * ((w.card : ℝ) - M))) =
      fun w => Real.exp (-(t * M)) * Real.exp (t * w.card) := by
    funext w
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, cubeMean_smul, cubeMean_exp_card]
  have hprod : ∏ i ∈ A, (1 - p i + p i * Real.exp t) ≤
      Real.exp ((Real.exp t - 1) * M) := by
    rw [mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      exact add_nonneg (sub_nonneg.mpr (hp i).2) (mul_nonneg (hp i).1 (Real.exp_nonneg _))
    · intro i _
      have h := Real.add_one_le_exp ((Real.exp t - 1) * p i)
      linarith only [h]
  apply (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hb := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  nlinarith only [mul_le_mul_of_nonneg_right hb hM]

open Classical in
theorem cubeMean_count_tail (p : β → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Finset β)
    (H : ℝ) (hH : 1 ≤ H) :
    let M := ∑ i ∈ A, p i
    cubeMean p A (fun w => if M / H < |(w.card : ℝ) - M| then 1 else 0) ≤
      2 * Real.exp (-M / (4 * H ^ 2)) := by
  let M := ∑ i ∈ A, p i
  let t := 1 / (2 * H)
  have hpos : 0 < H := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hneg1 : |-t| ≤ 1 := by simpa using ht1
  have hex : ∀ w : Finset β,
      (if M / H < |(w.card : ℝ) - M| then 1 else 0) ≤
        Real.exp (-(t * (M / H))) *
          (Real.exp (t * ((w.card : ℝ) - M)) + Real.exp ((-t) * ((w.card : ℝ) - M))) := by
    intro w
    split_ifs with h
    · by_cases hsgn : 0 ≤ (w.card : ℝ) - M
      · rw [abs_of_nonneg hsgn] at h
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _))
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left h.le ht.le]
      · rw [abs_of_neg (lt_of_not_ge hsgn)] at h
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.exp_nonneg _)) (Real.exp_nonneg _))
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left h.le ht.le]
    · positivity
  intro N
  change cubeMean p A (fun w => if M / H < |(w.card : ℝ) - M| then 1 else 0) ≤ _
  apply (cubeMean_mono p hp A (fun w _ => hex w)).trans
  rw [cubeMean_smul, cubeMean_add]
  have hA := cubeMean_exp_centered p hp A ht1
  have hB := cubeMean_exp_centered p hp A hneg1
  change cubeMean p A (fun w => Real.exp (t * ((w.card : ℝ) - M))) ≤
    Real.exp (t ^ 2 * M) at hA
  change cubeMean p A (fun w => Real.exp ((-t) * ((w.card : ℝ) - M))) ≤
    Real.exp ((-t) ^ 2 * M) at hB
  rw [neg_sq] at hB
  calc
    _ ≤ Real.exp (-(t * (M / H))) * (Real.exp (t ^ 2 * M) + Real.exp (t ^ 2 * M)) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (Real.exp_nonneg _)
    _ = 2 * Real.exp (-M / (4 * H ^ 2)) := by
      rw [mul_add, ← Real.exp_add, ← two_mul]
      congr 2
      dsimp [t]
      field_simp
      <;> ring

end

end OMA.S_mo_52961

namespace OMA.S_mo_52961

def horizon (h n : ℕ) : Finset ℕ := Icc (n / (2 * (h * h))) n

def numbered (n : ℕ) : Finset ℕ := Icc 1 n

def lowerBad (h n : ℕ) (w : Finset ℕ) : Prop :=
  (((sumSupports (horizon h n) h n).filter (· ⊆ w)).card : ℝ) < (harmonic n : ℝ)

def countBad (h K n : ℕ) (w : Finset ℕ) : Prop :=
  meanCount h K n / (harmonic n : ℝ) < |(w.card : ℝ) - meanCount h K n|

noncomputable def eventProb (p : ℕ → ℝ) (n : ℕ) (ev : Finset ℕ → Prop) : ℝ :=
  open Classical in cubeMean p (numbered n) (fun w => if ev w then 1 else 0)

theorem exp_negative_harmonic {n : ℕ} (hn : 0 < n) :
    Real.exp (-3 * (harmonic n : ℝ)) ≤ 1 / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h : Real.log (n : ℝ) ≤ (harmonic n : ℝ) :=
    (Real.log_le_log hnR (by exact_mod_cast Nat.le_succ n)).trans (log_add_one_le_harmonic n)
  calc
    _ ≤ Real.exp (-(↑(3 : ℕ) * Real.log n)) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnR, one_div]

theorem harmonic_over_ideal_small {h : ℕ} (hh : 0 < h) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * (harmonic n : ℝ) / idealCount h n ≤ 1 := by
  have hlim := (harmonic_pow_div_limit h).const_mul (C ^ h)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℕ)] with n ht hn
  have hg : 0 < idealCount h n := zero_lt_one.trans_le (idealCount_ge_one h hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hHt : (C * (harmonic n : ℝ)) ^ h ≤ (n : ℝ) := by
    have h' : ((C * (harmonic n : ℝ)) ^ h) / n < 1 := by
      simpa [mul_pow, ← mul_div_assoc] using ht
    simpa using ((div_lt_iff₀ hnR).mp h').le
  apply (div_le_one hg).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg hC (harmonic_nonneg_real n))
    hg.le (Nat.ne_of_gt hh)).mp
  rw [idealCount_pow hh]
  exact hHt.trans (le_mul_of_one_le_right hnR.le (one_le_harmonic_real hn))

theorem lowerBad_bound {h : ℕ} (hh : 2 ≤ h) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (lowerBad h n) ≤ 1 / (n : ℝ) ^ 3 := by
  let J := 2 * (h * h)
  let c := 2 * J
  have hh0 : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hJ0 : 0 < J := by dsimp [J]; positivity
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  let K := 4 * h * c * (16 * c)
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := 3 * (K : ℝ) * c
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₂ : 2 ≤ C := by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp [C]
    nlinarith only [mul_le_mul (show (1 : ℝ) ≤ K by exact hK') hcR
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ K by positivity)]
  let Z := (2 : ℝ) ^ h * C ^ (h - 1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [probability_scale hh K c (by omega),
    eventually_ge_atTop c, harmonic_over_ideal_small hh0 Z (by dsimp [Z]; positivity)] with n hnscale hn hd
  let q := n / J
  let H : ℝ := harmonic n
  let G := idealCount h n
  let A := horizon h n
  let U := numbered n
  let p := probability h K
  let P := C * (G / (n : ℝ))
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hJ0).mpr (by dsimp [c] at hn; omega)
  have hqJ : J * q ≤ n := by
    dsimp [q]
    exact Nat.mul_div_le n J
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hg1 : 1 ≤ G := idealCount_ge_one h hn0
  have hg0 : 0 < G := zero_lt_one.trans_le hg1
  have hH : 1 ≤ H := one_le_harmonic_real hn0
  have hcq : n ≤ c * q := by
    have hm := Nat.mod_lt n hJ0
    have he := Nat.mod_add_div n J
    change n % J + J * q = n at he
    have hw : J ≤ J * q := Nat.le_mul_of_pos_right _ hq
    calc
      n ≤ J * q + J := by omega
      _ ≤ (J * q) + (J * q) := Nat.add_le_add_left hw _
      _ = c * q := by dsimp [c]; ring
  have hAU : A ⊆ U := by
    intro i hi
    exact mem_Icc.mpr ⟨hq.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  have hscale (i : ℕ) (hi : i ∈ A) :
      (16 * (c : ℝ)) * (G / n) ≤ p i ∧ p i ≤ P := by
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
    have hc1 := hnscale i hi2 (hcq.trans (Nat.mul_le_mul_left _ hi1))
    have he : (K : ℝ) / (4 * (h : ℝ) * c) = 16 * c := by
      dsimp [K]
      push_cast
      field_simp
    simpa only [he] using hc1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA₁ : (n : ℝ) / 2 ≤ A.card := by
    have hq2 : 2 * q ≤ n := (Nat.mul_le_mul_right _ (by dsimp [J]; nlinarith)).trans hqJ
    have hc : n ≤ 2 * A.card := by
      change n ≤ 2 * (Icc q n).card
      rw [Nat.card_Icc]
      omega
    have hc' : (n : ℝ) ≤ 2 * A.card := by exact_mod_cast hc
    linarith
  have hA₂ : (A.card : ℝ) ≤ n := by
    exact_mod_cast card_le_card hAU |>.trans_eq (by simp [U, numbered, Nat.card_Icc])
  have hp1 : 1 ≤ (A.card : ℝ) * P := by
    have he : (n : ℝ) / 2 * P = C * G / 2 := by
      dsimp [P]
      field_simp
    have hsmall := mul_le_mul_of_nonneg_right hA₁ hP
    rw [he] at hsmall
    nlinarith only [hsmall, mul_le_mul hC₂ hg1 (by norm_num : (0 : ℝ) ≤ 1) hC.le]
  let F := sumSupports A h n
  let μ := ∑ S ∈ F, ∏ i ∈ S, p i
  let D := (2 : ℝ) ^ h * P * ((A.card : ℝ) * P) ^ (h - 2)
  have hD : D ≤ 1 := by
    have hGP : (A.card : ℝ) * P ≤ C * G := by
      have hv := mul_le_mul_of_nonneg_right hA₂ hP
      have he : (n : ℝ) * P = C * G := by dsimp [P]; field_simp
      rwa [he] at hv
    calc
      _ ≤ (2 : ℝ) ^ h * P * (C * G) ^ (h - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGP _)
          (mul_nonneg (by positivity) hP)
      _ = Z * H / G := by
        have heC : C ^ (h - 1) = C ^ (h - 2) * C := by
          rw [← pow_succ]
          congr 1
          omega
        have heG : G ^ (h - 2) * G * G = (n : ℝ) * H := by
          rw [← pow_succ, ← pow_succ, show h - 2 + 1 + 1 = h by omega]
          exact idealCount_pow hh0 n
        dsimp [Z, P]
        rw [mul_pow, heC]
        field_simp
        nlinarith only [heG]
      _ ≤ _ := hd
  have hμ : 16 * H ≤ μ := by
    let r := h - 1
    have hr : 1 ≤ r := by dsimp [r]; omega
    have he : r + 1 = h := Nat.sub_add_cancel (by omega)
    have hcard : q ^ r ≤ F.card := by
      have heJ : 2 * ((r + 1) * (q * (r + 1))) = J * q := by rw [he]; dsimp [J]; ring
      have hc₁ := sumSupports_card_ge hr (heJ.trans_le hqJ)
      rwa [he] at hc₁
    have hcard' : ((q : ℝ) ^ r) ≤ F.card := by exact_mod_cast hcard
    let L := (16 * (c : ℝ)) * (G / n)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hQ : (n : ℝ) / c ≤ q :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < c)).mpr (by exact_mod_cast (by simpa [mul_comm] using hcq : n ≤ q * c))
    have hmul : ((n : ℝ) / c) * L = 16 * G := by dsimp [L]; field_simp
    have hf : (∑ _S ∈ F, L ^ h) ≤ μ := by
      apply sum_le_sum
      intro S hS
      have hs := mem_sumSupports.mp hS
      rw [← hs.2.1, ← prod_const]
      exact Finset.prod_le_prod (fun _ _ => hL) (fun i hi => (hscale i (hs.1 hi)).1)
    calc
      _ ≤ (16 : ℝ) ^ h * c * H := by
        have hi : (16 : ℝ) ≤ (16 : ℝ) ^ h :=
          le_self_pow₀ (by norm_num) (Nat.ne_of_gt hh0)
        have hj := mul_le_mul hi hcR (by norm_num : (0 : ℝ) ≤ 1)
          (show (0 : ℝ) ≤ (16 : ℝ) ^ h by positivity)
        simpa using mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ H)
      _ = ((n : ℝ) / c) ^ r * L ^ h := by
        rw [← he, pow_succ L, show ((n : ℝ) / c) ^ r * (L ^ r * L) =
          (((n : ℝ) / c) ^ r * L ^ r) * L by ring, ← mul_pow, hmul, mul_pow, pow_succ (16 : ℝ)]
        have heG : G ^ r * G = (n : ℝ) * H := by rw [← pow_succ, he]; exact idealCount_pow hh0 n
        dsimp [L]
        field_simp
        nlinarith only [heG]
      _ ≤ (q : ℝ) ^ r * L ^ h :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ _) (pow_nonneg hL _)
      _ ≤ (F.card : ℝ) * L ^ h := mul_le_mul_of_nonneg_right hcard' (pow_nonneg hL _)
      _ = ∑ _S ∈ F, L ^ h := by simp
      _ ≤ _ := hf
  have hμ₀ : 0 ≤ μ := by linarith
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hbound := cubeMean_too_few_supports A U hAU p (probability_nonneg_le h K) (n := n) hh
    hP hp1 (fun j hj => (hscale j hj).2) H
  change eventProb p n (lowerBad h n) ≤ Real.exp (H * Real.log 2 - μ / 2 + D * μ / 4) at hbound
  apply hbound.trans
  apply le_trans _ (exp_negative_harmonic hn0)
  apply Real.exp_le_exp.mpr
  nlinarith only [hμ, mul_le_mul_of_nonneg_right hD hμ₀,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ H by linarith)]

theorem countBad_bound {h K : ℕ} (hh : 2 ≤ h) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (countBad h K n) ≤ 2 / (n : ℝ) ^ 3 := by
  have hh0 : 0 < h := by omega
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM := (meanCount_ratio hh K).eventually_const_lt (show (1 / 2 : ℝ) < K by linarith)
  have hhyp := (harmonic_pow_div_limit (3 * h)).const_mul ((24 : ℝ) ^ h)
  simp only [mul_zero] at hhyp
  filter_upwards [hM, hhyp.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℕ)] with n hm ht hn
  let G := idealCount h n
  let H : ℝ := harmonic n
  let M := meanCount h K n
  have hH : 1 ≤ H := one_le_harmonic_real hn
  have hH0 : 0 < H := by linarith
  have hG := idealCount_ge_one h hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : 24 * H ^ 3 ≤ G := by
    apply (pow_le_pow_iff_left₀ (by positivity) (idealCount_nonneg _ _) (Nat.ne_of_gt hh0)).mp
    rw [mul_pow, ← pow_mul, idealCount_pow hh0]
    have hx : (24 : ℝ) ^ h * H ^ (3 * h) ≤ n := by
      have ht' : (24 : ℝ) ^ h * H ^ (3 * h) / n ≤ 1 := by
        simpa only [← mul_div_assoc] using ht.le
      simpa only [one_mul] using (div_le_iff₀ hnR).mp ht' 
    exact hx.trans (le_mul_of_one_le_right hnR.le hH)
  have hm' : G / 2 ≤ M := by
    have hg' : 0 < G := zero_lt_one.trans_le hG
    have h := (lt_div_iff₀ hg').mp hm
    linarith
  have hbound := cubeMean_count_tail (probability h K) (probability_nonneg_le h K) (numbered n) H hH
  change eventProb (probability h K) n (countBad h K n) ≤ 2 * Real.exp (-M / (4 * H ^ 2)) at hbound
  apply hbound.trans
  have he : Real.exp (-M / (4 * H ^ 2)) ≤ 1 / (n : ℝ) ^ 3 := by
    apply le_trans _ (exp_negative_harmonic hn)
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * H ^ 2)).mpr
    nlinarith only [hg, hm']
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)

def harmonicFloor (n : ℕ) : ℕ := (harmonicData n).1 / (harmonicData n).2

theorem harmonicFloor_bounds (n : ℕ) :
    (harmonicFloor n : ℝ) ≤ (harmonic n : ℝ) ∧
      (harmonic n : ℝ) < (harmonicFloor n : ℝ) + 1 := by
  rw [← harmonicData_value n]
  let a := (harmonicData n).1
  let b := (harmonicData n).2
  have hb : 0 < b := harmonicData_den n
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  change ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1
  constructor
  · apply (le_div_iff₀ hbR).mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ hbR).mpr
    have hlt : a < (a / b + 1) * b := by
      rw [Nat.add_mul, one_mul]
      have h₁ := Nat.mod_lt a hb
      have h₂ := Nat.mod_add_div a b
      rw [Nat.mul_comm b] at h₂
      omega
    exact_mod_cast hlt

def matchThreshold (h E n s : ℕ) : ℕ :=
  if s = h then E * (harmonicFloor n + 1) else 6 * h

def matchingBadAt (h E n s : ℕ) (w : Finset ℕ) : Prop :=
  ∃ M ⊆ weightedSupports (↑w : Set ℕ) h s n, M.card = matchThreshold h E n s ∧ IsMatching M

def matchingBad (h E n : ℕ) (w : Finset ℕ) : Prop :=
  ∃ s ∈ Icc 1 h, matchingBadAt h E n s w

theorem weighted_expectation_bound {h K : ℕ} (hh : 2 ≤ h) (hK : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → s ≤ h →
      (∑ S ∈ weightedSupports (↑(numbered n) : Set ℕ) h s n,
        ∏ x ∈ S, probability h K x) ≤
        (C : ℝ) * idealCount h n ^ s / n := by
  let L := h * h
  let C := 9 * K * L * (h + 1) ^ h * (K + 2) ^ h
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨C, by dsimp [C, L]; positivity, ?_⟩
  have hm := (meanCount_ratio hh K).eventually_lt_const (show (K : ℝ) < K + 1 by linarith)
  filter_upwards [hm, probability_scale hh K L hL, eventually_ge_atTop (1 : ℕ)] with n hM hprob hn s hs hsh
  let p := probability h K
  let G := idealCount h n
  let P := 3 * (K : ℝ) * L * (G / n)
  let z := 1 / (((K : ℝ) + 2) * G)
  let A := numbered n
  have hG : 1 ≤ G := idealCount_ge_one h hn
  have hG0 : 0 < G := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hzM : z * (∑ j ∈ A, p j) ≤ 1 := by
    have hM' : meanCount h K n ≤ ((K : ℝ) + 1) * G := (div_le_iff₀ hG0).mp hM.le
    have hM'' : meanCount h K n ≤ ((K : ℝ) + 2) * G := by
      linarith only [hM', hG0.le]
    change (1 / (((K : ℝ) + 2) * G)) * meanCount h K n ≤ _
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one (by positivity)).mpr hM''
  have hhS : h * (s - 1 + 1) ≤ L := by
    rw [Nat.sub_add_cancel hs]
    exact Nat.mul_le_mul_left _ hsh
  have hscale (x : ℕ) (hx : x ≤ n) (hxn : n ≤ (h * (s - 1 + 1)) * x) : p x ≤ P :=
    (hprob x hx (hxn.trans (Nat.mul_le_mul_right _ hhS))).2
  have hbd := weightedSupports_mean_le p (fun i => (probability_nonneg_le h K i).1) A h (s - 1) n P hP hscale hz
  rw [Nat.sub_add_cancel hs] at hbd
  have h3 : Real.exp (z * ∑ j ∈ A, p j) ≤ 3 := by
    have := (Real.exp_le_exp.mpr hzM).trans Real.exp_one_lt_d9.le
    linarith only [this]
  have hpowers :
      (P * ((h + 1 : ℕ) : ℝ) ^ s) * (3 / z ^ (s - 1)) =
        (9 * (K : ℝ) * L * (((h + 1 : ℕ) : ℝ) ^ s) * (((K : ℝ) + 2) ^ (s - 1))) * G ^ s / n := by
    dsimp [P, z]
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
    have he : G ^ s = G ^ (s - 1) * G := by rw [← pow_succ, Nat.sub_add_cancel hs]
    rw [he]
    ring
  apply hbd.trans
  calc
    _ ≤ (P * ((h + 1 : ℕ) : ℝ) ^ s) * (3 / z ^ (s - 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity))
        (mul_nonneg hP (by positivity))
    _ = _ := hpowers
    _ ≤ _ := by
      dsimp [C]
      push_cast
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      gcongr <;> first | positivity | omega | linarith

theorem eventProb_matching_step {h E n s : ℕ} (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {z : ℝ} (hz : 0 < z) :
    eventProb p n (matchingBadAt h E n s) ≤
      Real.exp (z * ∑ S ∈ weightedSupports (↑(numbered n) : Set ℕ) h s n, ∏ x ∈ S, p x) /
        z ^ matchThreshold h E n s := by
  classical
  let A := numbered n
  let F := weightedSupports (A : Set ℕ) h s n
  have hF (S : Finset ℕ) (hS : S ∈ F) : S ⊆ A := (mem_weightedSupports.mp hS).2.1
  apply le_trans _ (cubeMean_matching_bound p hp A F hF (matchThreshold h E n s) hz)
  apply cubeMean_mono p hp A
  intro w hw
  by_cases hmatch : matchingBadAt h E n s w
  · have hmatch' : ∃ M ⊆ F, M.card = matchThreshold h E n s ∧ IsMatching M ∧
        (∀ S ∈ M, S ⊆ w) := by
      obtain ⟨M, hM, hc, hd⟩ := hmatch
      refine ⟨M, ?_, hc, hd, ?_⟩
      · intro S hS
        obtain ⟨hSc, hSw, hW⟩ := mem_weightedSupports.mp (hM hS)
        exact mem_weightedSupports.mpr ⟨hSc, fun x hx => hw (hSw x hx), hW⟩
      · intro S hS
        exact (mem_weightedSupports.mp (hM hS)).2.1
    simp [hmatch, hmatch']
  · simp only [hmatch, if_false]
    split_ifs <;> norm_num

theorem matchingBad_bound {h K : ℕ} (hh : 2 ≤ h) (hK : 0 < K) :
    ∃ E : ℕ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (matchingBad h E n) ≤ (3 * (h : ℝ)) / (n : ℝ) ^ 3 := by
  obtain ⟨C, hC, hprop⟩ := weighted_expectation_bound hh hK
  let E := 4 * C + 6
  have hE : 0 < E := by dsimp [E]; omega
  have hh0 : 0 < h := by omega
  let r := 2 * h
  have hhyp := (harmonic_pow_div_limit r).const_mul ((C : ℝ) ^ r)
  simp only [mul_zero] at hhyp
  refine ⟨E, hE, ?_⟩
  filter_upwards [hprop, hhyp.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℕ)] with n hprop hrate hn
  let p := probability h K
  let G := idealCount h n
  let H : ℝ := harmonic n
  let A := numbered n
  let U (s : ℕ) := ∑ S ∈ weightedSupports (A : Set ℕ) h s n, ∏ x ∈ S, p x
  have hG : 1 ≤ G := idealCount_ge_one h hn
  have hH : 1 ≤ H := one_le_harmonic_real hn
  have hg0 : 0 < G := by linarith
  have hH0 : 0 < H := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hGpow : G ^ h = (n : ℝ) * H := idealCount_pow hh0 n
  have hstep (s : ℕ) (hs : s ∈ Icc 1 h) :
      eventProb p n (matchingBadAt h E n s) ≤ 3 / (n : ℝ) ^ 3 := by
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hs
    have hU : U s ≤ (C : ℝ) * G ^ s / n := hprop s hpos hle
    by_cases he : s = h
    · subst s
      have hUz : U h ≤ (C : ℝ) * H := by
        rw [hGpow, mul_left_comm, mul_div_cancel_left₀ _ hn0.ne'] at hU
        simpa only [mul_comm] using hU
      have hz := eventProb_matching_step (h := h) (n := n) (s := h) (E := E) p (probability_nonneg_le h K)
        (show (0 : ℝ) < 2 by norm_num)
      apply hz.trans
      let m := matchThreshold h E n h
      change Real.exp (2 * U h) / (2 : ℝ) ^ m ≤ _
      have hm : ((4 * (C : ℝ) + 6) * H) ≤ (m : ℝ) := by
        have he := (harmonicFloor_bounds n).2.le
        have hm' : (m : ℝ) = (4 * (C : ℝ) + 6) * ((harmonicFloor n : ℝ) + 1) := by
          dsimp [m, matchThreshold, E]
          norm_num
        rw [hm']
        exact mul_le_mul_of_nonneg_left he (by positivity)
      have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have htheta : Real.exp (2 * U h) / (2 : ℝ) ^ m ≤ Real.exp (-3 * H) := by
        have hpow2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [hpow2, ← Real.exp_sub, Real.exp_le_exp]
        have hscale := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) m)
        nlinarith only [hUz, hm, hscale]
      apply htheta.trans ((exp_negative_harmonic hn).trans ?_)
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · let z := G / ((C : ℝ) * H)
      have hz : 0 < z := div_pos hg0 (mul_pos hC0 hH0)
      have hEx : U s ≤ (C : ℝ) * H / G := by
        apply hU.trans
        have hpow : G ^ s ≤ G ^ (h - 1) := pow_le_pow_right₀ hG (by omega)
        have hp : G ^ (h - 1) * G = (n : ℝ) * H := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
          exact hGpow
        calc
          _ ≤ (C : ℝ) * G ^ (h - 1) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) hn0.le
          _ = _ := by field_simp; nlinarith only [hp]
      have hexp : Real.exp (z * U s) ≤ 3 := by
        have hy := mul_le_mul_of_nonneg_left hEx hz.le
        have hw : z * ((C : ℝ) * H / G) = 1 := by dsimp [z]; field_simp
        rw [hw] at hy
        linarith only [(Real.exp_le_exp.mpr hy).trans Real.exp_one_lt_d9.le]
      have hrate' : ((C : ℝ) * H) ^ r ≤ n := by
        have hr₁ : ((C : ℝ) * H) ^ r / n ≤ 1 := by
          simpa only [mul_pow, ← mul_div_assoc] using hrate.le
        simpa only [one_mul] using (div_le_iff₀ hn0).mp hr₁
      have hb : (1 / z) ^ r ≤ 1 / (n : ℝ) := by
        have hz' : 1 / z = (C : ℝ) * H / G := by dsimp [z]; rw [one_div_div]
        rw [hz', div_pow]
        have hp : G ^ r = ((n : ℝ) * H) ^ 2 := by
          dsimp [r]
          rw [Nat.mul_comm, pow_mul, hGpow]
        rw [hp]
        calc
          _ ≤ (n : ℝ) / ((n : ℝ) * H) ^ 2 :=
            div_le_div_of_nonneg_right hrate' (by positivity)
          _ ≤ (n : ℝ) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hn0.le (by positivity)
              (pow_le_pow_left₀ hn0.le (le_mul_of_one_le_right hn0.le hH) _)
          _ = _ := by field_simp
      have hy := eventProb_matching_step (h := h) (n := n) (s := s) (E := E) p (probability_nonneg_le h K) hz
      apply hy.trans
      rw [matchThreshold, if_neg he]
      calc
        _ ≤ 3 / z ^ (6 * h) := div_le_div_of_nonneg_right hexp (by positivity)
        _ = 3 * (((1 / z) ^ r) ^ 3) := by
          have hr' : r * 3 = 6 * h := by dsimp [r]; omega
          rw [← pow_mul, hr', div_pow (1 : ℝ) z, one_pow, mul_one_div]
        _ ≤ 3 * (1 / (n : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num)
        _ = _ := by rw [div_pow, one_pow, mul_one_div]
  classical
  have hy (w : Finset ℕ) :
      (if matchingBad h E n w then (1 : ℝ) else 0) ≤
        ∑ s ∈ Icc 1 h, if matchingBadAt h E n s w then 1 else 0 := by
    split_ifs with hbad
    · obtain ⟨s, hs, hS⟩ := hbad
      have ht := single_le_sum (f := fun s => if matchingBadAt h E n s w then (1 : ℝ) else 0)
        (fun s _ => by split_ifs <;> norm_num) hs
      rwa [if_pos hS] at ht
    · apply sum_nonneg
      intro s _
      split_ifs <;> norm_num
  apply (cubeMean_mono p (probability_nonneg_le h K) A (fun w _ => hy w)).trans
  rw [cubeMean_sum]
  calc
    _ ≤ ∑ s ∈ Icc 1 h, (3 : ℝ) / (n : ℝ) ^ 3 := sum_le_sum fun s hs => hstep s hs
    _ = _ := by simp [Nat.card_Icc]; ring

end OMA.S_mo_52961


namespace OMA.S_mo_52961

def wordsOf {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun b => (wordsOf alphabet n).map (List.cons b))

theorem mem_wordsOf {α : Type} {alphabet : List α} {n : ℕ} {w : List α} :
    w ∈ wordsOf alphabet n ↔ w.length = n ∧ ∀ b ∈ w, b ∈ alphabet := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOf]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOf]
    | cons b w => simp [wordsOf, List.mem_flatMap, ih, and_comm, and_left_comm]

theorem primrec_wordsOf {α : Type} [Primcodable α] :
    Primrec₂ (wordsOf (α := α)) := by
  let X := List α × (ℕ × List (List α))
  have ha : Primrec (fun x : X => x.1) := Primrec.fst
  have hw : Primrec (fun x : X × α => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hcons : Primrec₂ (fun x : X × α => fun l : List α => x.2 :: l) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap : Primrec₂ (fun x : X => fun b : α => x.2.2.map (List.cons b)) :=
    Primrec.list_map hw hcons
  have hflat : Primrec₂ (fun xs : List α => fun y : ℕ × List (List α) =>
      xs.flatMap (fun b => y.2.map (List.cons b))) := Primrec.list_flatMap ha hmap
  have hc : Primrec (fun x : List α × ℕ => @Nat.rec (fun _ => List (List α)) [[]]
      (fun _ L => x.1.flatMap (fun b => L.map (List.cons b))) x.2) :=
    Primrec.nat_rec (Primrec.const [[]]) hflat
  exact hc.of_eq (fun x => by
    obtain ⟨xs, n⟩ := x
    change @Nat.rec (fun _ => List (List α)) [[]]
      (fun _ L => xs.flatMap (fun b => L.map (List.cons b))) n = wordsOf xs n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [wordsOf]
      exact congrArg (fun L : List (List α) => xs.flatMap (fun b => L.map (List.cons b))) ih)

theorem primrec_list_sum_nat : Primrec (List.sum (α := ℕ)) := by
  have h : Primrec₂ (fun (_ : List ℕ) (x : ℕ × ℕ) => x.1 + x.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) h

theorem primrec_list_all₂ {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → β → Bool} (hp : Primrec₂ p) :
    Primrec₂ (fun x (w : List β) => w.all (p x)) := by
  have h : Primrec₂ (fun (y : α × List β) (x : β × Bool) =>
      bif p y.1 x.1 then x.2 else false) :=
    Primrec.cond (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.const false)
  have hc := Primrec.list_foldr Primrec.snd (Primrec.const true) h
  exact hc.of_eq (fun ⟨x, w⟩ => by
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases hpb : p x b <;> simp_all)

theorem primrec_list_any₂ {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → β → Bool} (hp : Primrec₂ p) :
    Primrec₂ (fun x (w : List β) => w.any (p x)) := by
  have h : Primrec₂ (fun (y : α × List β) (x : β × Bool) =>
      bif p y.1 x.1 then true else x.2) :=
    Primrec.cond (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  have hc := Primrec.list_foldr Primrec.snd (Primrec.const false) h
  exact hc.of_eq (fun ⟨x, w⟩ => by
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases hpb : p x b <;> simp_all)

def asSet : List Bool → Finset ℕ
  | [] => ∅
  | b :: w => bif b then insert (w.length + 1) (asSet w) else asSet w

theorem asSet_mem (w : List Bool) (j : ℕ) :
    j ∈ asSet w ↔ 1 ≤ j ∧ j ≤ w.length ∧ w.getD (w.length - j) false = true := by
  induction w generalizing j with
  | nil => simp [asSet]
  | cons b w ih =>
    by_cases hj : j = w.length + 1
    · subst j
      have hne : w.length + 1 ∉ asSet w := fun h => by have := (ih _).mp h; omega
      cases b <;> simp [asSet, hne]
    · by_cases hle : j ≤ w.length
      · have he : (b :: w).length - j = (w.length - j) + 1 := by simp; omega
        rw [he, List.getD_cons_succ]
        cases b <;> simp [asSet, hj, ih, hle, hle.trans (Nat.le_succ _)]
      · have hne : w.length + 1 < j := by omega
        cases b <;> simp [asSet, hj, ih, hle, Nat.not_le.mpr hne]

theorem asSet_subset (w : List Bool) : asSet w ⊆ Icc 1 w.length := by
  intro i hi
  exact mem_Icc.mpr ⟨(asSet_mem w i |>.mp hi).1, (asSet_mem w i |>.mp hi).2.1⟩

theorem asSet_drop (w : List Bool) (j : ℕ) :
    asSet (w.drop (w.length - j)) = asSet w ∩ Icc 1 j := by
  induction w with
  | nil => simp [asSet]
  | cons b w ih =>
    by_cases hj : j ≤ w.length
    · have he : (b :: w).length - j = (w.length - j) + 1 := by simp; omega
      rw [he, List.drop_succ_cons, ih]
      ext i
      have hi : i ∈ Icc 1 j → i ≠ w.length + 1 :=
        fun h hh => by have := (mem_Icc.mp h).2; omega
      cases b <;> simp [asSet, hi]
      omega
    · have he : (b :: w).length ≤ j := by simp; omega
      rw [Nat.sub_eq_zero_of_le he, List.drop_zero]
      symm
      apply inter_eq_left.mpr
      exact (asSet_subset _).trans (fun i hi =>
        mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans he⟩)

def windowBit (w : List Bool) (i : ℕ) : Bool :=
  bif (decide (1 ≤ i ∧ i ≤ w.length)) then w.getD (w.length - i) false else false

theorem windowBit_correct (w : List Bool) (i : ℕ) :
    windowBit w i = true ↔ i ∈ asSet w := by
  rw [asSet_mem]
  by_cases h : 1 ≤ i ∧ i ≤ w.length <;> simp [windowBit, h]
  tauto

theorem primrec_windowBit : Primrec₂ windowBit := by
  have hl := Primrec.list_length.comp (Primrec.fst : Primrec (Prod.fst : List Bool × ℕ → List Bool))
  have hi := (Primrec.snd : Primrec (Prod.snd : List Bool × ℕ → ℕ))
  have ha := Primrec.nat_le.comp (Primrec.const 1) hi
  have hb := Primrec.nat_le.comp hi hl
  have hb' : Primrec (fun x : List Bool × ℕ => decide (1 ≤ x.2 ∧ x.2 ≤ x.1.length)) :=
    (ha.and hb).decide
  exact Primrec.cond hb' ((Primrec.list_getD false).comp Primrec.fst
    (Primrec.nat_sub.comp hl hi)) (Primrec.const false)

def weightNum (a d : ℕ → ℕ) : List Bool → ℕ
  | [] => 1
  | b :: w => (bif b then a (w.length + 1) else d (w.length + 1) - a (w.length + 1)) *
      weightNum a d w

theorem primrec_weightNum {a d : ℕ → ℕ} (ha : Primrec a) (hd : Primrec d) :
    Primrec (weightNum a d) := by
  let X := List Bool × (Bool × List Bool × ℕ)
  have he : Primrec (fun x : X => x.2.2.1.length + 1) :=
    Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hx := ha.comp he
  have hy := hd.comp he
  have hbit : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hprod : Primrec₂ (fun (_ : List Bool) (x : Bool × List Bool × ℕ) =>
      (bif x.1 then a (x.2.1.length + 1) else d (x.2.1.length + 1) - a (x.2.1.length + 1)) *
        x.2.2) :=
    Primrec.nat_mul.comp (Primrec.cond hbit hx (Primrec.nat_sub.comp hy hx))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h : Primrec (fun w : List Bool =>
      @List.rec Bool (fun _ => ℕ) 1
        (fun b l v => (bif b then a (l.length + 1) else d (l.length + 1) - a (l.length + 1)) * v) w) :=
    Primrec.list_rec Primrec.id (Primrec.const 1) hprod
  exact h.of_eq (fun w => by induction w <;> simp_all [weightNum])

def jointDen (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => d (n + 1) * jointDen d n

theorem jointDen_pos (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (n : ℕ) : 0 < jointDen d n := by
  induction n with
  | zero => simp [jointDen]
  | succ n ih => exact Nat.mul_pos (hd (n + 1)) ih

theorem primrec_jointDen {d : ℕ → ℕ} (hd : Primrec d) : Primrec (jointDen d) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (x : ℕ × ℕ) => d (x.1 + 1) * x.2) :=
    Primrec.nat_mul.comp (hd.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun n : ℕ => @Nat.rec (fun _ => ℕ) 1
      (fun n v => d (n + 1) * v) n) := Primrec.nat_rec' Primrec.id (Primrec.const 1) hstep
  exact h.of_eq (fun n => by induction n <;> simp_all [jointDen])

def massNumerator (a d : ℕ → ℕ) (accept : List Bool → Bool) (n : ℕ) : ℕ :=
  ((wordsOf [false, true] n).map (fun w => bif accept w then weightNum a d w else 0)).sum

theorem primrec_massNumerator {α : Type} [Primcodable α] {a d : ℕ → ℕ}
    (ha : Primrec a) (hd : Primrec d) {accept : α → List Bool → Bool} (he : Primrec₂ accept)
    {n : α → ℕ} (hn : Primrec n) :
    Primrec fun x => massNumerator a d (accept x) (n x) := by
  have hw : Primrec₂ (fun x w => bif accept x w then weightNum a d w else 0) :=
    Primrec.cond he ((primrec_weightNum ha hd).comp Primrec.snd) (Primrec.const 0)
  exact primrec_list_sum_nat.comp
    (Primrec.list_map (primrec_wordsOf.comp (Primrec.const [false, true]) hn) hw)

theorem cubeMean_words (a d : ℕ → ℕ) (ha : ∀ j, a j ≤ d j) (hd : ∀ j, 0 < d j)
    (n : ℕ) (f : Finset ℕ → ℝ) :
    (((wordsOf [false, true] n).map (fun w =>
      ((weightNum a d w : ℝ) / jointDen d w.length) * f (asSet w))).sum) =
      cubeMean (fun j => (a j : ℝ) / d j) (Icc 1 n) f := by
  let p (j : ℕ) : ℝ := (a j : ℝ) / d j
  change _ = cubeMean p (Icc 1 n) f
  induction n generalizing f with
  | zero => simp [wordsOf, weightNum, jointDen, asSet, cubeMean_empty]
  | succ n ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
      cubeMean_insert p (by simp)]
    simp only [wordsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    have hdn : (d (n + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hd (n + 1))
    have hDn : (jointDen d n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (jointDen_pos d hd n)
    have hfalse :
        (List.map (fun w => ((weightNum a d (false :: w) : ℝ) / jointDen d (false :: w).length) *
          f (asSet (false :: w))) (wordsOf [false, true] n)) =
        (List.map (fun w => (1 - p (n + 1)) *
          (((weightNum a d w : ℝ) / jointDen d w.length) * f (asSet w))) (wordsOf [false, true] n)) := by
      apply List.map_congr_left
      intro w hw
      have hl := (mem_wordsOf.mp hw).1
      simp only [weightNum, asSet, Bool.cond_false, List.length_cons, jointDen, hl,
        Nat.cast_mul, Nat.cast_sub (ha (n + 1))]
      dsimp [p]
      field_simp
      <;> ring
    have htrue :
        (List.map (fun w => ((weightNum a d (true :: w) : ℝ) / jointDen d (true :: w).length) *
          f (asSet (true :: w))) (wordsOf [false, true] n)) =
        (List.map (fun w => p (n + 1) *
          (((weightNum a d w : ℝ) / jointDen d w.length) * f (insert (n + 1) (asSet w))))
          (wordsOf [false, true] n)) := by
      apply List.map_congr_left
      intro w hw
      have hl := (mem_wordsOf.mp hw).1
      simp only [weightNum, asSet, Bool.cond_true, List.length_cons, jointDen, hl, Nat.cast_mul]
      dsimp [p]
      field_simp
    rw [hfalse, htrue, List.sum_map_mul_left, List.sum_map_mul_left, ih f]
    rw [ih (fun w => f (insert (n + 1) w))]

open Classical in
theorem massNumerator_correct (a d : ℕ → ℕ) (ha : ∀ j, a j ≤ d j) (hd : ∀ j, 0 < d j)
    (n : ℕ) (accept : List Bool → Bool) (valid : Finset ℕ → Prop)
    (hc : ∀ w, w.length = n → (accept w = true ↔ valid (asSet w))) :
    (massNumerator a d accept n : ℝ) / jointDen d n =
      cubeMean (fun j => (a j : ℝ) / d j) (Icc 1 n) (fun w => if valid w then 1 else 0) := by
  rw [← cubeMean_words a d ha hd n (fun w => if valid w then 1 else 0)]
  let L := wordsOf [false, true] n
  let g (w : List Bool) := bif accept w then weightNum a d w else 0
  have hcast : ((L.map g).sum : ℝ) = (L.map (fun w => (g w : ℝ))).sum := by
    induction L with
    | nil => norm_num
    | cons w L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  change ((L.map g).sum : ℝ) / jointDen d n =
    (L.map fun w => (weightNum a d w : ℝ) / jointDen d w.length *
      (if valid (asSet w) then 1 else 0)).sum
  rw [hcast, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hl := (mem_wordsOf.mp hw).1
  have hv := hc w hl
  by_cases he : accept w = true
  · have he' := hv.mp he
    simp [g, he, he', hl, div_eq_mul_inv]
  · have he' : ¬ valid (asSet w) := fun h => he (hv.mpr h)
    simp [g, he, he']

end OMA.S_mo_52961

namespace OMA.S_mo_52961

def positiveLabels (n : ℕ) : List ℕ := (List.range n).map (· + 1)

theorem mem_positiveLabels {n i : ℕ} : i ∈ positiveLabels n ↔ 1 ≤ i ∧ i ≤ n := by
  simp only [positiveLabels, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨hi, hni⟩
    exact ⟨i - 1, by omega, by omega⟩

theorem primrec_positiveLabels : Primrec positiveLabels := by
  have h : Primrec₂ (fun (_ : ℕ) (x : ℕ) => x + 1) := Primrec.succ.comp Primrec.snd
  exact Primrec.list_map Primrec.list_range h

def selectedLabels (w : List Bool) : List ℕ :=
  (positiveLabels w.length).filter (windowBit w)

theorem selectedLabels_mem (w : List Bool) (i : ℕ) : i ∈ selectedLabels w ↔ i ∈ asSet w := by
  rw [selectedLabels, List.mem_filter, windowBit_correct, mem_positiveLabels]
  constructor
  · exact And.right
  · intro hi
    exact ⟨mem_Icc.mp (asSet_subset w hi), hi⟩

theorem selectedLabels_nodup (w : List Bool) : (selectedLabels w).Nodup := by
  apply List.Nodup.filter
  exact List.Nodup.map Nat.succ_injective (List.nodup_range)

theorem selectedLabels_toFinset (w : List Bool) : (selectedLabels w).toFinset = asSet w := by
  ext i
  exact List.mem_toFinset.trans (selectedLabels_mem w i)

theorem selectedLabels_card (w : List Bool) : (selectedLabels w).length = (asSet w).card := by
  rw [← selectedLabels_toFinset, List.toFinset_card_of_nodup (selectedLabels_nodup w)]

theorem primrec_filter₂ {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → β → Bool} (hp : Primrec₂ p) :
    Primrec₂ (fun (x : α) (L : List β) => L.filter (p x)) := by
  let X := (α × List β) × (β × List β)
  have hhead : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have htail : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂ (fun (a : α × List β) (v : β × List β) =>
      bif p a.1 v.1 then v.1 :: v.2 else v.2) :=
    Primrec.cond (hp.comp (Primrec.fst.comp Primrec.fst) hhead)
      (Primrec.list_cons.comp hhead htail) htail
  have hr := Primrec.list_foldr Primrec.snd (Primrec.const []) hstep
  exact hr.of_eq fun ⟨x, L⟩ => by
    induction L with
    | nil => rfl
    | cons b L ih => cases h : p x b <;> simp_all

theorem primrec_selectedLabels : Primrec selectedLabels :=
  (primrec_filter₂ primrec_windowBit).comp Primrec.id (primrec_positiveLabels.comp Primrec.list_length)

def encodeSet (n : ℕ) (S : Finset ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => decide (n - i.val ∈ S))

theorem encodeSet_length (n : ℕ) (S : Finset ℕ) : (encodeSet n S).length = n := List.length_ofFn

theorem asSet_encodeSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ numbered n) :
    asSet (encodeSet n S) = S := by
  ext i
  rw [asSet_mem, encodeSet_length]
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · have hix : n - i < (encodeSet n S).length := by rw [encodeSet_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
    simp only [Option.getD_some, hi.1, hi.2, true_and]
    have he : (encodeSet n S)[n - i]'hix = decide (i ∈ S) := by
      have h : n - (n - i) = i := by omega
      simp only [encodeSet, List.getElem_ofFn, h]
    rw [he]
    simp
  · have hnin : i ∉ S := fun h => hi (mem_Icc.mp (hS h))
    exact iff_of_false (fun h => hi ⟨h.1, h.2.1⟩) hnin

def wordWithin (w v : List Bool) : Bool := (selectedLabels w).all (windowBit v)

theorem wordWithin_correct (w v : List Bool) : wordWithin w v = true ↔ asSet w ⊆ asSet v := by
  simp [wordWithin, List.all_eq_true, selectedLabels_mem, windowBit_correct, Finset.subset_iff]

theorem primrec_wordWithin : Primrec₂ wordWithin :=
  (primrec_list_all₂ primrec_windowBit).comp Primrec.snd (primrec_selectedLabels.comp Primrec.fst)

def weightedCode (n h : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => if n - i.val ∈ S then w (n - i.val) else 0)

def coeffWord (l : List ℕ) : List Bool := l.map (fun x => decide (0 < x))

theorem coeffWord_length (l : List ℕ) : (coeffWord l).length = l.length := by simp [coeffWord]

theorem primrec_coeffWord : Primrec coeffWord := by
  have hc : Primrec₂ (fun (_ : List ℕ) (x : ℕ) => decide (0 < x)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
  exact Primrec.list_map Primrec.id hc

def coeffAt (l : List ℕ) (i : ℕ) : ℕ := l.getD (l.length - i) 0

theorem primrec_coeffAt : Primrec₂ coeffAt :=
  (Primrec.list_getD 0).comp Primrec.fst
    (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)

theorem coeffWord_mem (l : List ℕ) (i : ℕ) :
    i ∈ asSet (coeffWord l) ↔ 1 ≤ i ∧ i ≤ l.length ∧ 0 < coeffAt l i := by
  rw [asSet_mem, coeffWord_length]
  by_cases hi : 1 ≤ i ∧ i ≤ l.length
  · have hlt : l.length - i < l.length := by omega
    have hlt' : l.length - i < (coeffWord l).length := by simpa only [coeffWord_length] using hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
    simp [coeffAt, coeffWord, List.getElem?_eq_getElem hlt]
  · exact iff_of_false (fun h => hi ⟨h.1, h.2.1⟩) (fun h => hi ⟨h.1, h.2.1⟩)

theorem coeffAt_code {n h : ℕ} (w : ℕ → ℕ) {S : Finset ℕ} {i : ℕ} (hi : 1 ≤ i ∧ i ≤ n) :
    coeffAt (weightedCode n h w S) i = if i ∈ S then w i else 0 := by
  have hlen : (weightedCode n h w S).length = n := List.length_ofFn
  simp only [coeffAt, hlen, List.getD_eq_getElem?_getD]
  have hlt : n - i < (weightedCode n h w S).length := by rw [hlen]; omega
  rw [List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, weightedCode, List.getElem_ofFn, Fin.val_mk]
  have h : n - (n - i) = i := by omega
  rw [h]

theorem weightedCode_spec {n h : ℕ} (w : ℕ → ℕ) {S : Finset ℕ}
    (hS : S ⊆ numbered n) (hw : ∀ i ∈ S, 0 < w i ∧ w i ≤ h) :
    (weightedCode n h w S ∈ wordsOf (List.range (h + 1)) n) ∧
      asSet (coeffWord (weightedCode n h w S)) = S := by
  constructor
  · rw [mem_wordsOf]
    refine ⟨List.length_ofFn, ?_⟩
    intro i hi
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
    subst i
    by_cases h : n - j.val ∈ S
    · simp only [if_pos h, List.mem_range]
      exact Nat.lt_succ_of_le (hw _ h).2
    · simp [h]
  · ext i
    rw [coeffWord_mem]
    have hlen : (weightedCode n h w S).length = n := List.length_ofFn
    rw [hlen]
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [coeffAt_code w hi]
      by_cases hin : i ∈ S
      · simp [hi.1, hi.2, hin, (hw _ hin).1]
      · simp [hin]
    · have hn : i ∉ S := fun hiS => hi (mem_Icc.mp (hS hiS))
      exact iff_of_false (fun h => hi ⟨h.1, h.2.1⟩) hn

def weightedTotal (l : List ℕ) : ℕ :=
  ((selectedLabels (coeffWord l)).map (fun i => coeffAt l i * i)).sum

theorem weightedTotal_eq (l : List ℕ) :
    weightedTotal l = ∑ i ∈ asSet (coeffWord l), coeffAt l i * i := by
  rw [← selectedLabels_toFinset,
    List.sum_toFinset (fun i => coeffAt l i * i) (selectedLabels_nodup _)]
  rfl

theorem primrec_weightedTotal : Primrec weightedTotal :=
  primrec_list_sum_nat.comp (Primrec.list_map (primrec_selectedLabels.comp primrec_coeffWord)
    (Primrec.nat_mul.comp primrec_coeffAt Primrec.snd))

def coefficientOK (s : ℕ) (W : List Bool) (l : List ℕ) : Bool :=
  bif wordWithin (coeffWord l) W then
    bif decide ((selectedLabels (coeffWord l)).length = s) then
      decide (weightedTotal l = W.length)
    else false
  else false

theorem primrec_coefficientOK :
    Primrec₂ (fun x : ℕ × List Bool => coefficientOK x.1 x.2) := by
  let X := (ℕ × List Bool) × List ℕ
  have hc : Primrec (fun x : X => coeffWord x.2) := primrec_coeffWord.comp Primrec.snd
  have hn : Primrec (fun x : X => (selectedLabels (coeffWord x.2)).length) :=
    Primrec.list_length.comp (primrec_selectedLabels.comp hc)
  have hs : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hW : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have ht := primrec_weightedTotal.comp (Primrec.snd : Primrec (Prod.snd : X → List ℕ))
  exact Primrec.cond (primrec_wordWithin.comp hc hW)
    (Primrec.cond (Primrec.beq.comp hn hs)
      (Primrec.beq.comp ht (Primrec.list_length.comp hW)) (Primrec.const false))
    (Primrec.const false)

theorem coefficientOK_correct {h s : ℕ} (W : List Bool) (l : List ℕ)
    (hl : l ∈ wordsOf (List.range (h + 1)) W.length) (hgood : coefficientOK s W l = true) :
    asSet (coeffWord l) ∈ weightedSupports (↑(asSet W) : Set ℕ) h s W.length := by
  have hh : wordWithin (coeffWord l) W = true ∧
      (selectedLabels (coeffWord l)).length = s ∧ weightedTotal l = W.length := by
    unfold coefficientOK at hgood
    cases hb : wordWithin (coeffWord l) W <;> simp_all
  refine mem_weightedSupports.mpr ⟨(selectedLabels_card _).symm.trans hh.2.1,
    (wordWithin_correct _ _).mp hh.1, coeffAt l, ?_, (weightedTotal_eq l).symm.trans hh.2.2⟩
  intro i hi
  obtain ⟨hi₁, hi₂, hi₃⟩ := (coeffWord_mem l i).mp hi
  have hlt : l.length - i < l.length := by omega
  have hm : coeffAt l i ∈ l := by
    simp only [coeffAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem _
  have hb := (mem_wordsOf.mp hl).2 _ hm
  exact ⟨hi₃, Nat.le_of_lt_succ (List.mem_range.mp hb)⟩

theorem coefficientOK_complete {h s : ℕ} (W : List Bool) {S : Finset ℕ}
    (hS : S ∈ weightedSupports (↑(asSet W) : Set ℕ) h s W.length) :
    ∃ l ∈ wordsOf (List.range (h + 1)) W.length,
      coefficientOK s W l = true ∧ asSet (coeffWord l) = S := by
  obtain ⟨hcard, hsub, w, hw, hsum⟩ := mem_weightedSupports.mp hS
  have hS' : S ⊆ numbered W.length := fun i hi => asSet_subset W (hsub i hi)
  let l := weightedCode W.length h w S
  obtain ⟨hl, hl'⟩ := weightedCode_spec w hS' hw
  refine ⟨l, hl, ?_, hl'⟩
  have ht : weightedTotal l = W.length := by
    rw [weightedTotal_eq, hl', ← hsum]
    apply sum_congr rfl
    intro i hi
    have hip := mem_Icc.mp (hS' hi)
    rw [coeffAt_code w hip, if_pos hi]
  have hn : (selectedLabels (coeffWord l)).length = s := by
    rw [selectedLabels_card, hl', hcard]
  have hW : wordWithin (coeffWord l) W = true := by
    apply (wordWithin_correct _ _).mpr
    rwa [hl']
  simp [coefficientOK, hW, hn, ht]

theorem primrec_harmonicFloor : Primrec harmonicFloor :=
  Primrec.nat_div.comp (Primrec.fst.comp harmonicData_primrec) (Primrec.snd.comp harmonicData_primrec)

theorem primrec_matchThreshold (h E : ℕ) : Primrec₂ (matchThreshold h E) := by
  have hS : Primrec (fun x : ℕ × ℕ => decide (x.2 = h)) :=
    Primrec.beq.comp Primrec.snd (Primrec.const h)
  exact (Primrec.cond hS
    (Primrec.nat_mul.comp (Primrec.const E) (Primrec.succ.comp (primrec_harmonicFloor.comp Primrec.fst)))
    (Primrec.const (6 * h))).of_eq (fun x => by
      by_cases hs : x.2 = h <;> simp [matchThreshold, hs])

def disjointWords (w v : List ℕ) : Bool :=
  (selectedLabels (coeffWord w)).all (fun i => !(windowBit (coeffWord v) i))

theorem disjointWords_correct (w v : List ℕ) :
    disjointWords w v = true ↔ Disjoint (asSet (coeffWord w)) (asSet (coeffWord v)) := by
  simp [disjointWords, List.all_eq_true, selectedLabels_mem, Finset.disjoint_left,
    ← windowBit_correct, Bool.not_eq_true]

theorem primrec_disjointWords : Primrec₂ disjointWords := by
  have hbit : Primrec₂ (fun (v : List ℕ) (i : ℕ) => windowBit (coeffWord v) i) :=
    primrec_windowBit.comp (primrec_coeffWord.comp Primrec.fst) Primrec.snd
  have hn : Primrec₂ (fun (v : List ℕ) (i : ℕ) => !(windowBit (coeffWord v) i)) :=
    (Primrec.cond hbit (Primrec.const false) (Primrec.const true)).of_eq (fun x => by
      cases windowBit (coeffWord x.1) x.2 <;> rfl)
  exact (primrec_list_all₂ hn).comp Primrec.snd
    (primrec_selectedLabels.comp (primrec_coeffWord.comp Primrec.fst))

def matchingWords : List (List ℕ) → Bool
  | [] => true
  | l :: L => (L.all (disjointWords l)) && matchingWords L

theorem matchingWords_correct (L : List (List ℕ)) :
    matchingWords L = true ↔ (L.map (fun l => asSet (coeffWord l))).Pairwise Disjoint := by
  induction L with
  | nil => simp [matchingWords]
  | cons l L ih =>
    simp [matchingWords, ih, List.all_eq_true, List.pairwise_cons, disjointWords_correct]

theorem primrec_matchingWords : Primrec matchingWords := by
  let X := List (List ℕ) × (List ℕ × List (List ℕ) × Bool)
  have hl : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hL : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have htail : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ (fun (_ : List (List ℕ)) (x : List ℕ × List (List ℕ) × Bool) =>
      bif x.2.1.all (disjointWords x.1) then x.2.2 else false) :=
    Primrec.cond ((primrec_list_all₂ primrec_disjointWords).comp hl hL) htail (Primrec.const false)
  have hr := Primrec.list_rec Primrec.id (Primrec.const true) hstep
  exact hr.of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih =>
      cases hL' : L.all (disjointWords l) <;> simp_all [matchingWords]

theorem list_disjoint_matching {α : Type} [DecidableEq α] {L : List (Finset α)}
    (hL : L.Pairwise Disjoint) : IsMatching L.toFinset := by
  induction L with
  | nil =>
    intro S hS
    simp at hS
  | cons U L ih =>
    have hL' := List.pairwise_cons.mp hL
    intro S hS T hT he
    simp only [List.toFinset_cons, mem_insert] at hS hT
    rcases hS with rfl | hS
    · rcases hT with rfl | hT
      · exact (he rfl).elim
      · exact hL'.1 T (List.mem_toFinset.mp hT)
    · rcases hT with rfl | hT
      · exact (hL'.1 S (List.mem_toFinset.mp hS)).symm
      · exact ih hL'.2 S hS T hT he

theorem list_disjoint_nodup {α : Type} [DecidableEq α] {L : List (Finset α)}
    (hL : L.Pairwise Disjoint) (hne : ∀ S ∈ L, S.Nonempty) : L.Nodup := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (List.pairwise_cons.mp hL).2 (fun T ht => hne T (List.mem_cons_of_mem _ ht))⟩
    intro hs
    obtain ⟨x, hx⟩ := hne S List.mem_cons_self
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hL).1 _ hs) hx hx

theorem list_pairwise_of_matching {α : Type} [DecidableEq α] {L : List (Finset α)}
    (hn : L.Nodup) (hm : IsMatching L.toFinset) : L.Pairwise Disjoint := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hn).2 ?_⟩
    · intro T hT
      exact hm _ (List.mem_toFinset.mpr List.mem_cons_self) _
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hT))
        (fun h => (List.nodup_cons.mp hn).1 (h.symm ▸ hT))
    · intro T ht U hu hne
      exact hm _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp ht)))
        _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hu))) hne

def matchingBadAtBool (h E s : ℕ) (w : List Bool) : Bool :=
  (wordsOf (wordsOf (List.range (h + 1)) w.length) (matchThreshold h E w.length s)).any
    (fun L => bif L.all (coefficientOK s w) then matchingWords L else false)

theorem primrec_matchingBadAtBool (h E : ℕ) : Primrec₂ (matchingBadAtBool h E) := by
  let X := ℕ × List Bool
  have hS : Primrec (fun x : X => x.1) := Primrec.fst
  have hW : Primrec (fun x : X => x.2) := Primrec.snd
  have hWL : Primrec (fun x : X => x.2.length) := Primrec.list_length.comp hW
  have hc := primrec_wordsOf.comp (Primrec.const (List.range (h + 1))) hWL
  have hT := (primrec_matchThreshold h E).comp hWL hS
  have hL := primrec_wordsOf.comp hc hT
  have hok : Primrec₂ (fun (x : X) (L : List (List ℕ)) =>
      bif L.all (coefficientOK x.1 x.2) then matchingWords L else false) :=
    Primrec.cond ((primrec_list_all₂ primrec_coefficientOK).comp Primrec.fst Primrec.snd)
      (primrec_matchingWords.comp Primrec.snd) (Primrec.const false)
  exact (primrec_list_any₂ hok).comp Primrec.id hL

theorem matchingBadAtBool_correct {h E s : ℕ} (hs : 1 ≤ s) (w : List Bool) :
    matchingBadAtBool h E s w = true ↔ matchingBadAt h E w.length s (asSet w) := by
  classical
  rw [matchingBadAtBool, List.any_eq_true]
  constructor
  · rintro ⟨L, hL, hpred⟩
    obtain ⟨hlen, hwords⟩ := mem_wordsOf.mp hL
    have hOK : L.all (coefficientOK s w) = true := by
      by_contra! h
      simp [h] at hpred
    rw [hOK, Bool.cond_true] at hpred
    let T := L.map (fun l => asSet (coeffWord l))
    have hmatch : T.Pairwise Disjoint := (matchingWords_correct L).mp hpred
    have hsub : T.toFinset ⊆ weightedSupports (↑(asSet w) : Set ℕ) h s w.length := by
      intro S hS
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      exact coefficientOK_correct w l (hwords l hl) ((List.all_eq_true.mp hOK) l hl)
    have hnd : T.Nodup := list_disjoint_nodup hmatch (fun S hS => by
      apply card_pos.mp
      rw [(mem_weightedSupports.mp (hsub (List.mem_toFinset.mpr hS))).1]
      exact hs)
    refine ⟨T.toFinset, hsub, ?_, list_disjoint_matching hmatch⟩
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  · rintro ⟨T, hsub, hcard, hmatch⟩
    have hex (S : ↥T) := coefficientOK_complete w (hsub S.property)
    let code (S : ↥T) := (hex S).choose
    let L := T.attach.toList.map code
    have hwords (l : List ℕ) (hl : l ∈ L) :
        l ∈ wordsOf (List.range (h + 1)) w.length ∧ coefficientOK s w l = true := by
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨(hex S).choose_spec.1, (hex S).choose_spec.2.1⟩
    refine ⟨L, mem_wordsOf.mpr ⟨by simp [L, hcard], fun l hl => (hwords l hl).1⟩, ?_⟩
    have hOK : L.all (coefficientOK s w) = true :=
      List.all_eq_true.mpr (fun l hl => (hwords l hl).2)
    rw [hOK, Bool.cond_true, matchingWords_correct]
    have hmap : L.map (fun l => asSet (coeffWord l)) = T.attach.toList.map Subtype.val := by
      rw [List.map_map]
      exact List.map_congr_left (fun S _ => (hex S).choose_spec.2.2)
    rw [hmap]
    have hnd : (T.attach.toList.map Subtype.val).Nodup :=
      List.Nodup.map Subtype.val_injective T.attach.nodup_toList
    apply list_pairwise_of_matching hnd
    intro S hS U hU hne
    have he (S : Finset ℕ) (hS : S ∈ (T.attach.toList.map Subtype.val).toFinset) : S ∈ T := by
      obtain ⟨S', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      exact S'.property
    exact hmatch _ (he S hS) _ (he U hU) hne

def matchingBadBool (h E : ℕ) (w : List Bool) : Bool :=
  (positiveLabels h).any (fun s => matchingBadAtBool h E s w)

theorem primrec_matchingBadBool (h E : ℕ) : Primrec (matchingBadBool h E) := by
  have hs : Primrec₂ (fun (w : List Bool) (s : ℕ) => matchingBadAtBool h E s w) :=
    (primrec_matchingBadAtBool h E).comp Primrec.snd Primrec.fst
  exact (primrec_list_any₂ hs).comp Primrec.id (Primrec.const (positiveLabels h))

theorem matchingBadBool_correct (h E : ℕ) (w : List Bool) :
    matchingBadBool h E w = true ↔ matchingBad h E w.length (asSet w) := by
  rw [matchingBadBool, List.any_eq_true, matchingBad]
  constructor
  · rintro ⟨s, hs, hy⟩
    have hs' := mem_positiveLabels.mp hs
    exact ⟨s, mem_Icc.mpr hs', (matchingBadAtBool_correct hs'.1 w).mp hy⟩
  · rintro ⟨s, hs, hy⟩
    have hs' := mem_Icc.mp hs
    exact ⟨s, mem_positiveLabels.mpr hs', (matchingBadAtBool_correct hs'.1 w).mpr hy⟩


theorem asSet_eq_of_getD {x y : List Bool} (h : x.length = y.length) (hs : asSet x = asSet y) :
    x = y := by
  apply List.ext_getElem h
  intro i hix hiy
  let j := x.length - i
  have hjx : 1 ≤ j ∧ j ≤ x.length := by dsimp [j]; omega
  have hjy : 1 ≤ j ∧ j ≤ y.length := by omega
  have hix' : x.length - j = i := by dsimp [j]; omega
  have hiy' : y.length - j = i := by omega
  have hx := asSet_mem x j
  have hy := asSet_mem y j
  rw [hs, hix'] at hx
  rw [hiy'] at hy
  simp only [hjx.1, hjx.2, true_and] at hx
  simp only [hjy.1, hjy.2, true_and] at hy
  have he := hx.symm.trans hy
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix,
    List.getElem?_eq_getElem hiy] at he
  cases hx : x[i] <;> cases hy : y[i] <;> simp_all

def plainOK (h : ℕ) (W v : List Bool) : Bool :=
  bif wordWithin v W then
    bif decide ((selectedLabels v).length = h ∧ (selectedLabels v).sum = W.length) then
      (selectedLabels v).all (fun i => decide (W.length / (2 * (h * h)) ≤ i))
    else false
  else false

theorem primrec_plainOK (h : ℕ) : Primrec₂ (plainOK h) := by
  let X := List Bool × List Bool
  have hA : Primrec (fun a : X => selectedLabels a.2) := primrec_selectedLabels.comp Primrec.snd
  have hw : Primrec (fun a : X => a.1.length) := Primrec.list_length.comp Primrec.fst
  have hC : PrimrecPred (fun a : X => (selectedLabels a.2).length = h) :=
    (show Primrec (fun a : X => decide ((selectedLabels a.2).length = h)) from
      Primrec.beq.comp (Primrec.list_length.comp hA) (Primrec.const h)).primrecPred
  have hS : PrimrecPred (fun a : X => (selectedLabels a.2).sum = a.1.length) :=
    (show Primrec (fun a : X => decide ((selectedLabels a.2).sum = a.1.length)) from
      Primrec.beq.comp (primrec_list_sum_nat.comp hA) hw).primrecPred
  have hQ : Primrec (fun a : X => a.1.length / (2 * (h * h))) :=
    Primrec.nat_div.comp hw (Primrec.const _)
  have hp : Primrec₂ (fun (q i : ℕ) => decide (q ≤ i)) := Primrec.nat_le.decide
  exact Primrec.cond (primrec_wordWithin.comp Primrec.snd Primrec.fst)
    (Primrec.cond (hC.and hS).decide ((primrec_list_all₂ hp).comp hQ hA) (Primrec.const false))
    (Primrec.const false)

theorem plainOK_correct (h : ℕ) (W v : List Bool) :
    plainOK h W v = true ↔
      asSet v ∈ (sumSupports (horizon h W.length) h W.length).filter (· ⊆ asSet W) := by
  have hsum : (selectedLabels v).sum = (asSet v).sum id := by
    rw [← selectedLabels_toFinset, List.sum_toFinset id (selectedLabels_nodup _)]
    simp
  have hiff (hsub : asSet v ⊆ asSet W) :
      (∀ i ∈ selectedLabels v, W.length / (2 * (h * h)) ≤ i) ↔
        asSet v ⊆ horizon h W.length := by
    constructor
    · intro hp i hi
      exact mem_Icc.mpr ⟨hp i ((selectedLabels_mem _ _).mpr hi),
        (mem_Icc.mp (asSet_subset W (hsub hi))).2⟩
    · intro hs i hi
      exact (mem_Icc.mp (hs ((selectedLabels_mem _ _).mp hi))).1
  by_cases hw : asSet v ⊆ asSet W
  · have htrue := (wordWithin_correct v W).mpr hw
    rw [plainOK, htrue, Bool.cond_true, mem_filter, mem_sumSupports]
    by_cases hcs : (selectedLabels v).length = h ∧ (selectedLabels v).sum = W.length
    · have hcard : (asSet v).card = h := (selectedLabels_card v).symm.trans hcs.1
      have ht : (asSet v).sum id = W.length := hsum.symm.trans hcs.2
      simp only [hcs, decide_true, Bool.cond_true, List.all_eq_true, decide_eq_true_eq,
        hcard, ht, hw, and_self, and_true]
      exact hiff hw
    · have hbad : ¬((asSet v).card = h ∧ (asSet v).sum id = W.length) := by
        simpa only [selectedLabels_card, hsum] using hcs
      have hnone : ¬(asSet v ⊆ horizon h W.length ∧
          (asSet v).card = h ∧ (asSet v).sum id = W.length) := fun he => hbad he.2
      exact iff_of_false (by simp [hcs]) (fun hh => hnone hh.1)
  · have hf : wordWithin v W = false := by
      cases he : wordWithin v W
      · rfl
      · exact (hw ((wordWithin_correct _ _).mp he)).elim
    simp [plainOK, hf, hw]

theorem bool_words_nodup (n : ℕ) : (wordsOf [false, true] n).Nodup := by
  induction n with
  | zero => simp [wordsOf]
  | succ n ih =>
    simp only [wordsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨ih.map (by intro x y e; simpa using e), ih.map (by intro x y e; simpa using e), ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

def supportCountWord (h : ℕ) (w : List Bool) : ℕ :=
  ((wordsOf [false, true] w.length).filter (plainOK h w)).length

theorem primrec_supportCountWord (h : ℕ) : Primrec (supportCountWord h) :=
  Primrec.list_length.comp ((primrec_filter₂ (primrec_plainOK h)).comp Primrec.id
    (primrec_wordsOf.comp (Primrec.const [false, true]) Primrec.list_length))

theorem supportCountWord_correct (h : ℕ) (w : List Bool) :
    supportCountWord h w =
      ((sumSupports (horizon h w.length) h w.length).filter (· ⊆ asSet w)).card := by
  let L := (wordsOf [false, true] w.length).filter (plainOK h w)
  have hnd : (L.map asSet).Nodup := by
    apply List.Nodup.map_on _ ((bool_words_nodup _).filter _)
    intro x hx y hy e
    exact asSet_eq_of_getD
      (((mem_wordsOf.mp (List.mem_of_mem_filter hx)).1).trans
        ((mem_wordsOf.mp (List.mem_of_mem_filter hy)).1).symm) e
  have hF : (L.map asSet).toFinset =
      (sumSupports (horizon h w.length) h w.length).filter (· ⊆ asSet w) := by
    ext S
    constructor
    · intro hS
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      exact (plainOK_correct h w v).mp (List.mem_filter.mp hv).2
    · intro hS
      have hs : S ⊆ numbered w.length :=
        fun x hx => asSet_subset w ((mem_filter.mp hS).2 hx)
      let v := encodeSet w.length S
      have hv : asSet v = S := asSet_encodeSet hs
      have hword : v ∈ wordsOf [false, true] w.length := by
        refine mem_wordsOf.mpr ⟨encodeSet_length _ _, ?_⟩
        intro b _
        cases b <;> simp
      have hgood : plainOK h w v = true := (plainOK_correct h w v).mpr (hv.symm ▸ hS)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hword, hgood⟩, hv⟩)
  rw [← hF, List.toFinset_card_of_nodup hnd, List.length_map]
  rfl

def lowerBadBool (h : ℕ) (w : List Bool) : Bool :=
  decide (supportCountWord h w * (harmonicData w.length).2 < (harmonicData w.length).1)

theorem primrec_lowerBadBool (h : ℕ) : Primrec (lowerBadBool h) :=
  (Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (primrec_supportCountWord h)
      (Primrec.snd.comp (harmonicData_primrec.comp Primrec.list_length)))
    (Primrec.fst.comp (harmonicData_primrec.comp Primrec.list_length))).decide

theorem lowerBadBool_correct (h : ℕ) (w : List Bool) :
    lowerBadBool h w = true ↔ lowerBad h w.length (asSet w) := by
  rw [lowerBadBool, decide_eq_true_eq, lowerBad, ← supportCountWord_correct,
    ← harmonicData_value w.length, lt_div_iff₀ (by exact_mod_cast harmonicData_den w.length)]
  exact_mod_cast (Iff.rfl : supportCountWord h w * (harmonicData w.length).2 <
    (harmonicData w.length).1 ↔ _)

def meanNumerator (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => meanNumerator a d n * d (n + 1) + a (n + 1) * jointDen d n

theorem primrec_meanNumerator {a d : ℕ → ℕ} (ha : Primrec a) (hd : Primrec d) :
    Primrec (meanNumerator a d) := by
  let X := ℕ × (ℕ × ℕ)
  have hn : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hs := Primrec.succ.comp hn
  have hr : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hc : Primrec₂ (fun (_ : ℕ) (x : ℕ × ℕ) =>
      x.2 * d (x.1 + 1) + a (x.1 + 1) * jointDen d x.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hr (hd.comp hs))
      (Primrec.nat_mul.comp (ha.comp hs) ((primrec_jointDen hd).comp hn))
  have h : Primrec (fun n : ℕ => @Nat.rec (fun _ => ℕ) 0
      (fun n v => v * d (n + 1) + a (n + 1) * jointDen d n) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 0) hc
  exact h.of_eq fun n => by induction n <;> simp_all [meanNumerator]

theorem meanNumerator_correct (a d : ℕ → ℕ) (hd : ∀ j, 0 < d j) (n : ℕ) :
    (meanNumerator a d n : ℝ) / jointDen d n = ∑ j ∈ Icc 1 n, ((a j : ℝ) / d j) := by
  induction n with
  | zero => simp [meanNumerator, jointDen]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, meanNumerator, jointDen]
    push_cast
    have hd₁ : (d (n + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hd _)
    have hd₂ : (jointDen d n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (jointDen_pos d hd _)
    field_simp

def countBadBool (h K : ℕ) (w : List Bool) : Bool :=
  let a := probabilityNum h K
  let n := w.length
  let H := harmonicData n
  let x := (selectedLabels w).length * jointDen probabilityDen n
  let y := meanNumerator a probabilityDen n
  decide (y * H.2 < max (x - y) (y - x) * H.1)

theorem primrec_countBadBool (h K : ℕ) : Primrec (countBadBool h K) := by
  have hn : Primrec (List.length : List Bool → ℕ) := Primrec.list_length
  have hH := harmonicData_primrec.comp hn
  have hx := Primrec.nat_mul.comp (Primrec.list_length.comp primrec_selectedLabels)
    ((primrec_jointDen probabilityDen_primrec).comp hn)
  have hy := (primrec_meanNumerator (probabilityNum_primrec h K) probabilityDen_primrec).comp hn
  exact (Primrec.nat_lt.comp (Primrec.nat_mul.comp hy (Primrec.snd.comp hH))
    (Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.nat_sub.comp hx hy)
      (Primrec.nat_sub.comp hy hx)) (Primrec.fst.comp hH))).decide

theorem cast_max_sub (x y : ℕ) :
    ((max (x - y) (y - x) : ℕ) : ℝ) = |(x : ℝ) - y| := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (Nat.zero_le _), Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (Nat.zero_le _), Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem countBadBool_correct (h K : ℕ) (w : List Bool) :
    countBadBool h K w = true ↔ countBad h K w.length (asSet w) := by
  let n := w.length
  let a := probabilityNum h K
  let d := probabilityDen
  let H := harmonicData n
  let D := jointDen d n
  let x := (selectedLabels w).length * D
  let y := meanNumerator a d n
  have hD : (0 : ℝ) < D := by exact_mod_cast jointDen_pos d probabilityDen_pos n
  have hH₂ : (0 : ℝ) < H.2 := by exact_mod_cast harmonicData_den n
  have hy : (y : ℝ) / D = meanCount h K n := meanNumerator_correct a d probabilityDen_pos n
  have hx : (x : ℝ) / D = ((asSet w).card : ℝ) := by
    dsimp [x]
    rw [selectedLabels_card, Nat.cast_mul, mul_div_cancel_right₀ _ hD.ne']
  change decide (y * H.2 < max (x - y) (y - x) * H.1) = true ↔
    meanCount h K n / (harmonic n : ℝ) < |((asSet w).card : ℝ) - meanCount h K n|
  rw [decide_eq_true_eq, ← hx, ← hy, ← harmonicData_value n, ← sub_div, abs_div, abs_of_pos hD]
  by_cases hn : 0 < n
  · have hh₁ : (0 : ℝ) < H.1 := by
      have h₀ : 0 < (H.1 : ℝ) / H.2 :=
        lt_of_lt_of_le zero_lt_one (harmonicData_value n ▸ one_le_harmonic_real hn)
      simpa using (lt_div_iff₀ hH₂).mp h₀
    rw [← cast_max_sub]
    have hcast : y * H.2 < max (x - y) (y - x) * H.1 ↔
        (y : ℝ) * H.2 < ((max (x - y) (y - x) : ℕ) : ℝ) * H.1 := by exact_mod_cast Iff.rfl
    rw [hcast, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) hD]
    change (y : ℝ) * H.2 < ((max (x - y) (y - x) : ℕ) : ℝ) * H.1 ↔
      (y : ℝ) / D * H.2 * D < ((max (x - y) (y - x) : ℕ) : ℝ) * H.1
    have he : (y : ℝ) / D * H.2 * D = (y : ℝ) * H.2 := by
      field_simp
    rw [he]
  · have hg : n = 0 := by omega
    have hw : w = [] := List.length_eq_zero_iff.mp hg
    subst w
    simp [n, x, y, H, D, meanNumerator, jointDen, harmonicData, selectedLabels, positiveLabels]

end OMA.S_mo_52961

open Filter Finset
open scoped Topology

namespace OMA.S_mo_52961

private noncomputable def segment (B : Set ℕ) (a n : ℕ) : Finset ℕ :=
  open Classical in (Icc a n).filter (· ∈ B)

private noncomputable def repSet (B : Set ℕ) (h n : ℕ) :
    Finset (Fin h → Fin (n + 1)) :=
  open Classical in univ.filter (fun f =>
    Monotone f ∧ (∀ i, (f i).val ∈ B) ∧ (∑ i, (f i).val) = n)

private theorem mem_segment {B : Set ℕ} {a n k : ℕ} :
    k ∈ segment B a n ↔ (a ≤ k ∧ k ≤ n) ∧ k ∈ B := by
  classical
  simp [segment]

private theorem mem_repSet {B : Set ℕ} {h n : ℕ} {f : Fin h → Fin (n + 1)} :
    f ∈ repSet B h n ↔ Monotone f ∧
      (∀ i, (f i).val ∈ B) ∧ (∑ i, (f i).val) = n := by
  classical
  simp [repSet]

private theorem card_repSet (B : Set ℕ) (h n : ℕ) :
    Fintype.card ↥(repSet B h n) = representations B h n := by
  rw [Fintype.card_coe]
  rfl

private theorem lower_count_power (B : Set ℕ) (h n : ℕ)
    {ι : Type} [Fintype ι] (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hinjK : Function.Injective k) :
    (∑ i, representations B h (k i)) ≤ (segment B 0 n).card ^ h := by
  classical
  let pack (x : Σ i, ↥(repSet B h (k i))) (j : Fin h) : ↥(segment B 0 n) :=
    ⟨(x.2.val j).val, mem_segment.mpr ⟨⟨Nat.zero_le _, by
      have h1 := (x.2.val j).isLt
      have h2 := hk x.1
      omega⟩, (mem_repSet.mp x.2.property).2.1 j⟩⟩
  have hinj : Function.Injective pack := by
    intro x y he
    have hf : ∀ i, (x.2.val i).val = (y.2.val i).val :=
      fun i => congrArg Subtype.val (congrFun he i)
    have hi : x.1 = y.1 := by
      apply hinjK
      rw [← (mem_repSet.mp x.2.property).2.2, ← (mem_repSet.mp y.2.property).2.2]
      exact sum_congr rfl (fun i _ => hf i)
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    change i = j at hi
    subst j
    congr 1
    apply Subtype.ext
    funext i
    exact Fin.ext (hf i)
  have hc : Fintype.card (Σ i, ↥(repSet B h (k i))) ≤
      Fintype.card (Fin h → ↥(segment B 0 n)) := Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_sigma, Fintype.card_pi] at hc
  simp only [card_repSet] at hc
  simpa only [Fintype.card_coe, prod_const, card_univ, Fintype.card_fin] using hc

private theorem upper_count_power (B : Set ℕ) {h : ℕ} (hh : 0 < h) (a n : ℕ) :
    (segment B a n).card ^ h ≤
      h.factorial * ∑ k : Icc a (h * n), representations B h k := by
  classical
  let total (f : Fin h → ↥(segment B a n)) := ∑ i, (f i).val
  have hl (f : Fin h → ↥(segment B a n)) (i : Fin h) : (f i).val ≤ total f :=
    single_le_sum (fun j _ => Nat.zero_le (f j).val) (mem_univ i)
  have hb (f : Fin h → ↥(segment B a n)) : total f ∈ Icc a (h * n) := by
    apply mem_Icc.mpr
    constructor
    · exact ((mem_segment.mp (f ⟨0, hh⟩).property).1.1).trans (hl f ⟨0, hh⟩)
    · change (∑ i : Fin h, (f i).val) ≤ h * n
      rw [← show (∑ _i : Fin h, n) = h * n by simp]
      exact sum_le_sum (fun i _ => (mem_segment.mp (f i).property).1.2)
  let asFin (f : Fin h → ↥(segment B a n)) (i : Fin h) : Fin (total f + 1) :=
    ⟨(f i).val, Nat.lt_succ_of_le (hl f i)⟩
  let pack (f : Fin h → ↥(segment B a n)) :
      Equiv.Perm (Fin h) × (Σ k : Icc a (h * n), ↥(repSet B h k)) :=
    ⟨Tuple.sort (asFin f), ⟨⟨total f, hb f⟩, ⟨asFin f ∘ Tuple.sort (asFin f),
      mem_repSet.mpr ⟨Tuple.monotone_sort (asFin f),
        fun i => (mem_segment.mp (f (Tuple.sort (asFin f) i)).property).2,
        Equiv.sum_comp (Tuple.sort (asFin f)) (fun i => (f i).val)⟩⟩⟩⟩
  have hval (f : Fin h → ↥(segment B a n)) (i : Fin h) :
      ((pack f).2.2.val i).val = (f ((pack f).1 i)).val := rfl
  have hinj : Function.Injective pack := by
    intro f g he
    have hp : (pack f).1 = (pack g).1 := congrArg Prod.fst he
    have hp' : (pack f).2 = (pack g).2 := congrArg Prod.snd he
    funext i
    apply Subtype.ext
    obtain ⟨j, rfl⟩ := ((pack f).1).surjective i
    rw [← hval f j, hp, ← hval g j]
    exact congrArg (fun x : Σ k : Icc a (h * n), ↥(repSet B h k) =>
      (x.2.val j).val) hp'
  have hc : Fintype.card (Fin h → ↥(segment B a n)) ≤
      Fintype.card (Equiv.Perm (Fin h) × (Σ k : Icc a (h * n), ↥(repSet B h k))) :=
    Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_pi] at hc
  simp only [card_repSet] at hc
  simpa only [Fintype.card_perm, Fintype.card_coe, prod_const, card_univ,
    Fintype.card_fin] using hc

private theorem segment_zero_bound (B : Set ℕ) (n : ℕ) :
    (segment B 0 n).card ≤ (segment B 1 n).card + 1 := by
  classical
  have hsub : segment B 0 n ⊆ insert 0 (segment B 1 n) := by
    intro k hk
    obtain ⟨⟨_, hkn⟩, hkB⟩ := mem_segment.mp hk
    by_cases he : k = 0
    · simp [he]
    · exact mem_insert_of_mem (mem_segment.mpr ⟨⟨by omega, hkn⟩, hkB⟩)
  exact (card_le_card hsub).trans (card_insert_le _ _)

private theorem segment_trunc_bound (B : Set ℕ) (a n : ℕ) :
    (segment B 1 n).card ≤ (segment B a n).card + a := by
  classical
  have hsub : segment B 1 n ⊆ segment B a n ∪ range a := by
    intro k hk
    obtain ⟨⟨_, hkn⟩, hkB⟩ := mem_segment.mp hk
    by_cases hka : a ≤ k
    · exact mem_union_left _ (mem_segment.mpr ⟨⟨hka, hkn⟩, hkB⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  exact (card_le_card hsub).trans (by simpa using card_union_le (segment B a n) (range a))

private theorem count_eq_card (B : Set ℕ) (n : ℕ) : count B n = (segment B 1 n).card := rfl

private theorem growth_power {h n : ℕ} (hh : h ≠ 0) (hn : 1 ≤ n) :
    growth h n ^ h = (n : ℝ) * Real.log n := by
  have hbase : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  rw [growth, ← Real.rpow_natCast, ← Real.rpow_mul hbase,
    one_div_mul_cancel hhR, Real.rpow_one]

private theorem log_lower_sum (B : Set ℕ) (h : ℕ) (c : ℝ) (hc : 0 < c)
    (a : ℕ) (hl : ∀ k ≥ a, c * Real.log k ≤ representations B h k)
    {n : ℕ} (hn : 4 ≤ n) (ha : 2 * a ≤ n) :
    (c / 6) * ((n : ℝ) * Real.log n) ≤ ((segment B 0 n).card : ℝ) ^ h := by
  let k (i : Fin (n / 2)) := n - n / 2 + i.val
  have hk (i : Fin (n / 2)) : k i ≤ n := by
    have := i.isLt
    dsimp [k]
    omega
  have hi : Function.Injective k := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  have hlk (i : Fin (n / 2)) :
      c * (Real.log n / 2) ≤ (representations B h (k i) : ℝ) := by
    have hka : a ≤ k i := by dsimp [k]; omega
    have h2k : 2 ≤ k i := by dsimp [k]; omega
    have hnk : n ≤ 2 * k i := by dsimp [k]; omega
    have hkR : (2 : ℝ) ≤ k i := by exact_mod_cast h2k
    have hnkR : (n : ℝ) ≤ 2 * (k i : ℝ) := by exact_mod_cast hnk
    have hsq : (n : ℝ) ≤ (k i : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k i by positivity) (sub_nonneg.mpr hkR)]
    have hlog := Real.log_le_log (show (0 : ℝ) < n by positivity) hsq
    rw [Real.log_pow] at hlog
    exact (mul_le_mul_of_nonneg_left (show Real.log n / 2 ≤ Real.log (k i) by
      norm_num at hlog
      linarith) hc.le).trans (hl _ hka)
  have hsum : (∑ i, (representations B h (k i) : ℝ)) ≤
      ((segment B 0 n).card : ℝ) ^ h := by
    exact_mod_cast lower_count_power B h n k hk hi
  have hmul : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    (c / 6) * ((n : ℝ) * Real.log n) ≤ (n / 2 : ℕ) * (c * (Real.log n / 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right hmul (mul_nonneg hc.le hlog)]
    _ = ∑ _i : Fin (n / 2), c * (Real.log n / 2) := by simp
    _ ≤ ∑ i, (representations B h (k i) : ℝ) := sum_le_sum fun i _ => hlk i
    _ ≤ _ := hsum

private theorem pos_count_of_positive_rep (B : Set ℕ) (h n : ℕ) (hn : 0 < n)
    (hr : 0 < representations B h n) : 1 ≤ (segment B 1 n).card := by
  classical
  change 0 < (repSet B h n).card at hr
  obtain ⟨f, hf⟩ := card_pos.mp hr
  obtain ⟨_, hfB, hsum⟩ := mem_repSet.mp hf
  suffices ∃ i, 0 < (f i).val by
    obtain ⟨i, hi⟩ := this
    exact card_pos.mpr ⟨(f i).val, mem_segment.mpr
      ⟨⟨hi, Nat.lt_succ_iff.mp (f i).isLt⟩, hfB i⟩⟩
  by_contra! h
  have hz : (∑ i, (f i).val) = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
  omega

private theorem log_upper_sum (B : Set ℕ) {h : ℕ} (hh : 0 < h)
    (C : ℝ) (hC : 0 < C) (a : ℕ)
    (hu : ∀ k ≥ a, (representations B h k : ℝ) ≤ C * Real.log k)
    {n : ℕ} (hn : 1 ≤ n) (hhn : h ≤ n) :
    ((segment B a n).card : ℝ) ^ h ≤
      (h.factorial * ((h : ℝ) + 1) * (2 * C)) * ((n : ℝ) * Real.log n) := by
  classical
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogH : Real.log (h : ℝ) ≤ Real.log n :=
    Real.log_le_log hhR (by exact_mod_cast hhn)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hterm (k : ↥(Icc a (h * n))) :
      (representations B h k : ℝ) ≤ 2 * C * Real.log n := by
    obtain ⟨hak, hk⟩ := mem_Icc.mp k.property
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    by_cases hkpos : 0 < k.val
    · have hkR : (k.val : ℝ) ≤ (h : ℝ) * n := by exact_mod_cast hk
      have hlogs := Real.log_le_log (show (0 : ℝ) < k.val by exact_mod_cast hkpos) hkR
      rw [Real.log_mul hhR.ne' hnR.ne'] at hlogs
      exact (hu _ hak).trans (by
        have hm := mul_le_mul_of_nonneg_left hlogs hC.le
        have hnlog := mul_le_mul_of_nonneg_left hlogH hC.le
        linarith)
    · have hkz : k.val = 0 := by omega
      have hz := hu _ hak
      rw [hkz, Nat.cast_zero, Real.log_zero, mul_zero] at hz
      change (representations B h k.val : ℝ) ≤ _
      rw [hkz]
      exact hz.trans (by positivity)
  have hsize : ((Icc a (h * n)).card : ℝ) ≤ ((h : ℝ) + 1) * n := by
    exact_mod_cast (show (Icc a (h * n)).card ≤ (h + 1) * n by
      rw [Nat.card_Icc, Nat.add_mul, one_mul]
      omega)
  have hcomb : ((segment B a n).card : ℝ) ^ h ≤
      h.factorial * ∑ k : Icc a (h * n), (representations B h k : ℝ) := by
    exact_mod_cast upper_count_power B hh a n
  calc
    _ ≤ (h.factorial : ℝ) * ∑ k : Icc a (h * n), (representations B h k : ℝ) := hcomb
    _ ≤ (h.factorial : ℝ) * ∑ _k : Icc a (h * n), 2 * C * Real.log n := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hterm k) (Nat.cast_nonneg _)
    _ = (h.factorial : ℝ) * ((Icc a (h * n)).card * (2 * C * Real.log n)) := by
      simp
    _ ≤ (h.factorial : ℝ) * ((((h : ℝ) + 1) * n) * (2 * C * Real.log n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem logarithmic_count_bounds {h : ℕ} (hh : 2 ≤ h) (B : Set ℕ)
    (hB : logarithmic B h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, c * growth h n ≤ count B n ∧ count B n ≤ C * growth h n := by
  obtain ⟨c, C, hc, hC, hlog⟩ := hB
  obtain ⟨a, ha⟩ := eventually_atTop.mp hlog
  let X : ℝ := h.factorial * ((h : ℝ) + 1) * (2 * C)
  let u : ℝ := 1 / (h : ℝ)
  have hh0 : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hu : 0 < u := one_div_pos.mpr hhR
  have hX : 0 < X := by dsimp [X]; positivity
  refine ⟨(c / 6) ^ u / 2, X ^ u + a, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (2 * a),
    eventually_ge_atTop h] with n hn hna hhn
  have hn1 : 1 ≤ n := by omega
  have hna' : a ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hbase : 1 ≤ (n : ℝ) * Real.log n := by
    have hlog2 := Real.log_two_gt_d9
    have h2n : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    have h := mul_nonneg (sub_nonneg.mpr hnR) hlogn.le
    linarith
  have hG : 1 ≤ growth h n := Real.one_le_rpow hbase hu.le
  have hGpow := growth_power (Nat.ne_of_gt hh0) hn1
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ u) ^ h = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have hmul : u * h = 1 := one_div_mul_cancel hhR.ne'
    rw [hmul, Real.rpow_one]
  have hposRep : 0 < representations B h n := by
    have hp := (mul_pos hc hlogn).trans_le (ha n hna').1
    exact_mod_cast hp
  have hposCount : (1 : ℝ) ≤ (segment B 1 n).card := by
    exact_mod_cast pos_count_of_positive_rep B h n (by omega) hposRep
  have hzero : ((segment B 0 n).card : ℝ) ≤ (segment B 1 n).card + 1 := by
    exact_mod_cast segment_zero_bound B n
  have htrunc : ((segment B 1 n).card : ℝ) ≤ (segment B a n).card + a := by
    exact_mod_cast segment_trunc_bound B a n
  have hlow := log_lower_sum B h c hc a (fun k hk => (ha k hk).1) hn hna
  have hupp := log_upper_sum B hh0 C hC a (fun k hk => (ha k hk).2) hn1 hhn
  change ((segment B a n).card : ℝ) ^ h ≤ X * ((n : ℝ) * Real.log n) at hupp
  rw [count_eq_card]
  constructor
  · have hhroot : (c / 6) ^ u * growth h n ≤ (segment B 0 n).card := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.ne_of_gt hh0)).mp
      simpa only [mul_pow, hpow (c / 6) (by positivity), hGpow] using hlow
    nlinarith
  · have hhroot : ((segment B a n).card : ℝ) ≤ X ^ u * growth h n := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.ne_of_gt hh0)).mp
      simpa only [mul_pow, hpow X hX.le, hGpow] using hupp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hG)]

end OMA.S_mo_52961

open Filter
open scoped Topology

namespace OMA.S_mo_52961

theorem computable_prefix_search
    (good : List Bool → Prop) (probe : List Bool → ℕ → Option (List Bool))
    (hprobe : Computable₂ probe) (hroot : good [])
    (hcorrect : ∀ p, good p → ∀ t q, q ∈ probe p t → good q ∧ ∃ b, q = b :: p)
    (hnext : ∀ p, good p → ∃ t q, q ∈ probe p t) :
    ∃ f : ℕ → Bool, Computable f ∧ ∃ p : ℕ → List Bool,
      p 0 = [] ∧ (∀ n, p (n + 1) = f n :: p n) ∧ ∀ n, good (p n) := by
  let step (p : List Bool) : Part (List Bool) := Nat.rfindOpt (probe p)
  have hstep : Partrec step := Partrec.rfindOpt hprobe
  let run (n : ℕ) : Part (List Bool) :=
    Nat.rec (Part.some ([] : List Bool)) (fun _ prev => prev.bind step) n
  have hrun : Partrec run := by
    have hbody : Partrec₂ (fun (_ : ℕ) (x : ℕ × List Bool) => step x.2) :=
      hstep.comp (Computable.snd.comp Computable.snd)
    exact Partrec.nat_rec Computable.id (Partrec.const' (Part.some ([] : List Bool))) hbody
  have hex (n : ℕ) : ∃ p, p ∈ run n ∧ good p := by
    induction n with
    | zero => exact ⟨[], Part.mem_some _, hroot⟩
    | succ n ih =>
      obtain ⟨p, hp, hgood⟩ := ih
      have hs : (step p).Dom := Nat.rfindOpt_dom.mpr (hnext p hgood)
      let q := (step p).get hs
      have hq : q ∈ step p := Part.get_mem hs
      obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hq
      exact ⟨q, Part.mem_bind hp hq, (hcorrect p hgood t q ht).1⟩
  let branch (n : ℕ) := (run n).get ((hex n).choose_spec.1).1
  have hmem (n : ℕ) : branch n ∈ run n := Part.get_mem _
  have hgood (n : ℕ) : good (branch n) := by
    obtain ⟨p, hp, hg⟩ := hex n
    change good ((run n).get _)
    rwa [Part.get_eq_of_mem hp]
  have hpcomp : Computable branch := hrun.of_eq_tot hmem
  let f (n : ℕ) := (branch (n + 1)).headI
  have hfcomp : Computable f := Primrec.list_headI.to_comp.comp (hpcomp.comp Computable.succ)
  refine ⟨f, hfcomp, branch, ?_, ?_, hgood⟩
  · exact Part.get_eq_of_mem (Part.mem_some _) _
  · intro n
    have hs : (step (branch n)).Dom := Nat.rfindOpt_dom.mpr (hnext _ (hgood n))
    let q := (step (branch n)).get hs
    have hq : q ∈ step (branch n) := Part.get_mem hs
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hq
    obtain ⟨b, hb⟩ := (hcorrect _ (hgood n) t q ht).2
    have hq' : branch (n + 1) = q := Part.get_eq_of_mem (Part.mem_bind (hmem n) hq) _
    have hp : branch (n + 1) = b :: branch n := hq'.trans hb
    have hf : f n = b := by simp [f, hp]
    rwa [hf]

theorem computable_prefixes_of_mass
    (mass : List Bool → ℕ → ℝ) (error : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hmass : ∀ p t, p.length ≤ t → ∀ u ≥ t, mass p t - error t ≤ mass p u)
    (hsplit : ∀ p t, p.length < t →
      mass p t = mass (false :: p) t + mass (true :: p) t)
    (hroot : ∃ t, error t < mass [] t)
    (hcheck : Computable₂ fun p t => decide (p.length ≤ t ∧ error t < mass p t)) :
    ∃ f : ℕ → Bool, Computable f ∧ ∃ p : ℕ → List Bool,
      p 0 = [] ∧ (∀ n, p (n + 1) = f n :: p n) ∧
      ∀ n, ∃ t, (p n).length ≤ t ∧ error t < mass (p n) t := by
  let good (p : List Bool) := ∃ t, p.length ≤ t ∧ error t < mass p t
  let check (b : Bool) (x : List Bool × ℕ) :=
    decide ((b :: x.1).length ≤ x.2 ∧ error x.2 < mass (b :: x.1) x.2)
  have hcheck' (b : Bool) : Computable (check b) :=
    hcheck.comp (Computable.list_cons.comp (Computable.const b) Computable.fst) Computable.snd
  let probe (p : List Bool) (t : ℕ) : Option (List Bool) :=
    bif check false (p, t) then some (false :: p)
    else bif check true (p, t) then some (true :: p) else none
  have hprobe : Computable₂ probe := by
    have hsome (b : Bool) : Computable (fun x : List Bool × ℕ => some (b :: x.1)) :=
      Computable.option_some.comp (Computable.list_cons.comp
        (Computable.const b) Computable.fst)
    exact (Computable.cond (hcheck' false) (hsome false)
      (Computable.cond (hcheck' true) (hsome true) (Computable.const none))).to₂
  apply computable_prefix_search good probe hprobe
  · obtain ⟨t, ht⟩ := hroot
    exact ⟨t, Nat.zero_le _, ht⟩
  · intro p _ t q hq
    by_cases hf : check false (p, t) = true
    · have hq' : q = false :: p := by simpa [probe, hf, eq_comm] using hq
      subst q
      exact ⟨⟨t, of_decide_eq_true hf⟩, false, rfl⟩
    · by_cases ht : check true (p, t) = true
      · have hq' : q = true :: p := by simpa [probe, hf, ht, eq_comm] using hq
        subst q
        exact ⟨⟨t, of_decide_eq_true ht⟩, true, rfl⟩
      · simp [probe, hf, ht] at hq
  · intro p hp
    obtain ⟨s, hps, hs⟩ := hp
    let d := mass p s - error s
    have hd : 0 < d := sub_pos.mpr hs
    have hsmall := herror.eventually_lt_const (show 0 < d / 2 by positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
    let t := max T (s + 1)
    have hst : s ≤ t := (Nat.le_succ s).trans (le_max_right _ _)
    have hpt : p.length < t := lt_of_lt_of_le (Nat.lt_succ_of_le hps) (le_max_right _ _)
    have he := hT t (le_max_left _ _)
    have hm : d ≤ mass p t := hmass p s hps t hst
    rw [hsplit p t hpt] at hm
    by_cases hf : check false (p, t)
    · exact ⟨t, false :: p, by simp [probe, hf]⟩
    · have hmf : mass (false :: p) t ≤ error t := by
        unfold check at hf
        simp only [List.length_cons, Nat.succ_le_iff.mpr hpt, true_and,
          decide_eq_true_eq, not_lt] at hf
        exact hf
      have hmt : error t < mass (true :: p) t := by linarith
      have ht : check true (p, t) := decide_eq_true ⟨Nat.succ_le_of_lt hpt, hmt⟩
      exact ⟨t, true :: p, by simp [probe, hf, ht]⟩

end OMA.S_mo_52961

namespace OMA.S_mo_52961


def takeFirst (w : List Bool) (n : ℕ) : List Bool := w.drop (w.length - n)

theorem primrec_takeFirst : Primrec₂ takeFirst :=
  Primrec.list_drop.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
    Primrec.fst

def prefixAccept (N : ℕ) (badWord : List Bool → Bool) (p w : List Bool) : Bool :=
  bif (takeFirst w p.length == p) then
    (List.range (w.length + 1)).all (fun j => bif (decide (N ≤ j)) then !(badWord (takeFirst w j)) else true)
  else false

theorem primrec_prefixAccept (N : ℕ) {badWord : List Bool → Bool} (hb : Primrec badWord) :
    Primrec₂ (prefixAccept N badWord) := by
  let Y := List Bool × List Bool
  have hx : Primrec (fun z : Y => z.1) := Primrec.fst
  have hy : Primrec (fun z : Y => z.2) := Primrec.snd
  have hp : Primrec (fun z : Y => takeFirst z.2 z.1.length == z.1) :=
    (Primrec.beq.comp (primrec_takeFirst.comp hy (Primrec.list_length.comp hx)) hx).of_eq (fun z => by
      by_cases h : takeFirst z.2 z.1.length = z.1 <;> simp [h])
  have hstep : Primrec₂ (fun (z : Y) j =>
      bif (decide (N ≤ j)) then !(badWord (takeFirst z.2 j)) else true) := by
    have hcmp := (Primrec.nat_le.comp (Primrec.const N) (Primrec.snd : Primrec (Prod.snd : Y × ℕ → ℕ))).decide
    have hword : Primrec (fun r : Y × ℕ => badWord (takeFirst r.1.2 r.2)) :=
      hb.comp (primrec_takeFirst.comp (hy.comp Primrec.fst) Primrec.snd)
    have hn : Primrec (fun r : Y × ℕ => !(badWord (takeFirst r.1.2 r.2))) := by
      have h := Primrec.cond hword (Primrec.const false) (Primrec.const true)
      exact h.of_eq (fun r => by cases badWord (takeFirst r.1.2 r.2) <;> rfl)
    exact Primrec.cond hcmp hn (Primrec.const true)
  have hL := Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hy))
  exact Primrec.cond hp ((primrec_list_all₂ hstep).comp Primrec.id hL) (Primrec.const false)

def avoidsOn (N : ℕ) (bad : ℕ → Finset ℕ → Prop)
    (p : List Bool) (t : ℕ) (w : Finset ℕ) : Prop :=
  asSet p = w ∩ Icc 1 p.length ∧ ∀ j, N ≤ j → j ≤ t → ¬ bad j (w ∩ Icc 1 j)

theorem prefixAccept_correct (N : ℕ) (bad : ℕ → Finset ℕ → Prop)
    (badWord : List Bool → Bool)
    (hb : ∀ w, badWord w = true ↔ bad w.length (asSet w)) (p w : List Bool)
    (hlen : p.length ≤ w.length) :
    prefixAccept N badWord p w = true ↔ avoidsOn N bad p w.length (asSet w) := by
  have htake (j : ℕ) (hj : j ≤ w.length) : (takeFirst w j).length = j := by
    simp [takeFirst, List.length_drop]
    omega
  have hfront : (takeFirst w p.length == p) = true ↔ asSet p = asSet w ∩ Icc 1 p.length := by
    rw [beq_iff_eq, ← asSet_drop]
    constructor
    · intro h
      rw [takeFirst] at h
      rw [h]
    · intro h
      exact asSet_eq_of_getD (htake _ hlen) h.symm
  unfold prefixAccept avoidsOn
  by_cases hp : (takeFirst w p.length == p) = true
  · simp only [hp, Bool.cond_true, List.all_eq_true, (hfront.mp hp), true_and]
    constructor
    · intro h j hNj hj
      have ht := h j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
      have ht' : ¬badWord (takeFirst w j) = true := by simpa [hNj] using ht
      intro hbad
      apply ht'
      apply (hb _).mpr
      rwa [htake _ hj, takeFirst, asSet_drop]
    · intro h j hj
      have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
      by_cases hNj : N ≤ j
      · have ht : ¬badWord (takeFirst w j) = true := by
          intro hyes
          have hbad := (hb _).mp hyes
          rw [htake _ hj', takeFirst, asSet_drop] at hbad
          exact h j hNj hj' hbad
        simpa [hNj] using ht
      · simp [hNj]
  · have he : ¬ asSet p = asSet w ∩ Icc 1 p.length := fun he => hp (hfront.mpr he)
    simp [hp, he]

noncomputable def prefixMass (p : ℕ → ℝ) (N : ℕ) (bad : ℕ → Finset ℕ → Prop)
    (w : List Bool) (t : ℕ) : ℝ :=
  open Classical in cubeMean p (Icc 1 t) (fun S => if avoidsOn N bad w t S then 1 else 0)

theorem interval_subset {s t : ℕ} (h : s ≤ t) : Icc 1 s ⊆ Icc 1 t :=
  fun _ hx => mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans h⟩

theorem intersect_window (w : Finset ℕ) {s t : ℕ} (h : s ≤ t) :
    (w ∩ Icc 1 t) ∩ Icc 1 s = w ∩ Icc 1 s := by
  rw [inter_assoc, inter_eq_right.mpr (interval_subset h)]

theorem prefixMass_marginal (p : ℕ → ℝ) (N : ℕ)
    (bad : ℕ → Finset ℕ → Prop) (w : List Bool) {t u : ℕ}
    (hw : w.length ≤ t) (htu : t ≤ u) :
    prefixMass p N bad w t =
      open Classical in cubeMean p (Icc 1 u) (fun S => if avoidsOn N bad w t S then 1 else 0) := by
  classical
  rw [prefixMass, ← cubeMean_marginal p (interval_subset htu)]
  apply cubeMean_congr
  intro S _
  have h : avoidsOn N bad w t (S ∩ Icc 1 t) ↔ avoidsOn N bad w t S := by
    unfold avoidsOn
    constructor <;> rintro ⟨hpre, htail⟩
    · exact ⟨by simpa only [intersect_window S hw] using hpre,
        fun j hNj hj => by simpa only [intersect_window S hj] using htail j hNj hj⟩
    · exact ⟨by simpa only [intersect_window S hw] using hpre,
        fun j hNj hj => by simpa only [intersect_window S hj] using htail j hNj hj⟩
  rw [if_congr h rfl rfl]

theorem prefixMass_split (p : ℕ → ℝ) (N : ℕ) (bad : ℕ → Finset ℕ → Prop)
    (w : List Bool) (t : ℕ) (hw : w.length < t) :
    prefixMass p N bad w t =
      prefixMass p N bad (false :: w) t + prefixMass p N bad (true :: w) t := by
  classical
  simp only [prefixMass, ← cubeMean_add]
  apply cubeMean_congr
  intro S _
  let i := w.length + 1
  have hi : i ∉ asSet w := fun h => by have hh := (mem_Icc.mp (asSet_subset w h)).2; omega
  have hi' : i ∉ S ∩ Icc 1 w.length := by simp [i]
  have hwin : S ∩ Icc 1 i = if i ∈ S then insert i (S ∩ Icc 1 w.length) else S ∩ Icc 1 w.length := by
    ext x
    by_cases hx : i ∈ S
    · simp only [hx, if_true, mem_insert, mem_inter, mem_Icc]
      dsimp [i] at *
      constructor
      · rintro ⟨hs, hpos, hhi⟩
        by_cases he : x = w.length + 1
        · exact Or.inl he
        · exact Or.inr ⟨hs, hpos, by omega⟩
      · rintro (rfl | ⟨hs, hp, hl⟩)
        · exact ⟨hx, by omega, by omega⟩
        · exact ⟨hs, hp, by omega⟩
    · simp only [hx, if_false, mem_inter, mem_Icc]
      constructor
      · rintro ⟨hs, hp, hl⟩
        have hne : x ≠ i := fun he => hx (he ▸ hs)
        exact ⟨hs, hp, by dsimp [i] at *; omega⟩
      · rintro ⟨hs, hp, hl⟩
        exact ⟨hs, hp, by dsimp [i]; omega⟩
  by_cases hx : i ∈ S
  · rw [if_pos hx] at hwin
    have hfalse : ¬asSet w = S ∩ Icc 1 i := by
      rw [hwin]
      intro h
      exact hi (h.symm ▸ mem_insert_self _ _)
    have htrue : insert i (asSet w) = S ∩ Icc 1 i ↔ asSet w = S ∩ Icc 1 w.length := by
      rw [hwin]
      constructor
      · intro h
        have he := congrArg (fun A : Finset ℕ => A.erase i) h
        rwa [erase_insert hi, erase_insert hi'] at he
      · intro h
        rw [h]
    simp [avoidsOn, asSet, i, hfalse, htrue]
    split_ifs with h
    · simp [h.1]
      exact h.2
    · exact if_neg h
  · rw [if_neg hx] at hwin
    have htrue : ¬insert i (asSet w) = S ∩ Icc 1 i := by
      rw [hwin]
      intro h
      exact hi' (h ▸ mem_insert_self _ _)
    have htrue' : ¬insert (w.length + 1) (asSet w) = S ∩ Icc 1 w.length :=
      fun he => hi' (he ▸ mem_insert_self _ _)
    simp [avoidsOn, asSet, i, hwin, htrue']
    split_ifs with h
    · simp [h.1]
      exact h.2
    · exact if_neg h

noncomputable def bernoulliEvent (p : ℕ → ℝ) (j : ℕ) (F : Finset ℕ → Prop) : ℝ :=
  open Classical in cubeMean p (Icc 1 j) (fun S => if F S then 1 else 0)

theorem sum_inverse_squares_le {t u : ℕ} (ht : 0 < t) (htu : t ≤ u) :
    (∑ j ∈ Icc (t + 1) u, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / (t : ℝ) := by
  have hsum (u : ℕ) (hu : t ≤ u) :
      (∑ j ∈ Icc (t + 1) u, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))) =
        1 / (t : ℝ) - 1 / (u : ℝ) := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases ht' : t ≤ u
      · rw [sum_Icc_succ_top (by omega), ih ht', Nat.cast_succ]
        ring
      · have h : t = u + 1 := by omega
        subst t
        simp
  calc
    _ ≤ ∑ j ∈ Icc (t + 1) u, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hj' : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by
        have := (mem_Icc.mp hj).1
        omega)
      have hj₀ : (0 : ℝ) < j := by linarith
      have hv : 0 < (j : ℝ) - 1 := sub_pos.mpr hj'
      have he : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) =
          1 / (((j : ℝ) - 1) * (j : ℝ)) := by
        field_simp
        ring
      rw [he]
      apply one_div_le_one_div_of_le (mul_pos hv hj₀)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hj₀.le
    _ ≤ _ := by rw [hsum _ htu]; exact sub_le_self _ (by positivity)

theorem prefixMass_drift (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (N C : ℕ) (hC : 0 < C) (F : ℕ → Finset ℕ → Prop)
    (hF : ∀ j, N ≤ j → bernoulliEvent p j (F j) ≤ (C : ℝ) / (j : ℝ) ^ 2)
    (w : List Bool) {t u : ℕ} (hwt : w.length ≤ t) (htu : t ≤ u) :
    prefixMass p N F w t - (C : ℝ) / ((max 1 t : ℕ) : ℝ) ≤ prefixMass p N F w u := by
  classical
  by_cases ht : 0 < t
  · have hpoint (S : Finset ℕ) :
        (if avoidsOn N F w t S then (1 : ℝ) else 0) -
          (if avoidsOn N F w u S then 1 else 0) ≤
        ∑ j ∈ Icc (t + 1) u, if N ≤ j ∧ F j (S ∩ Icc 1 j) then 1 else 0 := by
      have hpos (j : ℕ) : 0 ≤ (if N ≤ j ∧ F j (S ∩ Icc 1 j) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      by_cases hT : avoidsOn N F w t S
      · by_cases hU : avoidsOn N F w u S
        · simp only [hT, hU, if_true, sub_self]
          exact sum_nonneg (fun j _ => hpos j)
        · have hpre := hT.1
          have htgood := hT.2
          unfold avoidsOn at hU
          simp only [hpre, true_and] at hU
          push Not at hU
          obtain ⟨j, hNj, hju, hjbad⟩ := hU
          have htj : t + 1 ≤ j := by
            by_contra! h
            exact htgood j hNj (by omega) hjbad
          have hU' : ¬ avoidsOn N F w u S := by
            intro he
            exact he.2 j hNj hju hjbad
          simp only [hT, hU', if_true, if_false, sub_zero]
          have hs := single_le_sum (f := fun j =>
            if N ≤ j ∧ F j (S ∩ Icc 1 j) then (1 : ℝ) else 0)
            (fun j _ => hpos j) (mem_Icc.mpr ⟨htj, hju⟩)
          rw [if_pos ⟨hNj, hjbad⟩] at hs
          exact hs
      · have hzero : (if avoidsOn N F w u S then (1 : ℝ) else 0) ≥ 0 := by
          split_ifs <;> norm_num
        simp only [hT, if_false, zero_sub]
        exact (neg_nonpos.mpr hzero).trans (sum_nonneg (fun j _ => hpos j))
    have hmean := cubeMean_mono p hp (Icc 1 u) (fun S _ => hpoint S)
    rw [cubeMean_sub, cubeMean_sum, ← prefixMass_marginal p N F w hwt htu] at hmean
    change prefixMass p N F w t - prefixMass p N F w u ≤ _ at hmean
    have hsum :
        (∑ j ∈ Icc (t + 1) u,
          cubeMean p (Icc 1 u) (fun S => if N ≤ j ∧ F j (S ∩ Icc 1 j) then 1 else 0)) ≤
        (C : ℝ) / (t : ℝ) := by
      calc
        _ ≤ ∑ j ∈ Icc (t + 1) u, (C : ℝ) * (1 / (j : ℝ) ^ 2) := by
          apply sum_le_sum
          intro j hj
          by_cases hn : N ≤ j
          · simp only [hn, true_and]
            rw [cubeMean_marginal p (interval_subset (mem_Icc.mp hj).2)
              (fun S => if F j S then (1 : ℝ) else 0)]
            simpa only [bernoulliEvent, ← mul_div_assoc, mul_one] using hF j hn
          · simp only [hn, false_and, if_false, cubeMean_const]
            positivity
        _ ≤ _ := by
          rw [← mul_sum, ← mul_one_div]
          exact mul_le_mul_of_nonneg_left (sum_inverse_squares_le ht htu) (Nat.cast_nonneg _)
    rw [max_eq_right ht]
    linarith only [hmean.trans hsum]
  · have ht0 : t = 0 := by omega
    subst t
    have hzero : 0 ≤ prefixMass p N F w u := by
      have hc := cubeMean_mono p hp (Icc 1 u) (f := fun _ => (0 : ℝ))
        (g := fun S => if avoidsOn N F w u S then 1 else 0)
        (fun S _ => by split_ifs <;> norm_num)
      simpa only [cubeMean_const, prefixMass] using hc
    have hone : prefixMass p N F w 0 ≤ 1 := by
      have hc := cubeMean_mono p hp (Icc 1 0)
        (f := fun S => if avoidsOn N F w 0 S then (1 : ℝ) else 0)
        (g := fun _ => 1) (fun S _ => by split_ifs <;> norm_num)
      simpa only [cubeMean_const, prefixMass] using hc
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    simp
    linarith

theorem branch_samples (f : ℕ → Bool) (b : ℕ → List Bool) (hb₀ : b 0 = [])
    (hb : ∀ n, b (n + 1) = f n :: b n) (n : ℕ) :
    (b n).length = n ∧ asSet (b n) = (Icc 1 n).filter (fun i => f (i - 1)) := by
  induction n with
  | zero => simp [hb₀, asSet]
  | succ n ih =>
    rw [hb, List.length_cons, ih.1]
    refine ⟨rfl, ?_⟩
    rw [asSet, ih.1, ih.2, ← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1)]
    by_cases hfn : f n = true <;> simp [hfn, filter_insert]

theorem computable_avoids (a d : ℕ → ℕ) (ha : ∀ j, a j ≤ d j) (hd : ∀ j, 0 < d j)
    (haComp : Primrec a) (hdComp : Primrec d) (N C : ℕ) (hC : 0 < C) (hN : C + 2 ≤ N)
    (F : ℕ → Finset ℕ → Prop) (badWord : List Bool → Bool) (hbadComp : Primrec badWord)
    (hbadWord : ∀ w, badWord w = true ↔ F w.length (asSet w))
    (hprob : ∀ j, N ≤ j →
      bernoulliEvent (fun i => (a i : ℝ) / d i) j (F j) ≤ (C : ℝ) / (j : ℝ) ^ 2) :
    ∃ f : ℕ → Bool, Computable f ∧
      ∀ n, N ≤ n → ¬F n ((Icc 1 n).filter (fun i => f (i - 1))) := by
  classical
  let p (j : ℕ) := (a j : ℝ) / (d j : ℝ)
  let e (t : ℕ) := (C : ℝ) / ((max 1 t : ℕ) : ℝ)
  have hp (j : ℕ) : 0 ≤ p j ∧ p j ≤ 1 := by
    have hD : (0 : ℝ) < d j := by exact_mod_cast hd j
    exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le, (div_le_one hD).mpr (by exact_mod_cast ha j)⟩
  have he : Tendsto e atTop (𝓝 0) := by
    have hlim := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C : ℝ)
    simp only [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [e, Function.comp_def, max_eq_right hn, div_eq_mul_inv]
  have hroot : ∃ t, e t < prefixMass p N F [] t := by
    refine ⟨N - 1, ?_⟩
    have hNt : N - 1 < N := by omega
    have hmass : prefixMass p N F [] (N - 1) = 1 := by
      calc
        _ = cubeMean p (Icc 1 (N - 1)) (fun _ => (1 : ℝ)) := by
          apply cubeMean_congr
          intro S _
          have hA : avoidsOn N F [] (N - 1) S := by
            refine ⟨by simp [asSet], fun j hNj hj => ?_⟩
            omega
          exact if_pos hA
        _ = 1 := cubeMean_const p _ _
    rw [hmass]
    have hh : C < max 1 (N - 1) := by omega
    exact (div_lt_one (show (0 : ℝ) < ((max 1 (N - 1) : ℕ) : ℝ) by positivity)).mpr
      (by exact_mod_cast hh)
  let score (w : List Bool) (t : ℕ) := massNumerator a d (prefixAccept N badWord w) t
  have hscore : Primrec₂ score := by
    have hacc : Primrec₂ (fun x : List Bool × ℕ => prefixAccept N badWord x.1) :=
      (primrec_prefixAccept N hbadComp).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact primrec_massNumerator haComp hdComp hacc Primrec.snd
  have hcheck :
      Computable₂ (fun w t => decide (w.length ≤ t ∧ e t < prefixMass p N F w t)) := by
    have hlen : PrimrecPred (fun x : List Bool × ℕ => x.1.length ≤ x.2) :=
      Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
    have hlt : PrimrecPred (fun x : List Bool × ℕ => C * jointDen d x.2 <
        max 1 x.2 * score x.1 x.2) :=
      Primrec.nat_lt.comp
        (Primrec.nat_mul.comp (Primrec.const C) ((primrec_jointDen hdComp).comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.const 1) Primrec.snd) hscore)
    apply (hlen.and hlt).decide.to_comp.of_eq
    intro x
    congr 1
    apply propext
    change x.1.length ≤ x.2 ∧ C * jointDen d x.2 < max 1 x.2 * score x.1 x.2 ↔ _
    by_cases hlen' : x.1.length ≤ x.2
    · simp only [hlen', true_and]
      have hmc : (score x.1 x.2 : ℝ) / jointDen d x.2 = prefixMass p N F x.1 x.2 := by
        apply massNumerator_correct a d ha hd
        intro w hw
        rw [← hw]
        exact prefixAccept_correct N F badWord hbadWord x.1 w (hw ▸ hlen')
      rw [← hmc]
      have ht : (0 : ℝ) < (max 1 x.2 : ℕ) := by positivity
      have hD : (0 : ℝ) < jointDen d x.2 := by exact_mod_cast jointDen_pos d hd x.2
      change _ ↔ (C : ℝ) / (max 1 x.2 : ℕ) < (score x.1 x.2 : ℝ) / jointDen d x.2
      rw [div_lt_div_iff₀ ht hD, mul_comm (score x.1 x.2 : ℝ)]
      exact_mod_cast (Iff.rfl : C * jointDen d x.2 < max 1 x.2 * score x.1 x.2 ↔ _)
    · simp [hlen']
  obtain ⟨f, hf, b, hb₀, hb, hgood⟩ := computable_prefixes_of_mass (prefixMass p N F) e he
    (fun w t hwt u htu => prefixMass_drift p hp N C hC F hprob w hwt htu)
    (prefixMass_split p N F) hroot hcheck
  refine ⟨f, hf, ?_⟩
  intro n hn hbad
  obtain ⟨hnlen, hset⟩ := branch_samples f b hb₀ hb n
  obtain ⟨t, ht, hf⟩ := hgood n
  have hzero : prefixMass p N F (b n) t = 0 := by
    rw [prefixMass]
    apply Eq.trans _ (cubeMean_const p (Icc 1 t) (0 : ℝ))
    apply cubeMean_congr
    intro S _
    apply if_neg
    intro hS
    have hpre := hS.1
    rw [hnlen, hset] at hpre
    have he := hS.2 n hn (hnlen ▸ ht)
    exact he (hpre ▸ hbad)
  rw [hzero] at hf
  exact (not_lt_of_ge (by dsimp [e]; positivity : 0 ≤ e t)) hf

end OMA.S_mo_52961

namespace OMA.S_mo_52961

def allBad (h K E n : ℕ) (w : Finset ℕ) : Prop :=
  lowerBad h n w ∨ matchingBad h E n w ∨ countBad h K n w

def allBadBool (h K E : ℕ) (w : List Bool) : Bool :=
  bif lowerBadBool h w then true else
    bif matchingBadBool h E w then true else countBadBool h K w

theorem primrec_allBadBool (h K E : ℕ) : Primrec (allBadBool h K E) :=
  Primrec.cond (primrec_lowerBadBool h) (Primrec.const true)
    (Primrec.cond (primrec_matchingBadBool h E) (Primrec.const true) (primrec_countBadBool h K))

theorem allBadBool_correct (h K E : ℕ) (w : List Bool) :
    allBadBool h K E w = true ↔ allBad h K E w.length (asSet w) := by
  rw [allBad, ← lowerBadBool_correct, ← matchingBadBool_correct, ← countBadBool_correct]
  cases hl : lowerBadBool h w <;> cases hu : matchingBadBool h E w <;>
    simp [allBadBool, hl, hu]

theorem eventProb_union (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (n : ℕ) (F G : Finset ℕ → Prop) :
    eventProb p n (fun w => F w ∨ G w) ≤ eventProb p n F + eventProb p n G := by
  classical
  unfold eventProb
  rw [← cubeMean_add]
  apply cubeMean_mono p hp (numbered n)
  intro w _
  by_cases hf : F w <;> by_cases hg : G w <;> simp [hf, hg]

def bitsSet (f : ℕ → Bool) : Set ℕ := {i | 1 ≤ i ∧ f (i - 1) = true}

def bitsWindow (f : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (numbered n).filter (fun i => f (i - 1))

def startPatched (f : ℕ → Bool) (N : ℕ) : Set ℕ :=
  bitsSet f ∪ (↑(range (N + 1)) : Set ℕ)

theorem bitsWindow_mem {f : ℕ → Bool} {n i : ℕ} :
    i ∈ bitsWindow f n ↔ i ∈ bitsSet f ∧ i ≤ n := by
  simp [bitsWindow, numbered, bitsSet, and_assoc, and_left_comm, and_comm]

theorem patched_computable (f : ℕ → Bool) (hf : Computable f) (N : ℕ) :
    ComputablePred (fun n => n ∈ startPatched f N) := by
  classical
  have hN : Computable (fun n : ℕ => decide (n ≤ N)) :=
    (Primrec.nat_le.comp Primrec.id (Primrec.const N)).decide.to_comp
  have hpos : Computable (fun n : ℕ => decide (1 ≤ n)) :=
    (Primrec.nat_le.comp (Primrec.const 1) Primrec.id).decide.to_comp
  have he : Computable (fun n : ℕ => f (n - 1)) :=
    hf.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
  have h := Computable.cond hN (Computable.const true)
    (Computable.cond hpos he (Computable.const false))
  apply Computable.computablePred
  apply h.of_eq
  intro n
  by_cases hn : n ≤ N <;> by_cases hp : 1 ≤ n <;> cases hb : f (n - 1) <;>
    simp [startPatched, bitsSet, hn, hp, hb, Nat.lt_succ_iff]

theorem count_bitsWindow (f : ℕ → Bool) (n : ℕ) :
    count (bitsSet f) n = (bitsWindow f n).card := by
  rw [count_eq_card]
  congr 2
  ext i
  rw [mem_segment, bitsWindow_mem]
  change ((1 ≤ i ∧ i ≤ n) ∧ (1 ≤ i ∧ f (i - 1) = true)) ↔
    (1 ≤ i ∧ f (i - 1) = true) ∧ i ≤ n
  tauto

theorem count_finite_patch (B : Set ℕ) (T : Finset ℕ) (n : ℕ) :
    count B n ≤ count (B ∪ T) n ∧ count (B ∪ T) n ≤ count B n + T.card := by
  have hs : segment B 1 n ⊆ segment (B ∪ T) 1 n := by
    intro i hi
    obtain ⟨hI, hB⟩ := mem_segment.mp hi
    exact mem_segment.mpr ⟨hI, Or.inl hB⟩
  have hu : segment (B ∪ T) 1 n ⊆ segment B 1 n ∪ T := by
    intro i hi
    obtain ⟨hI, hB | hT⟩ := mem_segment.mp hi
    · exact mem_union_left _ (mem_segment.mpr ⟨hI, hB⟩)
    · exact mem_union_right _ hT
  rw [count_eq_card, count_eq_card]
  exact ⟨by exact_mod_cast card_le_card hs,
    by exact_mod_cast (card_le_card hu).trans (card_union_le _ _)⟩

theorem weighted_window (f : ℕ → Bool) (h s n : ℕ) :
    weightedSupports (bitsSet f) h s n = weightedSupports (↑(bitsWindow f n) : Set ℕ) h s n := by
  ext S
  constructor
  · intro hS
    obtain ⟨hcard, hb, w, hw, hsum⟩ := mem_weightedSupports.mp hS
    refine mem_weightedSupports.mpr ⟨hcard, ?_, w, hw, hsum⟩
    intro i hi
    apply bitsWindow_mem.mpr
    have hl := Nat.le_mul_of_pos_left i (hw i hi).1
    have hu := single_le_sum (f := fun k => w k * k) (fun _ _ => Nat.zero_le _) hi
    rw [hsum] at hu
    exact ⟨hb i hi, hl.trans hu⟩
  · intro hS
    obtain ⟨hcard, hb, hw⟩ := mem_weightedSupports.mp hS
    exact mem_weightedSupports.mpr ⟨hcard, fun i hi => (bitsWindow_mem.mp (hb i hi)).1, hw⟩

theorem patch_matching_control (h E : ℕ) (f : ℕ → Bool) (N : ℕ)
    (hbad : ∀ n, N ≤ n → ¬matchingBad h E n (bitsWindow f n))
    {s n : ℕ} (hs : 1 ≤ s) (hsh : s ≤ h) (hn : N ≤ n) :
    ∀ M ⊆ weightedSupports (startPatched f N) h s n, IsMatching M →
      M.card ≤ matchThreshold h E n s + (N + 1) := by
  have hmod : ∀ M ⊆ weightedSupports (bitsSet f) h s n, IsMatching M →
      M.card ≤ matchThreshold h E n s := by
    intro M hM hm
    by_contra! hlarge
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.le_of_lt hlarge)
    have hmatch : IsMatching T := fun S hs U hu hne => hm S (hT hs) U (hT hu) hne
    have hnew : T ⊆ weightedSupports (↑(bitsWindow f n) : Set ℕ) h s n := by
      rw [← weighted_window]
      exact hT.trans hM
    exact hbad n hn ⟨s, mem_Icc.mpr ⟨hs, hsh⟩, T, hnew, hc, hmatch⟩
  simpa only [startPatched, card_range] using
    weightedSupports_matching_patch (bitsSet f) (range (N + 1)) h s n _ hmod

theorem weightedSupport_initial_bound (B : Set ℕ) (h s n N : ℕ) (hn : n ≤ N) :
    (weightedSupports B h s n).card ≤ (N + 1) ^ s := by
  calc
    _ ≤ ((range (N + 1)).powersetCard s).card := by
      apply card_le_card
      intro S hS
      obtain ⟨hs, _, w, hw, hsum⟩ := mem_weightedSupports.mp hS
      apply mem_powersetCard.mpr ⟨?_, hs⟩
      intro i hi
      have hi0 := Nat.le_mul_of_pos_left i (hw i hi).1
      have hi1 := single_le_sum (f := fun k => w k * k) (fun _ _ => Nat.zero_le _) hi
      rw [hsum] at hi1
      exact mem_range.mpr (Nat.lt_succ_of_le ((hi0.trans hi1).trans hn))
    _ ≤ _ := by simpa only [card_powersetCard, card_range] using Nat.choose_le_pow (N + 1) s

theorem small_weightedSupports_bound (B : Set ℕ) (h N D : ℕ)
    (hmatch : ∀ s, 1 ≤ s → s < h → ∀ n, N ≤ n →
      ∀ M ⊆ weightedSupports B h s n, IsMatching M → M.card ≤ D) :
    ∃ k : ℕ, ∀ s < h, ∀ n, (weightedSupports B h s n).card ≤ k := by
  classical
  have hrec (s : ℕ) : s < h → ∃ k : ℕ, ∀ n, (weightedSupports B h s n).card ≤ k := by
    induction s with
    | zero => exact fun _ => ⟨1, weightedSupports_zero B h⟩
    | succ s ih =>
      intro hs
      obtain ⟨k, hk⟩ := ih (by omega)
      refine ⟨max ((N + 1) ^ (s + 1)) (((s + 1) * D) * (h * k)), ?_⟩
      intro n
      by_cases hn : N ≤ n
      · exact (weightedSupports_matching_bound B h s n D (hmatch _ (by omega) hs n hn) k hk).trans
          (le_max_right _ _)
      · exact (weightedSupport_initial_bound B h (s + 1) n N (by omega)).trans (le_max_left _ _)
  let C (s : ℕ) := if hs : s < h then (hrec s hs).choose else 0
  refine ⟨∑ s ∈ range h, C s, ?_⟩
  intro s hs n
  have h : (weightedSupports B h s n).card ≤ C s := by
    dsimp [C]
    rw [dif_pos hs]
    exact (hrec s hs).choose_spec n
  exact h.trans (single_le_sum (fun i _ => Nat.zero_le (C i)) (mem_range.mpr hs))

theorem patch_representation_upper {h : ℕ} (hh : 2 ≤ h) (E N : ℕ) (f : ℕ → Bool)
    (hbad : ∀ n, N ≤ n → ¬matchingBad h E n (bitsWindow f n)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (representations (startPatched f N) h n : ℝ) ≤ C * Real.log n := by
  let B := startPatched f N
  have hsmall (s : ℕ) (hs : 1 ≤ s) (hsh : s < h) (n : ℕ) (hn : N ≤ n) :
      ∀ M ⊆ weightedSupports B h s n, IsMatching M → M.card ≤ 6 * h + (N + 1) := by
    simpa only [matchThreshold, if_neg hsh.ne] using patch_matching_control h E f N hbad hs hsh.le hn
  obtain ⟨k, hk⟩ := small_weightedSupports_bound B h N (6 * h + (N + 1)) hsmall
  let W : ℝ := (h : ℝ) * (2 * E + (N + 1 : ℕ)) * (h * (k : ℝ))
  let C := 2 * (h : ℝ) ^ h * ((h : ℝ) * (k : ℝ) + W) + 1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ),
    log_nat_atTop.eventually_ge_atTop 1] with n hn hn1 hlog
  let H : ℝ := harmonic n
  let U s := (weightedSupports B h s n).card
  have hH : 1 ≤ H := one_le_harmonic_real hn1
  have hHt : H ≤ 2 * Real.log (n : ℝ) := by linarith [harmonic_le_one_add_log n]
  let D := matchThreshold h E n h + (N + 1)
  have hD : (D : ℝ) ≤ (2 * (E : ℝ) + (N + 1 : ℕ)) * H := by
    have hF : (harmonicFloor n : ℝ) + 1 ≤ 2 * H := by
      have hF' := (harmonicFloor_bounds n).1
      linarith
    dsimp [D, matchThreshold]
    simp only [if_pos rfl]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α := ℝ) E),
      mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
  have htop : (U h : ℝ) ≤ W * H := by
    have hh1 : 1 ≤ h := by omega
    have he : h - 1 + 1 = h := Nat.sub_add_cancel hh1
    have hM : ∀ M ⊆ weightedSupports B h (h - 1 + 1) n, IsMatching M → M.card ≤ D := by
      rw [he]
      exact patch_matching_control h E f N hbad hh1 le_rfl hn
    have hx := weightedSupports_matching_bound B h (h - 1) n D hM k (hk _ (by omega))
    rw [he] at hx
    have hy : (U h : ℝ) ≤ ((h : ℝ) * (D : ℝ)) * ((h : ℝ) * (k : ℝ)) := by exact_mod_cast hx
    dsimp [W]
    nlinarith only [hy, mul_le_mul_of_nonneg_left hD (show 0 ≤ (h : ℝ) * ((h : ℝ) * k) by positivity)]
  have hsum : (∑ s : Fin (h + 1), (U s : ℝ)) ≤ ((h : ℝ) * (k : ℝ) + W) * H := by
    rw [Fin.sum_univ_castSucc]
    have hs : (∑ s : Fin h, (U s : ℝ)) ≤ (h : ℝ) * (k : ℝ) := by
      calc
        _ ≤ ∑ _s : Fin h, (k : ℝ) := sum_le_sum (fun s _ => by
          exact_mod_cast hk s s.isLt n)
        _ = _ := by simp
    change (∑ s : Fin h, (U s : ℝ)) + (U h : ℝ) ≤ _
    nlinarith only [hs, htop, mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (h : ℝ) * (k : ℝ) by positivity)]
  have hrep : (representations B h n : ℝ) ≤ (h : ℝ) ^ h * ∑ s : Fin (h + 1), (U s : ℝ) := by
    exact_mod_cast representations_le_weightedSupports B h n
  have hh' := hrep.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  dsimp [C]
  nlinarith only [hh', mul_le_mul_of_nonneg_left hHt (show 0 ≤
    (h : ℝ) ^ h * ((h : ℝ) * (k : ℝ) + W) by positivity), hlog]

theorem positive_rep_of_filled {B : Set ℕ} {h n : ℕ} (hh : 0 < h)
    (hB0 : 0 ∈ B) (hBn : n ∈ B) : 0 < representations B h n := by
  classical
  let l : Fin h := ⟨h - 1, by omega⟩
  let f (i : Fin h) : Fin (n + 1) := if i = l then ⟨n, Nat.lt_succ_self _⟩ else 0
  change 0 < (repSet B h n).card
  refine card_pos.mpr ⟨f, mem_repSet.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    by_cases hi : i = l
    · have hj : j = l := by
        apply Fin.ext
        change i.val ≤ j.val at hij
        have his : i.val = h - 1 := congrArg Fin.val hi
        have hjs := j.isLt
        change j.val = h - 1
        omega
      simp [f, hi, hj]
    · simp [f, hi]
  · intro i
    by_cases hi : i = l <;> simp [f, hi, hB0, hBn]
  · have he (i : Fin h) : (f i).val = if i = l then n else 0 := by
      by_cases hi : i = l <;> simp [f, hi]
    simp [he]

theorem patch_representation_lower {h : ℕ} (hh : 0 < h) (f : ℕ → Bool) (N : ℕ)
    (hbad : ∀ n, N ≤ n → ¬lowerBad h n (bitsWindow f n)) :
    (∀ n, 0 < representations (startPatched f N) h n) ∧
      ∀ᶠ n : ℕ in atTop, Real.log n ≤ (representations (startPatched f N) h n : ℝ) := by
  classical
  have hlow (n : ℕ) (hn : N ≤ n) :
      (harmonic n : ℝ) ≤ (representations (startPatched f N) h n : ℝ) := by
    have hLB := le_of_not_gt (hbad n hn)
    have hrep := selected_supports_le_representations (startPatched f N)
      (q := n / (2 * (h * h))) (h := h) (n := n)
    have hsel :
        ((sumSupports (horizon h n) h n).filter (· ⊆ bitsWindow f n)).card ≤
        ((sumSupports (Icc (n / (2 * (h * h))) n) h n).filter
          (fun S => ∀ x ∈ S, x ∈ startPatched f N)).card := by
      classical
      apply card_le_card
      intro S hS
      obtain ⟨hS, hsub⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hS, fun x hx => Or.inl (bitsWindow_mem.mp (hsub hx)).1⟩
    exact hLB.trans (by exact_mod_cast hsel.trans hrep)
  constructor
  · intro n
    by_cases hn : n ≤ N
    · apply positive_rep_of_filled hh
      · exact Or.inr (mem_range.mpr (by omega))
      · exact Or.inr (mem_range.mpr (by omega))
    · have hw : 1 ≤ n := by omega
      have hlo := zero_lt_one.trans_le ((one_le_harmonic_real hw).trans (hlow n (by omega)))
      exact_mod_cast hlo
  · filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn hpos
    have hlog := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < n)
      (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
    exact (hlog.trans (log_add_one_le_harmonic n)).trans (hlow n hn)

theorem patch_count_limit {h K : ℕ} (hh : 2 ≤ h) (f : ℕ → Bool) (N : ℕ)
    (hbad : ∀ n, N ≤ n → ¬countBad h K n (bitsWindow f n)) :
    Tendsto (fun n => count (startPatched f N) n / growth h n) atTop (𝓝 (K : ℝ)) := by
  let B := startPatched f N
  let M := meanCount h K
  let G := idealCount h
  let H (n : ℕ) : ℝ := harmonic n
  have hh0 : 0 < h := by omega
  have hM := meanCount_ratio hh K
  have hG := tendsto_inv_atTop_zero.comp (idealCount_atTop hh0)
  have hH := tendsto_inv_atTop_zero.comp harmonic_atTop
  let e (n : ℕ) := ((N + 1 : ℕ) : ℝ) * (G n)⁻¹ + (M n / G n) * (H n)⁻¹
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, M, G, H, Function.comp_def] using
      (hG.const_mul ((N + 1 : ℕ) : ℝ)).add (hM.mul hH)
  have hneg : Tendsto (fun n => -e n) atTop (𝓝 0) := by simpa using he.neg
  have ht : ∀ᶠ n : ℕ in atTop,
      -e n ≤ (count B n - M n) / G n ∧ (count B n - M n) / G n ≤ e n := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hb := count_finite_patch (bitsSet f) (range (N + 1)) n
    change count (bitsSet f) n ≤ count B n ∧
      count B n ≤ count (bitsSet f) n + ((range (N + 1)).card : ℝ) at hb
    rw [card_range, count_bitsWindow] at hb
    have hbad' : |((bitsWindow f n).card : ℝ) - M n| ≤ M n / H n :=
      le_of_not_gt (hbad n hn)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hbad'
    have hG' : 0 < G n := zero_lt_one.trans_le (idealCount_ge_one h hn')
    have he' : e n * G n = ((N + 1 : ℕ) : ℝ) + M n / H n := by
      dsimp [e]
      field_simp
    constructor
    · apply (le_div_iff₀ hG').mpr
      rw [neg_mul, he']
      linarith only [hlo, hb.1, Nat.cast_nonneg (α := ℝ) (N + 1)]
    · apply (div_le_iff₀ hG').mpr
      rw [he']
      linarith only [hhi, hb.2]
  have hz : Tendsto (fun n => (count B n - M n) / G n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg he
      (ht.mono fun n h => h.1) (ht.mono fun n h => h.2)
  have hbase : Tendsto (fun n => count B n / G n) atTop (𝓝 (K : ℝ)) := by
    have ha := hz.add hM
    rw [zero_add] at ha
    refine ha.congr (fun n => ?_)
    change (count B n - M n) / G n + M n / G n = count B n / G n
    rw [← add_div, sub_add_cancel]
  have hb := hbase.mul (idealCount_growth_ratio hh0)
  rw [mul_one] at hb
  apply hb.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hG' : G n ≠ 0 := (zero_lt_one.trans_le (idealCount_ge_one h hn)).ne'
  change count B n / G n * (G n / growth h n) = count B n / growth h n
  rw [← mul_div_assoc, div_mul_cancel₀ _ hG']

theorem allBad_eventually_small {h K E : ℕ}
    (hl : ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (lowerBad h n) ≤ 1 / (n : ℝ) ^ 3)
    (hu : ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (matchingBad h E n) ≤ (3 * (h : ℝ)) / (n : ℝ) ^ 3)
    (hc : ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (countBad h K n) ≤ 2 / (n : ℝ) ^ 3) :
    ∀ᶠ n : ℕ in atTop,
      eventProb (probability h K) n (allBad h K E n) ≤ ((3 + 3 * h : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
  filter_upwards [hl, hu, hc, eventually_ge_atTop (1 : ℕ)] with n hl hu hc hn
  let p := probability h K
  let hp := probability_nonneg_le h K
  have hh : eventProb p n (allBad h K E n) ≤
      eventProb p n (lowerBad h n) + eventProb p n (matchingBad h E n) +
        eventProb p n (countBad h K n) := by
    calc
      _ ≤ eventProb p n (lowerBad h n) + eventProb p n (fun w => matchingBad h E n w ∨ countBad h K n w) :=
        eventProb_union p hp n _ _
      _ ≤ _ := by
        linarith only [eventProb_union p hp n (matchingBad h E n) (countBad h K n)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ ((3 + 3 * h : ℕ) : ℝ) := by positivity
  calc
    _ ≤ _ := hh
    _ ≤ 1 / (n : ℝ) ^ 3 + 3 * (h : ℝ) / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 3 :=
      add_le_add (add_le_add hl hu) hc
    _ = ((3 + 3 * h : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
      push_cast
      ring
    _ ≤ _ := div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_right₀ hn' (by decide))

theorem computable_thin_basis {h : ℕ} (hh : 2 ≤ h) :
    ∃ B : Set ℕ, ComputablePred (fun n => n ∈ B) ∧
      (∀ n, 0 < representations B h n) ∧ logarithmic B h ∧
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => count B n / growth h n) atTop (nhds L) := by
  obtain ⟨K, hK, hL⟩ := lowerBad_bound hh
  obtain ⟨E, _, hU⟩ := matchingBad_bound hh hK
  have hCount := countBad_bound hh hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (allBad_eventually_small hL hU hCount)
  let C := 3 + 3 * h
  let cutoff := max N (C + 2)
  obtain ⟨f, hf, hgood⟩ := computable_avoids
    (probabilityNum h K) probabilityDen
    (fun n => min_le_left (probabilityDen n) _) probabilityDen_pos
    (probabilityNum_primrec h K) probabilityDen_primrec cutoff C (by dsimp [C]; omega)
    (le_max_right _ _) (allBad h K E) (allBadBool h K E)
    (primrec_allBadBool h K E) (allBadBool_correct h K E)
    (fun n hn => hN n ((le_max_left _ _).trans hn))
  have hL' (n : ℕ) (hn : cutoff ≤ n) : ¬lowerBad h n (bitsWindow f n) :=
    fun h => hgood n hn (Or.inl h)
  have hU' (n : ℕ) (hn : cutoff ≤ n) : ¬matchingBad h E n (bitsWindow f n) :=
    fun h => hgood n hn (Or.inr (Or.inl h))
  have hC' (n : ℕ) (hn : cutoff ≤ n) : ¬countBad h K n (bitsWindow f n) :=
    fun h => hgood n hn (Or.inr (Or.inr h))
  have hh0 : 0 < h := by omega
  obtain ⟨hpos, hl⟩ := patch_representation_lower hh0 f cutoff hL'
  obtain ⟨U, hUp, hu⟩ := patch_representation_upper hh E cutoff f hU'
  refine ⟨startPatched f cutoff, patched_computable f hf cutoff, hpos, ?_, (K : ℝ),
    by exact_mod_cast hK, patch_count_limit hh f cutoff hC'⟩
  refine ⟨1, U, zero_lt_one, hUp, ?_⟩
  filter_upwards [hl, hu] with n hl hu
  exact ⟨by simpa only [one_mul] using hl, hu⟩

end OMA.S_mo_52961

theorem OMA.solution : type_of% @OMA.S_mo_52961.main := by
  intro h hh
  exact ⟨OMA.S_mo_52961.computable_thin_basis hh,
    fun B hB => OMA.S_mo_52961.logarithmic_count_bounds hh B hB⟩

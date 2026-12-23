import OMAStatements.S_mo_209676

open scoped BigOperators IsMulCommutative
open Function

namespace OMA.S_mo_209676

private abbrev Cube (I : Type) := I → Bool
private abbrev Without {I : Type} (i : I) := {j : I // j ≠ i}

private def flip {I : Type} [DecidableEq I] (x : Cube I) (i : I) : Cube I :=
  Function.update x i (!(x i))

private def restrict {I : Type} (i : I) (x : Cube I) : Cube (Without i) :=
  fun j => x j.val

private def fill {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (x : Cube (Without i)) : Cube I :=
  fun j => if h : j = i then b else x ⟨j, h⟩

private lemma fill_self {I : Type} [DecidableEq I] (i : I) (b : Bool) (x : Cube (Without i)) :
    fill i b x i = b := by simp [fill]

private lemma fill_restrict {I : Type} [DecidableEq I] (i : I) (x : Cube I) :
    fill i (x i) (restrict i x) = x := by
  funext j
  by_cases h : j = i <;> simp [fill, restrict, h]

private lemma restrict_flip {I : Type} [DecidableEq I] (i : I) (x : Cube I) :
    restrict i (flip x i) = restrict i x := by
  funext j
  simp [restrict, flip, Function.update_of_ne j.property]

private lemma flip_at {I : Type} [DecidableEq I] (i : I) (x : Cube I) :
    flip x i i = !(x i) := by simp [flip]

private lemma bnot_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

private lemma eq_bnot_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private lemma flip_ne {I : Type} [DecidableEq I] (i : I) (x : Cube I) : flip x i ≠ x := by
  intro h
  exact bnot_ne (x i) (by simpa only [flip_at] using congrFun h i)

private lemma eq_of_restrict {I : Type} {i : I} {x y : Cube I}
    (h : restrict i x = restrict i y) (hi : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · simpa [hj] using hi
  · exact congrFun h ⟨j,hj⟩

private lemma fill_flip {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (x : Cube (Without i)) (a : Without i) :
    fill i b (flip x a) = flip (fill i b x) a.val := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [fill, flip, Function.update_of_ne (Ne.symm a.property)]
  · by_cases ha : j = a.val
    · subst j
      simp [fill, flip, a.property]
    · have hsub : (⟨j, hj⟩ : Without i) ≠ a := fun he => ha (congrArg Subtype.val he)
      simp [fill, hj, flip, Function.update_of_ne ha, Function.update_of_ne hsub]

private def Edge {I V : Type} [DecidableEq I] (g : Cube I → I → V) (x : Cube I) (i j : I) : Prop :=
  x i = false ∧ g (flip x i) j ≠ g x j

private def Acyclic {I V : Type} [DecidableEq I] (g : Cube I → I → V) : Prop :=
  ∀ x i, ¬ Relation.TransGen (Edge g x) i i

private lemma map_path {I J : Type} {r : I → I → Prop} {s : J → J → Prop}
    (f : I → J) (h : ∀ u v, r u v → s (f u) (f v)) {u v : I}
    (p : Relation.TransGen r u v) : Relation.TransGen s (f u) (f v) := by
  induction p with
  | single e => exact .single (h _ _ e)
  | tail _ e ih => exact .tail ih (h _ _ e)

private def faceNetwork {I : Type} [DecidableEq I] (g : Cube I → Cube I) (i : I) (b : Bool)
    (x : Cube (Without i)) : Cube (Without i) := restrict i (g (fill i b x))

private lemma acyclic_face {I : Type} [DecidableEq I] {g : Cube I → Cube I}
    (h : Acyclic g) (i : I) (b : Bool) : Acyclic (faceNetwork g i b) := by
  intro x a hp
  apply h (fill i b x) a.val
  apply map_path Subtype.val _ hp
  intro u v huv
  rcases huv with ⟨hzero, hchange⟩
  refine ⟨?_, ?_⟩
  · simpa [fill, u.property] using hzero
  · simpa [faceNetwork, restrict, fill_flip] using hchange

private def outmap {I : Type} (g : Cube I → Cube I) (x : Cube I) : Cube I :=
  fun i => Bool.xor (x i) (g x i)

private lemma projected_outmap {I : Type} [DecidableEq I] (g : Cube I → Cube I)
    (i : I) (b : Bool) (x : Cube (Without i)) :
    restrict i (outmap g (fill i b x)) = outmap (faceNetwork g i b) x := by
  funext j
  simp [restrict, outmap, faceNetwork, fill, j.property]

private def FaceBijective {I : Type} [DecidableEq I] (g : Cube I → Cube I) : Prop :=
  ∀ (i : I) (b : Bool), Function.Bijective (fun x => restrict i (g (fill i b x)))

private lemma equal_in_face {I : Type} [DecidableEq I] {g : Cube I → Cube I}
    (h : FaceBijective g) {i : I} {x z : Cube I} (hi : x i = z i)
    (hp : restrict i (g x) = restrict i (g z)) : x = z := by
  have hx := fill_restrict i x
  have hz : fill i (x i) (restrict i z) = z := by rw [hi, fill_restrict]
  apply eq_of_restrict _ hi
  apply (h i (x i)).1
  simpa only [hx, hz] using hp

private def UniqueFiber {I : Type} (g : Cube I → Cube I) (y : Cube I) : Prop :=
  ∃! x, g x = y

private lemma unique_flip {I : Type} [DecidableEq I] {g : Cube I → Cube I}
    (h : FaceBijective g) {y : Cube I} (hy : UniqueFiber g y) (i : I) :
    UniqueFiber g (flip y i) := by
  obtain ⟨x, hx, hxunique⟩ := hy
  obtain ⟨w, hw⟩ := (h i (!(x i))).2 (restrict i y)
  let z := fill i (!(x i)) w
  have hzi : z i = !(x i) := fill_self ..
  have hzproj : restrict i (g z) = restrict i y := hw
  have hz : g z = flip y i := by
    apply eq_of_restrict (hzproj.trans (restrict_flip i y).symm)
    rw [flip_at]
    apply eq_bnot_of_ne
    intro he
    have heq := hxunique z (eq_of_restrict hzproj he)
    exact bnot_ne (x i) (hzi.symm.trans (congrFun heq i))
  refine ⟨z, hz, ?_⟩
  intro v hv
  have hvproj : restrict i (g v) = restrict i y := hv ▸ restrict_flip i y
  by_cases hvi : v i = x i
  · have he := equal_in_face h hvi (hvproj.trans (congrArg (restrict i) hx).symm)
    exact False.elim (flip_ne i y (hv.symm.trans ((congrArg g he).trans hx)))
  · exact equal_in_face h ((eq_bnot_of_ne hvi).trans hzi.symm) (hvproj.trans hzproj.symm)

private lemma unique_everywhere {I : Type} [Fintype I] [DecidableEq I] {g : Cube I → Cube I}
    (h : FaceBijective g) {y : Cube I} (hy : UniqueFiber g y) (v : Cube I) : UniqueFiber g v := by
  have haux (s : Finset I) : UniqueFiber g (fun j => if j ∈ s then v j else y j) := by
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | insert i s hi ih =>
      let prev : Cube I := fun j => if j ∈ s then v j else y j
      have he : (fun j => if j ∈ insert i s then v j else y j) = Function.update prev i (v i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Finset.mem_insert, hj, prev]
      rw [he]
      by_cases hv : v i = prev i
      · simpa [hv] using ih
      · have hnext : UniqueFiber g (flip prev i) := unique_flip h ih i
        simpa only [flip, ← eq_bnot_of_ne hv] using hnext
  simpa using haux Finset.univ

private lemma has_sink {I : Type} [Finite I] (r : I → I → Prop)
    (h : ∀ i, ¬ Relation.TransGen r i i) (i₀ : I) : ∃ i, ∀ j, ¬ r i j := by
  classical
  by_contra! hn
  choose next hnext using hn
  let a (k : ℕ) := next^[k] i₀
  have hs (k : ℕ) : r (a k) (a (k + 1)) := by
    change r (next^[k] i₀) (next^[k + 1] i₀)
    rw [Function.iterate_succ_apply']
    exact hnext _
  have hr (i k : ℕ) : Relation.TransGen r (a i) (a (i + k + 1)) := by
    induction k with
    | zero => exact .single (hs i)
    | succ k ih => exact .tail ih (hs (i + k + 1))
  have hne (i j : ℕ) (hij : i < j) (he : a i = a j) : False := by
    have hp := hr i (j - i - 1)
    rw [show i + (j - i - 1) + 1 = j by omega, ← he] at hp
    exact h _ hp
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite a
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hne i j hij he
  · exact hne j i hji he.symm

private lemma outmap_bijective_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
      ∀ g : Cube I → Cube I, Acyclic g → Function.Bijective (outmap g) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ _ hcard g hg
    rcases isEmpty_or_nonempty I with hI | hI
    · letI := hI
      exact ⟨fun x y _ => Subsingleton.elim x y, fun x => ⟨x, Subsingleton.elim _ _⟩⟩
    · obtain ⟨i₀⟩ := hI
      have hface : FaceBijective (outmap g) := by
        intro i b
        have hsmall : Fintype.card (Without i) < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
        simpa only [projected_outmap] using
          ih _ hsmall (Without i) rfl (faceNetwork g i b) (acyclic_face hg i b)
      let zero : Cube I := fun _ => false
      obtain ⟨i, hsink⟩ := has_sink (Edge g zero) (hg zero) i₀
      have hs (j : I) : g (flip zero i) j = g zero j := by
        by_contra hn
        exact hsink j ⟨rfl, hn⟩
      have hflip : outmap g (flip zero i) = flip (outmap g zero) i := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [flip_at]
          change Bool.xor (flip zero i i) (g (flip zero i) i) = !(Bool.xor false (g zero i))
          rw [flip_at, hs]
          cases g zero i <;> rfl
        · change Bool.xor (flip zero i j) (g (flip zero i) j) = flip (outmap g zero) i j
          rw [hs]
          simp [flip, Function.update_of_ne hj, outmap]
      have hzero : UniqueFiber (outmap g) (outmap g zero) := by
        refine ⟨zero, rfl, ?_⟩
        intro x hx
        by_cases he : x i = zero i
        · exact equal_in_face hface he (congrArg (restrict i) hx)
        · have hei : x i = flip zero i i := by rw [flip_at]; exact eq_bnot_of_ne he
          have hproj : restrict i (outmap g x) = restrict i (outmap g (flip zero i)) := by
            rw [hx, hflip, restrict_flip]
          have hsame := equal_in_face hface hei hproj
          exact False.elim (flip_ne i (outmap g zero) (hflip.symm.trans ((congrArg (outmap g) hsame).symm.trans hx)))
      have hall := unique_everywhere hface hzero
      constructor
      · intro x y hxy
        obtain ⟨z, _, hz⟩ := hall (outmap g y)
        exact (hz x hxy).trans (hz y rfl).symm
      · intro y
        obtain ⟨x, hx, _⟩ := hall y
        exact ⟨x, hx⟩

private lemma outmap_bijective {I : Type} [Fintype I] [DecidableEq I]
    {g : Cube I → Cube I} (h : Acyclic g) : Function.Bijective (outmap g) :=
  outmap_bijective_aux (Fintype.card I) I rfl g h

private def sign (b : Bool) : ℝ := if b then 1 else -1
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def agree (a b : Bool) : ℝ := if a = b then 1 else 0

private def signProduct {I : Type} [Fintype I] (x : Cube I) : ℝ := ∏ i, sign (x i)

private lemma cube_sum_product {I R : Type} [Fintype I] [DecidableEq I] [CommSemiring R]
    (c : I → Bool → R) :
    (∑ x : Cube I, ∏ i, c i (x i)) = ∏ i, (c i false + c i true) := by
  classical
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) c
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.univ_bool, add_comm] using h

private lemma sign_sum {I : Type} [Fintype I] [DecidableEq I] (i₀ : I) :
    (∑ x : Cube I, signProduct x) = 0 := by
  classical
  unfold signProduct
  rw [cube_sum_product]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by norm_num [sign])

private def masked {I : Type} (g : Cube I → Cube I) (m x : Cube I) : Cube I :=
  fun i => if m i then g x i else false

private lemma acyclic_masked {I : Type} [DecidableEq I] {g : Cube I → Cube I}
    (hg : Acyclic g) (m : Cube I) : Acyclic (masked g m) := by
  intro x i h
  apply hg x i
  apply map_path id _ h
  intro u v huv
  exact ⟨huv.1, fun he => huv.2 (by simpa [masked] using congrArg (fun b => if m v then b else false) he)⟩

private lemma xor_false_iff (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma fixed_count {I : Type} [Fintype I] [DecidableEq I]
    {g : Cube I → Cube I} (hg : Acyclic g) :
    (∑ x : Cube I, ∏ i, agree (x i) (g x i)) = 1 := by
  obtain ⟨z, hz⟩ := (outmap_bijective hg).surjective (fun _ => false)
  have fixed (x : Cube I) : (∀ i, x i = g x i) ↔ outmap g x = fun _ => false := by
    constructor
    · intro h
      exact funext fun i => (xor_false_iff _ _).2 (h i)
    · intro h i
      exact (xor_false_iff _ _).1 (congrFun h i)
  calc
    _ = ∏ i, agree (z i) (g z i) := by
      refine Finset.sum_eq_single_of_mem z (Finset.mem_univ z) ?_
      intro x _ hx
      have hnf : ¬ ∀ i, x i = g x i := fun hf =>
        hx ((outmap_bijective hg).injective (((fixed x).1 hf).trans hz.symm))
      push Not at hnf
      obtain ⟨i, hi⟩ := hnf
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [agree, hi])
    _ = 1 := Finset.prod_eq_one (fun i _ => by simp [agree, (fixed z).2 hz i])

private lemma signed_mask {I : Type} [Fintype I] [DecidableEq I] (x f : Cube I) :
    (∑ m : Cube I, signProduct m * ∏ i, agree (x i) (if m i then f i else false)) =
      signProduct x * ∏ i, bit (f i) := by
  simp_rw [signProduct, ← Finset.prod_mul_distrib]
  rw [cube_sum_product (fun i b => sign b * agree (x i) (if b then f i else false))]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases f i <;> norm_num [sign, bit, agree]

private lemma boolean_vanish {I : Type} [Fintype I] [DecidableEq I] (i₀ : I)
    {g : Cube I → Cube I} (hg : Acyclic g) :
    (∑ x : Cube I, signProduct x * ∏ i, bit (g x i)) = 0 := by
  calc
    _ = ∑ x : Cube I, ∑ m : Cube I, signProduct m * ∏ i, agree (x i) (masked g m x i) := by
      exact Finset.sum_congr rfl fun x _ => (signed_mask x (g x)).symm
    _ = ∑ m : Cube I, signProduct m * (∑ x : Cube I, ∏ i, agree (x i) (masked g m x i)) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = 0 := by
      simp_rw [fixed_count (acyclic_masked hg _), mul_one]
      exact sign_sum i₀

private noncomputable def indicatorNetwork {I : Type} (g : Cube I → I → ℝ)
    (values : I → ℝ) (x : Cube I) (i : I) : Bool := by
  classical
  exact decide (g x i = values i)

private lemma indicator_acyclic {I : Type} [DecidableEq I] {g : Cube I → I → ℝ}
    (hg : Acyclic g) (values : I → ℝ) : Acyclic (indicatorNetwork g values) := by
  classical
  intro x i h
  apply hg x i
  apply map_path id _ h
  intro u v huv
  refine ⟨huv.1, fun he => huv.2 ?_⟩
  change g (flip x u) v = g x v at he
  simp [indicatorNetwork, he]

private lemma real_vanish {I : Type} [Fintype I] [DecidableEq I] (i₀ : I)
    {g : Cube I → I → ℝ} (hg : Acyclic g) :
    (∑ x : Cube I, signProduct x * ∏ i, g x i) = 0 := by
  classical
  let vals : Finset ℝ := Finset.univ.image (fun p : Cube I × I => g p.1 p.2)
  have hval (x : Cube I) (i : I) :
      (∑ v ∈ vals, v * bit (decide (g x i = v))) = g x i := by
    have hm : g x i ∈ vals := Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single_of_mem (g x i) hm]
    · simp [bit]
    · intro v _ hv
      simp [bit, Ne.symm hv]
  have hprod (x : Cube I) : (∏ i, g x i) =
      ∑ v ∈ Fintype.piFinset (fun _ : I => vals),
        (∏ i, v i) * (∏ i, bit (indicatorNetwork g v x i)) := by
    simp_rw [← Finset.prod_mul_distrib, indicatorNetwork]
    simpa only [hval] using
      (Finset.sum_prod_piFinset vals (fun i v => v * bit (decide (g x i = v)))).symm
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  simp_rw [mul_left_comm (signProduct _) (∏ i, v i), ← Finset.mul_sum]
  rw [boolean_vanish i₀ (indicator_acyclic hg v), mul_zero]

private lemma pathProduct_snoc {I R : Type} [Semigroup R] (e : I → I → R)
    (a b c : I) (l : List I) :
    pathProduct e a (l ++ [b]) c = pathProduct e a l b * e b c := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih => simp [pathProduct, ih, mul_assoc]

private lemma nonzero_path {I R : Type} [Semiring R] [NoZeroDivisors R]
    {e : I → I → R} {r : I → I → Prop} {a b : I}
    (h : ∀ i j, r i j → e i j ≠ 0) (p : Relation.TransGen r a b) :
    ∃ l : List I, pathProduct e a l b ≠ 0 := by
  induction p with
  | single edge => exact ⟨[], h _ _ edge⟩
  | @tail b c _ edge ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [b], by rw [pathProduct_snoc]; exact mul_ne_zero hl (h _ _ edge)⟩

private lemma map_nonempty_product {I R : Type} [CommMonoid R] (T : R → R)
    (hT : ∀ a b, T (a * b) = T a * T b) (f : I → R)
    (s : Finset I) (hs : s.Nonempty) : T (∏ i ∈ s, f i) = ∏ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    by_cases h : s.Nonempty
    · rw [Finset.prod_insert hi, Finset.prod_insert hi, hT, ih h]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp

private abbrev End (Y : Type) := AddMonoid.End (Y → ℝ)

private lemma compose_apply {Y : Type} (A B : End Y) (f : Y → ℝ) :
    (A * B) f = A (B f) := rfl

private lemma negative_apply {Y : Type} (A : End Y) (f : Y → ℝ) (y : Y) :
    (-A) f y = -A f y := rfl

private lemma sign_operator {Y I : Type} (S : Subring (End Y)) [IsMulCommutative S]
    (x : Cube I) (s : Finset I) (w : Y → ℝ) (y : Y) :
    ((↑(∏ i ∈ s, (if x i then 1 else -1 : S)) : End Y) w) y =
      (∏ i ∈ s, sign (x i)) * w y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Subring.coe_mul, compose_apply]
    cases h : x i <;> simp [h, sign, negative_apply, ih]

end OMA.S_mo_209676

open OMA.S_mo_209676

theorem OMA.solution : type_of% @OMA.S_mo_209676.main := by
  intro Y n hn D f _ hcomm hprod hcycle
  classical
  let S := Subring.closure (Set.range D)
  letI : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hcomm i j)
  let d : Fin n → S := fun i => ⟨D i, Subring.subset_closure ⟨i, rfl⟩⟩
  let select (i : Fin n) (b : Bool) : S := if b then 1 + d i else 1
  let act (x : Cube (Fin n)) : S := ∏ i, select i (x i)
  have hselect (i : Fin n) (b : Bool) (u v : Y → ℝ) :
      (↑(select i b) : End Y) (u * v) =
        (↑(select i b) : End Y) u * (↑(select i b) : End Y) v := by
    cases b
    · rfl
    · change (1 + D i) (u * v) = (1 + D i) u * (1 + D i) v
      change u * v + D i (u * v) = (u + D i u) * (v + D i v)
      rw [hprod]
      ring
  have hact_aux (x : Cube (Fin n)) (s : Finset (Fin n)) (u v : Y → ℝ) :
      (↑(∏ i ∈ s, select i (x i)) : End Y) (u * v) =
        (↑(∏ i ∈ s, select i (x i)) : End Y) u * (↑(∏ i ∈ s, select i (x i)) : End Y) v := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, Subring.coe_mul, compose_apply, ih, hselect]
  have hact (x : Cube (Fin n)) (u v : Y → ℝ) :
      (↑(act x) : End Y) (u * v) = (↑(act x) : End Y) u * (↑(act x) : End Y) v :=
    hact_aux x _ u v
  have hflip (x : Cube (Fin n)) (i : Fin n) (h : x i = false) :
      act (flip x i) = act x * (1 + d i) := by
    have hpart := Finset.mul_prod_erase Finset.univ (fun j => select j ((flip x i) j))
      (Finset.mem_univ i)
    have hbase := Finset.mul_prod_erase Finset.univ (fun j => select j (x j)) (Finset.mem_univ i)
    have he : (∏ j ∈ Finset.univ.erase i, select j ((flip x i) j)) =
        ∏ j ∈ Finset.univ.erase i, select j (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_erase.mp hj).1
      simp [OMA.S_mo_209676.flip, hj']
    unfold act
    rw [← hpart, he, flip_at, h, ← hbase, h]
    simp [select, mul_comm]
  have hlist : (↑(∏ i, d i) : End Y) = ((List.finRange n).map D).prod := by
    rw [← List.toFinset_finRange n, List.prod_toFinset d (List.nodup_finRange n)]
    change S.subtype ((List.map d (List.finRange n)).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  let scalar (b : Bool) : S := if b then 1 else -1
  have hexpand : (∏ i, d i) =
      ∑ x : Cube (Fin n), (∏ i, scalar (x i)) * act x := by
    unfold act
    simp_rw [← Finset.prod_mul_distrib]
    rw [cube_sum_product (fun i b => scalar b * select i b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [scalar, select]
  funext y
  let g (x : Cube (Fin n)) (j : Fin n) : ℝ := (↑(act x) : End Y) (f j) y
  have hdelta (x : Cube (Fin n)) (i j : Fin n) (h : x i = false) :
      g (flip x i) j - g x j = (↑(act x) : End Y) (D i (f j)) y := by
    unfold g
    rw [hflip x i h]
    change (↑(act x) : End Y) (f j + D i (f j)) y -
      (↑(act x) : End Y) (f j) y = _
    rw [map_add]
    exact add_sub_cancel_left _ _
  have hpaths (x : Cube (Fin n)) (a b : Fin n) (l : List (Fin n)) :
      pathProduct (fun i j => (↑(act x) : End Y) (D i (f j)) y) a l b =
        (↑(act x) : End Y) (pathProduct (fun i j => D i (f j)) a l b) y := by
    induction l generalizing a with
    | nil => rfl
    | cons j l ih => simp only [pathProduct, hact, Pi.mul_apply, ih]
  have hg : Acyclic g := by
    intro x i path
    have hstep (a b : Fin n) (he : Edge g x a b) :
        (↑(act x) : End Y) (D a (f b)) y ≠ 0 := by
      rw [← hdelta x a b he.1]
      exact sub_ne_zero.mpr he.2
    obtain ⟨l, hl⟩ := nonzero_path hstep path
    apply hl
    rw [hpaths, hcycle]
    simp
  let ev : S →+ ℝ :=
    { toFun := fun a : S => (↑a : End Y) (∏ i, f i) y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc
    _ = ev (∏ i, d i) := by
      change ((List.finRange n).map D).prod (∏ i, f i) y = (↑(∏ i, d i) : End Y) (∏ i, f i) y
      rw [hlist]
    _ = ∑ x : Cube (Fin n), ev ((∏ i, scalar (x i)) * act x) := by
      rw [hexpand, map_sum]
    _ = ∑ x : Cube (Fin n), signProduct x * ∏ i, g x i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change (↑(∏ i, scalar (x i)) : End Y) ((↑(act x) : End Y) (∏ i, f i)) y = _
      rw [sign_operator S x Finset.univ, map_nonempty_product _ (hact x) f _ hnonempty]
      simp [g, signProduct]
    _ = 0 := real_vanish ⟨0, hn⟩ hg

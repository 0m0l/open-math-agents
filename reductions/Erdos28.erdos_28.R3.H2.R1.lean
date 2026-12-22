import OMAReductions.R_Erdos28_erdos_28_R3

/-
Erdős 28. Repeated differences and two scales for a pair of translates

Suppose the ordered sum counts of an asymptotic basis are bounded.
Take consecutive dyadic bands in its increasing enumeration. Each contributes
many pairs to cells of the same length. Cross their endpoints to control
the second moment of the difference counts by the putative sum cap.
This gives a positive proportion of shifts with as many starts as desired,
and a linear bound on the locations of the starts relative to the shift.

Colour pairs of starts by all three ordered sum counts and by two distance
tests. Finite Ramsey extraction and a packing bound eliminate the intermediate
distances. One fixed triple of counts and one geometry then persist for
arbitrarily large sizes, on a positive upper density of shifts at each size.
H1 and H2 ask to exclude the narrow and widely spaced families respectively.
The constants L and D may depend on k. The proof does not assume one shift
or one set of starts works at different sizes.
-/

-- Credit: @FelixDou

namespace OMA.R_Erdos28_erdos_28_R3_H2_R1

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise

/-- Exclude starts packed within a fraction of the shift for a fixed triple of counts. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * (y-x) < d)))

/-- Exclude starts spaced by many times the shift for a fixed triple of counts. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * d < y-x)))

/-- The basis property bounds the increasing enumeration from above. -/
theorem basis_sequence (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    ∃ (a : ℕ → ℕ) (H : ℕ), StrictMono a ∧ (∀ i, a i ∈ A) ∧
      ∀ k, a k < H + (k + 1)^2 := by
  obtain ⟨b, hb⟩ := h.bddAbove
  have cover (n : ℕ) (hn : b < n) : ∃ x ∈ A, ∃ y ∈ A, x + y = n := by
    apply Set.mem_add.mp
    by_contra h'
    exact hn.not_ge (hb (show n ∈ (A + A)ᶜ from h'))
  have ha : (Set.ofPred (· ∈ A)).Infinite := by
    intro hf
    obtain ⟨m, hm⟩ := hf.bddAbove
    obtain ⟨x, hx, y, hy, e⟩ := cover (b + 2*m + 1) (by omega)
    have h₁ : x ≤ m := hm hx
    have h₂ : y ≤ m := hm hy
    omega
  refine ⟨Nat.nth (· ∈ A), b+1, Nat.nth_strictMono ha,
    Nat.nth_mem_of_infinite ha, ?_⟩
  intro k
  let N := b + 1 + (k+1)^2
  let s := (range N).filter (· ∈ A)
  have lower : #(Ico (b+1) N) ≤ #(s ×ˢ s) := by
    apply card_le_card_of_surjOn (fun z : ℕ × ℕ => z.1 + z.2)
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    obtain ⟨x, hx, y, hy, e⟩ := cover n hlo
    exact ⟨(x,y), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hx⟩,
       mem_filter.mpr ⟨mem_range.mpr (by omega), hy⟩⟩, e⟩
  rw [Nat.card_Ico, card_product, show N - (b+1) = (k+1)^2 by dsimp [N]; omega] at lower
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  change k < #s
  nlinarith

/-- Squared size is bounded by the number of labels times the collision count. -/
theorem collision_count {s t : Finset ℕ} {f : ℕ → ℕ} (h : ∀ x ∈ s, f x ∈ t) :
    (#s)^2 ≤ #t * #((s ×ˢ s).filter fun z => f z.1 = f z.2) := by
  let w := fun j => #(s.filter fun x => f x = j)
  have he : #s = ∑ j ∈ t, w j := card_eq_sum_card_fiberwise (f := f) h
  have he' : #((s ×ˢ s).filter fun z => f z.1 = f z.2) = ∑ j ∈ t, (w j)^2 := by
    have hm : ∀ z ∈ (s ×ˢ s).filter (fun z => f z.1 = f z.2), f z.1 ∈ t :=
      fun z hz => h _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => f z.1) (t := t) hm]
    apply sum_congr rfl
    intro j _
    unfold w
    rw [sq, ← card_product, ← filter_product, filter_filter]
    apply congrArg Finset.card
    apply filter_congr
    intro z _
    exact ⟨fun ⟨e,e'⟩ => ⟨e',e.symm.trans e'⟩, fun ⟨e,e'⟩ => ⟨e.trans e'.symm,e⟩⟩
  rw [he, he']
  simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => 1) w

lemma band_size {a : ℕ → ℕ} (ha : StrictMono a) (B i : ℕ) :
    #(((Ico (B * 2^i) (B * 2^(i+1))).image a)) = B * 2^i := by
  rw [card_image_of_injective _ ha.injective, Nat.card_Ico, pow_succ, ← mul_assoc]
  omega

lemma band_disjoint {a : ℕ → ℕ} (ha : StrictMono a) (B : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (((Ico (B * 2^i) (B * 2^(i+1))).image a)) (((Ico (B * 2^j) (B * 2^(j+1))).image a)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  obtain ⟨s, hs, e⟩ := mem_image.mp hy
  have : s = r := ha.injective e
  obtain ⟨hr₁, hr₂⟩ := mem_Ico.mp hr
  obtain ⟨hs₁, hs₂⟩ := mem_Ico.mp hs
  rcases lt_or_gt_of_ne hij with hij | hij
  · have hle : B * 2^(i+1) ≤ B * 2^j := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
    omega
  · have hle : B * 2^(j+1) ≤ B * 2^i := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
    omega

lemma band_ceiling {a : ℕ → ℕ} {H B : ℕ} (hg : ∀ k, a k < H + (k+1)^2)
    (hB : H ≤ B^2) {i x : ℕ} (hx : x ∈ ((Ico (B * 2^i) (B * 2^(i+1))).image a)) :
    x < 5 * B^2 * (2^i)^2 := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  have hr' := (mem_Ico.mp hr).2
  have h₁ : (r+1)^2 ≤ (B * 2^(i+1))^2 := Nat.pow_le_pow_left hr' 2
  have h₂ : H ≤ B^2 * (2^i)^2 :=
    hB.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [pow_succ 2 i] at h₁
  nlinarith [hg r]

lemma band_mass {a : ℕ → ℕ} {H B : ℕ} (ha : StrictMono a)
    (hg : ∀ k, a k < H + (k+1)^2) (hB : H ≤ B^2) (i : ℕ) :
    B^2 ≤ #(((((Ico (B * 2^i) (B * 2^(i+1))).image a)) ×ˢ (((Ico (B * 2^i) (B * 2^(i+1))).image a))).filter
      fun z => z.1 / (5 * B^2) = z.2 / (5 * B^2)) := by
  have e := collision_count (s := ((Ico (B * 2^i) (B * 2^(i+1))).image a)) (t := range ((2^i)^2))
    (f := fun x => x / (5 * B^2))
    (fun _ hx => mem_range.mpr (Nat.div_lt_of_lt_mul (band_ceiling hg hB hx)))
  rw [band_size ha, card_range, mul_pow, mul_comm (B^2)] at e
  exact Nat.le_of_mul_le_mul_left e (by positivity)

lemma same_cell (S : Finset ℕ) {D : ℕ} (hd : 0 < D) :
    #((S ×ˢ S).filter (fun z => z.1 / D = z.2 / D)) ≤
      2 * ∑ d ∈ range D, #((S.filter (fun x => x + d ∈ S))) := by
  let P := ((S ×ˢ S).filter (fun z => z.1 / D = z.2 / D))
  let U := (range D).biUnion fun d => ((S.filter (fun x => x + d ∈ S))) ×ˢ ({d} : Finset ℕ)
  have ub : #U ≤ ∑ d ∈ range D, #((S.filter (fun x => x + d ∈ S))) := by
    simpa only [card_product, card_singleton, mul_one] using card_biUnion_le (s := range D)
      (t := fun d => ((S.filter (fun x => x + d ∈ S))) ×ˢ ({d} : Finset ℕ))
  have hc (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (e : x / D = y / D)
      (hxy : x ≤ y) : (x,y-x) ∈ U := by
    have h₁ := Nat.lt_div_mul_add (a := y) hd
    rw [← e] at h₁
    have h₂ := Nat.div_mul_le_self x D
    exact mem_biUnion.mpr ⟨y-x, mem_range.mpr (by omega),
      mem_product.mpr ⟨mem_filter.mpr ⟨hx, by rwa [Nat.add_sub_of_le hxy]⟩,
        mem_singleton_self _⟩⟩
  let f := fun z : ℕ × ℕ => (decide (z.1 ≤ z.2), min z.1 z.2, max z.1 z.2 - min z.1 z.2)
  have hinj : #P ≤ #((univ : Finset Bool) ×ˢ U) := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hm,he⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      refine mem_product.mpr ⟨mem_univ _, ?_⟩
      change (min x y, max x y - min x y) ∈ U
      rcases le_total x y with h|h
      · rw [min_eq_left h, max_eq_right h]
        exact hc x y hx hy he h
      · rw [min_eq_right h, max_eq_left h]
        exact hc y x hy hx he.symm h
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ eq
      simp [f] at eq
      apply Prod.ext <;> dsimp <;> omega
  rw [card_product, show #(univ : Finset Bool) = 2 by decide] at hinj
  exact hinj.trans (Nat.mul_le_mul_left _ ub)

/-- The one-sided short difference mass grows linearly with the number of
disjoint rank bands included. -/
theorem short_mass {a : ℕ → ℕ} {H B : ℕ} (ha : StrictMono a)
    (hg : ∀ k, a k < H + (k+1)^2) (hB : H ≤ B^2) (hpos : 0 < B)
    (T : ℕ) :
    let S := (range (B * 2^T)).image a
    T * B^2 ≤ 2 * ∑ d ∈ range (5 * B^2), #((S.filter (fun x => x + d ∈ S))) := by
  intro S
  let D := 5 * B^2
  let P (i : ℕ) := ((((Ico (B * 2^i) (B * 2^(i+1))).image a)) ×ˢ (((Ico (B * 2^i) (B * 2^(i+1))).image a))).filter
    fun z => z.1 / D = z.2 / D
  have hd : (↑(range T) : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    exact disjoint_left.mp (band_disjoint ha B hne)
      (mem_product.mp (mem_filter.mp hz).1).1 (mem_product.mp (mem_filter.mp hz').1).1
  have sub : (range T).biUnion P ⊆ ((S ×ˢ S).filter fun z => z.1 / D = z.2 / D) := by
    intro z hz
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hz
    have mi : B * 2^(i+1) ≤ B * 2^T :=
      Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
    have hs : ((Ico (B * 2^i) (B * 2^(i+1))).image a) ⊆ S := by
      apply image_mono
      exact fun x hx => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hx).2 mi)
    exact mem_filter.mpr ⟨product_subset_product hs hs (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  calc
    T * B^2 = ∑ _i ∈ range T, B^2 := by simp
    _ ≤ ∑ i ∈ range T, #(P i) := sum_le_sum (fun i _ => band_mass ha hg hB i)
    _ = #((range T).biUnion P) := (card_biUnion hd).symm
    _ ≤ _ := (card_le_card sub).trans (same_cell S (by unfold D; positivity))

/-- A pointwise sum cap bounds the second moment of differences. The proof
inserts the two crossed summands into a single ordered sum fiber. -/
theorem energy {A : Set ℕ} {M : ℕ} (cap : ∀ n, sumRep A n ≤ M)
    {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ A) (D : Finset ℕ) :
    ∑ d ∈ D, (#((S.filter (fun x => x + d ∈ S))))^2 ≤ M * (#S)^2 := by
  let P := D.sigma (fun d => (S.filter (fun x => x + d ∈ S)) ×ˢ (S.filter (fun x => x + d ∈ S)))
  let f := fun z : Σ _d : ℕ, ℕ × ℕ => (z.2.1, z.2.2 + z.1)
  have hF : ∀ z ∈ P, f z ∈ S ×ˢ S := by
    rintro ⟨d,x,y⟩ hz
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_sigma.mp hz).2
    exact mem_product.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).2⟩
  have bound (p : ℕ × ℕ) (_ : p ∈ S ×ˢ S) :
      #(P.filter (fun z => f z = p)) ≤ M := by
    apply le_trans _ (cap (p.1+p.2))
    rw [sumRep_def]
    apply card_le_card_of_injOn (fun z : Σ _d : ℕ, ℕ × ℕ => (z.2.1 + z.1, z.2.2))
    · rintro ⟨d,x,y⟩ hz
      obtain ⟨hz',e⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hz').2
      refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_, hS (mem_filter.mp hx).2,
        hS (mem_filter.mp hy).1⟩
      rw [← e]
      dsimp [f]
      omega
    · rintro ⟨d,x,y⟩ hz ⟨e,u,v⟩ hw eq
      have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      simp [f] at h eq
      obtain rfl : x = u := h.1
      obtain rfl : y = v := eq.2
      obtain rfl : d = e := Nat.add_left_cancel eq.1
      rfl
  have hu := card_le_mul_card_image_of_maps_to (f := f) hF M bound
  simpa only [P, card_sigma, card_product, sq] using hu

/-- A dense set of large values from the first and second moments. -/
lemma large_fibers (D : Finset ℕ) (w : ℕ → ℕ) (K L : ℕ)
    (h : L + #D * K ≤ ∑ d ∈ D, w d) :
    L^2 ≤ #(D.filter (fun d => K < w d)) * ∑ d ∈ D, (w d)^2 := by
  let P := D.filter (fun d => K < w d)
  have h₁ : ∑ d ∈ D, w d ≤ (∑ d ∈ P, w d) + #D * K := by
    have h' := sum_le_card_nsmul (D.filter (fun d => ¬ K < w d)) w K
      (fun d hd => le_of_not_gt (mem_filter.mp hd).2)
    rw [smul_eq_mul] at h'
    have h'' := h'.trans (Nat.mul_le_mul_right K (card_filter_le _ _))
    exact le_trans (sum_filter_add_sum_filter_not D (fun d => K < w d) w).symm.le
      (Nat.add_le_add_left h'' _)
  have h₂ : L ≤ ∑ d ∈ P, w d := by omega
  have h₃ : (∑ d ∈ P, w d)^2 ≤ #P * ∑ d ∈ P, (w d)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => 1) w
  exact (Nat.pow_le_pow_left h₂ 2).trans (h₃.trans
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))))

/-- At the square cutoffs, all constants are explicit. -/
theorem popular_square {A : Set ℕ} {M : ℕ} (cap : ∀ n, sumRep A n ≤ M)
    {a : ℕ → ℕ} {H B : ℕ} (ha : StrictMono a) (haA : ∀ i, a i ∈ A)
    (hg : ∀ k, a k < H + (k+1)^2) (hB : H ≤ B^2) (hpos : 0 < B) (K : ℕ) :
    let T := 2 * (1 + 5 * K)
    B^2 ≤ M * (2^T)^2 *
      #((range (5 * B^2)).filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < (H + (B * 2^T)^2))) := by
  intro T
  let S := (range (B * 2^T)).image a
  let D := range (5 * B^2)
  let w := fun d => #((S.filter (fun x => x + d ∈ S)))
  have hmass : B^2 + #D * K ≤ ∑ d ∈ D, w d := by
    have e : T * B^2 ≤ 2 * ∑ d ∈ D, w d := short_mass ha hg hB hpos T
    unfold T at e
    rw [show #D = 5 * B^2 from card_range _]
    nlinarith only [e]
  have hS : (S : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact haA _
  have hsquare := (large_fibers D w K _ hmass).trans
    (Nat.mul_le_mul_left _ (energy cap hS D))
  rw [show #S = B * 2^T by
    unfold S; rw [card_image_of_injective _ ha.injective, card_range]] at hsquare
  have sub : D.filter (fun d => K < w d) ⊆ D.filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < (H + (B * 2^T)^2)) := by
    intro d hd
    obtain ⟨hd',hm⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hd', (S.filter (fun x => x + d ∈ S)), hm, ?_⟩
    intro s hs
    obtain ⟨hs₁, hs₂⟩ := mem_filter.mp hs
    refine ⟨hS hs₁,hS hs₂,?_⟩
    obtain ⟨i, hi, e⟩ := mem_image.mp hs₂
    rw [← e]
    exact (hg i).trans_le (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_range.mp hi) 2) _)
  have bound := hsquare.trans (Nat.mul_le_mul_right _ (card_le_card sub))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
  rw [← sq (B^2)]
  exact bound.trans_eq (by ring)

/-- Many differences have more than K witnesses in a slightly longer prefix.
The two constants are independent of the exceptional prefix of the basis. -/
theorem popular_density {A : Set ℕ} (h : (A + A)ᶜ.Finite)
    {M : ℕ} (cap : ∀ n, sumRep A n ≤ M) (K : ℕ) :
    let C := (2^(2 * (1 + 5 * K)))^2
    ∀ᶠ X : ℕ in atTop, X ≤ 20 * M * C *
      #((range X).filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < ((C+1)*X))) := by
  intro C
  obtain ⟨a,H,ha,haA,hg⟩ := basis_sequence A h
  filter_upwards [eventually_ge_atTop (5 * (H+1)^2)] with X hX
  let B := Nat.sqrt (X / 5)
  have hB : H+1 ≤ B := Nat.le_sqrt'.mpr (by omega)
  have hlo : H ≤ B^2 := by nlinarith
  have hleft : 5 * B^2 ≤ X := by
    have hb : B^2 ≤ X / 5 := Nat.sqrt_le' _
    omega
  have hright : X ≤ 20 * B^2 := by
    have hb : X / 5 < (B + 1)^2 := Nat.lt_succ_sqrt' _
    have he : (B+1)^2 ≤ 4 * B^2 := by nlinarith
    omega
  let T := 2 * (1 + 5 * K)
  have hbnd : H + (B * 2^T)^2 ≤ (C+1) * X := by
    rw [mul_pow, add_mul, one_mul, add_comm (C * X), mul_comm C]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right C (show B^2 ≤ X by omega))
  have sub : (range (5 * B^2)).filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < (H + (B * 2^T)^2)) ⊆
      (range X).filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < ((C+1) * X)) := by
    intro d hd
    obtain ⟨hm, S, hc, hs⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨range_mono hleft hm,S,hc,?_⟩
    intro x hx
    obtain ⟨e,f,g⟩ := hs x hx
    exact ⟨e, f, g.trans_le hbnd⟩
  have step := (popular_square cap ha haA hg hlo (by omega) K).trans
    (Nat.mul_le_mul_left _ (card_le_card sub))
  exact hright.trans ((Nat.mul_le_mul_left 20 step).trans_eq (by
    change 20 * (M * C * _) = _
    simp only [mul_assoc]))

variable {α : Type} [DecidableEq α]

/-- First select a set on which the colour of a pair only depends on its
smaller entry. -/
lemma canonical (C : Finset α) (hC : C.Nonempty) (f : ℕ → ℕ → α)
    (hf : ∀ x y, f x y ∈ C) (k : ℕ) (S : Finset ℕ) (hS : (#C + 1)^k ≤ #S) :
    ∃ U ⊆ S, k ≤ #U ∧ ∃ g : ℕ → α, (∀ x, g x ∈ C) ∧
      ∀ x ∈ U, ∀ y ∈ U, x < y → f x y = g x := by
  induction k generalizing S with
  | zero =>
    obtain ⟨c,hc⟩ := hC
    exact ⟨∅,empty_subset _, Nat.zero_le _, fun _ => c, fun _ => hc, by simp⟩
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one] at hS
    have hpow : 0 < (#C+1)^k := by positivity
    have hne : S.Nonempty := card_pos.mp (by omega)
    let a := min' S hne
    have ha : a ∈ S := min'_mem S hne
    have hsize : #C * (#C+1)^k ≤ #(S.erase a) := by
      rw [card_erase_of_mem ha, mul_comm #C]
      omega
    obtain ⟨c,hc,hs⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := f a) (fun y _ => hf a y) hC hsize
    obtain ⟨U,hU,hu,g,hg,he⟩ := ih _ hs
    have prop (x : ℕ) (hx : x ∈ U) : x ∈ S ∧ a < x ∧ f a x = c := by
      obtain ⟨he',he''⟩ := mem_filter.mp (hU hx)
      obtain ⟨hne',hx'⟩ := mem_erase.mp he'
      exact ⟨hx', lt_of_le_of_ne (min'_le S _ hx') hne'.symm,he''⟩
    have hau : a ∉ U := fun hh => (lt_irrefl a) (prop a hh).2.1
    refine ⟨insert a U, insert_subset ha (fun x hx => (prop x hx).1), ?_,
      fun x => if x = a then c else g x, ?_, ?_⟩
    · rw [card_insert_of_notMem hau]
      omega
    · intro x
      dsimp only
      split
      · exact hc
      · exact hg x
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx
      · have hy' := (mem_insert.mp hy).resolve_left hxy.ne'
        exact (prop y hy').2.2.trans (if_pos rfl).symm
      · have hax := (prop x hx).2.1
        have hy' := (mem_insert.mp hy).resolve_left (hax.trans hxy).ne'
        exact (he x hx y hy' hxy).trans (if_neg hax.ne').symm

/-- A finite multicolour Ramsey bound sufficient for the application. -/
theorem monochrome (C : Finset α) (hC : C.Nonempty) (f : ℕ → ℕ → α)
    (hf : ∀ x y, f x y ∈ C) (k : ℕ) (S : Finset ℕ) (hS : (#C+1)^(#C*k) ≤ #S) :
    ∃ c ∈ C, ∃ V ⊆ S, k ≤ #V ∧ ∀ x ∈ V, ∀ y ∈ V, x < y → f x y = c := by
  obtain ⟨U,hU,hu,g,hg,he⟩ := canonical C hC f hf _ _ hS
  obtain ⟨c,hc,hs⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := g) (fun x _ => hg x) hC hu
  refine ⟨c,hc,_,(filter_subset _ U).trans hU,hs,?_⟩
  intro x hx y hy hxy
  obtain ⟨hx',h⟩ := mem_filter.mp hx
  exact (he x hx' y (mem_filter.mp hy).1 hxy).trans h

/-- A set with all its distances on the intermediate scale is small. -/
lemma packing {d k : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (bounds : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ k * (y-x) ∧ y-x ≤ k*d) :
    #S ≤ k^2 + 1 := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    have ha : a ∈ S := min'_mem S h
    have ha' : ∀ x ∈ S, a ≤ x := fun x hx => min'_le S x hx
    let f (x : ℕ) := k * (x-a) / d
    rw [← card_range (k^2 + 1)]
    apply card_le_card_of_injOn f
    · intro x hx
      have hu : x-a ≤ k*d := by
        rcases (ha' x hx).eq_or_lt with e|e
        · rw [e, Nat.sub_self]; exact Nat.zero_le _
        exact (bounds a ha x hx e).2
      apply mem_range.mpr
      apply Nat.div_lt_of_lt_mul
      calc
        k * (x-a) ≤ k * (k*d) := Nat.mul_le_mul_left k hu
        _ < d * (k^2 + 1) := by nlinarith
    · have mono (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (e : x < y) :
          f x < f y := by
        have h₁ := (bounds x hx y hy e).1
        have h₂ : f x * d ≤ k * (x-a) := Nat.div_mul_le_self _ _
        have h₃ : k * (y-a) < f y * d + d := Nat.lt_div_mul_add hd
        have h₄ : k * (y-a) = k * (x-a) + k * (y-x) := by
          rw [← mul_add, show x-a + (y-x) = y-a by have := ha' x hx; omega]
        by_contra! he
        have := Nat.mul_le_mul_right d he
        omega
      intro x hx y hy eq
      rcases lt_trichotomy x y with e|e|e
      · exact ((mono x hx y hy e).ne eq).elim
      · exact e
      · exact ((mono y hy x hx e).ne eq.symm).elim
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

lemma extract {A : Set ℕ} {M : ℕ} (cap : ∀ n, sumRep A n ≤ M) (k L d : ℕ)
    (hd : 0 < d)
    (hp : let N := 2 * #((range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)))
          ∃ U : Finset ℕ, ((N+1)^(N*(k^2+2))) < #U ∧
            ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < L*d) :
    ∃ c ∈ (range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)),
    0 < d ∧ ∃ V : Finset ℕ, k ≤ #V ∧
    (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
    ∀ x ∈ V, ∀ y ∈ V, x < y →
      sumRep A (x+y) = c.1 ∧ sumRep A (x+y+d) = c.2.1 ∧
      sumRep A (x+y+2*d) = c.2.2.1 ∧
      (if c.2.2.2 then k * (y-x) < d else k * d < y-x) := by
  obtain ⟨S,hs,hS⟩ := hp
  let C := (range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset Bool)
  let f := fun x y : ℕ =>
    ((sumRep A (x+y),sumRep A (x+y+d),sumRep A (x+y+2*d),decide (k*(y-x)<d)),
      decide (k*d<y-x))
  have hC : C.Nonempty := ⟨((0,0,0,false),false),by simp [C]⟩
  have hf (x y : ℕ) : f x y ∈ C := by
    simp only [f,C,mem_product,mem_range,mem_univ, and_true]
    exact ⟨Nat.lt_succ_of_le (cap _), Nat.lt_succ_of_le (cap _), Nat.lt_succ_of_le (cap _)⟩
  have hc : #C = 2 * #((range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool))) := by simp [C, mul_comm]
  obtain ⟨⟨c,b⟩,hcb,V,hv,hsz,he⟩ :=
    monochrome C hC f hf (k^2+2) S (by rw [hc]; exact hs.le)
  have hlong : c.2.2.2 = false → b = true := by
    intro hh
    by_contra! hn
    have hc' : #V ≤ k^2+1 := by
      apply packing hd
      intro x hx y hy hxy
      have e := he x hx y hy hxy
      have h₁ := congrArg (fun t => t.1.2.2.2) e
      have h₂ := congrArg Prod.snd e
      simp [f,hh, Bool.eq_false_iff.mpr hn] at h₁ h₂
      exact ⟨h₁,by omega⟩
    omega
  refine ⟨c,(mem_product.mp hcb).1, hd, V, by nlinarith, (fun x hx => hS x (hv hx)), ?_⟩
  intro x hx y hy hxy
  have e := he x hx y hy hxy
  simp only [f,Prod.mk.injEq] at e
  have h₁ := congrArg Prod.fst e.1
  have h₂ := congrArg (fun c => c.2.1) e.1
  have h₃ := congrArg (fun c => c.2.2.1) e.1
  have h₄ := congrArg (fun c => c.2.2.2) e.1
  refine ⟨h₁,h₂,h₃,?_⟩
  cases hq : c.2.2.2
  · exact of_decide_eq_true (e.2.trans (hlong hq))
  · exact of_decide_eq_true (h₄.trans hq)

lemma trim_small {X C F : ℕ} {S : Finset ℕ}
    (h : X ≤ F * #S) (hx : 0 < X) (hf : 2 * F ≤ X) :
    X ≤ 4 * F * #(S.filter (fun d => C * X ≤ C * (4*F) * d ∧ 0 < d)) := by
  let Q := fun d : ℕ => C * X ≤ C * (4*F) * d ∧ 0 < d
  have hd : 0 < F := Nat.pos_of_mul_pos_right (hx.trans_le h)
  have hbad : S.filter (fun d => ¬ Q d) ⊆ range (X / (4 * F) + 1) := by
    intro d hh
    apply mem_range.mpr
    by_contra! h'
    have h₁ : X < (X / (4*F)+1) * (4*F) := by
      rw [add_mul,one_mul]
      exact Nat.lt_div_mul_add (by positivity)
    have h₂ := h₁.trans_le (Nat.mul_le_mul_right (4*F) h')
    apply (mem_filter.mp hh).2
    exact ⟨by rw [mul_assoc C, mul_comm (4*F)]; exact Nat.mul_le_mul_left C h₂.le, lt_of_lt_of_le (Nat.succ_pos _) h'⟩
  have hcard := card_le_card hbad
  rw [card_range] at hcard
  have e := Nat.mul_le_mul_right (4*F) hcard
  rw [add_mul,one_mul] at e
  have g := Nat.div_mul_le_self X (4*F)
  have eq := card_filter_add_card_filter_not (s := S) Q
  change X ≤ 4 * F * #(S.filter Q)
  rw [← eq, mul_add] at h
  nlinarith only [e,g,h,hf]

lemma shared_color {ι : Type} [DecidableEq ι] (C : Finset ι)
    (q : ι → ℕ → Prop)
    [∀ i, DecidablePred (q i)] (S : Finset ℕ) {X F : ℕ}
    (hx : 0 < X) (h : X ≤ F * #S) (sub : ∀ d ∈ S, d < X ∧ ∃ c ∈ C, q c d) :
    ∃ c ∈ C, X ≤ F * #C * #((range X).filter (q c)) := by
  have hs : S ⊆ C.biUnion (fun c => (range X).filter (q c)) := by
    intro d hd
    obtain ⟨h', c, hc, he⟩ := sub d hd
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_range.mpr h',he⟩⟩
  have e : #S ≤ ∑ c ∈ C, #((range X).filter (q c)) :=
    (card_le_card hs).trans card_biUnion_le
  by_contra! hn
  have hne : C.Nonempty := by
    by_contra! hc
    rw [hc,sum_empty] at e
    have : #S = 0 := by omega
    rw [this, mul_zero] at h
    omega
  have hu := sum_lt_sum_of_nonempty hne hn
  rw [← mul_sum,sum_const,smul_eq_mul] at hu
  exact hu.not_ge (by
    calc
      #C * X ≤ #C * (F * ∑ c ∈ C, #((range X).filter (q c))) :=
        Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ e))
      _ = F * #C * ∑ c ∈ C, #((range X).filter (q c)) := by ring)

theorem at_size {A : Set ℕ} (h : (A + A)ᶜ.Finite) {M : ℕ}
    (cap : ∀ n, sumRep A n ≤ M) (k : ℕ) :
    ∃ L D : ℕ, ∀ᶠ X : ℕ in atTop, ∃ c ∈ (range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)),
      X ≤ D * #((range X).filter (fun d => 0 < d ∧ ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = c.1 ∧ sumRep A (x+y+d) = c.2.1 ∧
            sumRep A (x+y+2*d) = c.2.2.1 ∧
            (if c.2.2.2 then k * (y-x) < d else k * d < y-x))) := by
  let N := 2 * #((range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)))
  let K := (N+1)^(N*(k^2+2))
  let C := (2^(2 * (1 + 5 * K)))^2
  let F := 20 * M * C
  refine ⟨(C+1)*(4*F), 4*F * #((range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool))), ?_⟩
  filter_upwards [popular_density h cap K, eventually_gt_atTop 0,
    eventually_ge_atTop (2*F)] with X hX hx hf
  let S := (range X).filter (fun d => ∃ U : Finset ℕ, K < #U ∧
        ∀ u ∈ U, u ∈ A ∧ u+d ∈ A ∧ u+d < ((C+1)*X))
  have hsize : X ≤ F * #S := hX
  have trim := trim_small (C := C+1) hsize hx hf
  let L := (C+1)*(4*F)
  refine shared_color (range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool))
    (fun c d => 0 < d ∧ ∃ V : Finset ℕ, k ≤ #V ∧
      (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
      ∀ x ∈ V, ∀ y ∈ V, x < y →
        sumRep A (x+y) = c.1 ∧ sumRep A (x+y+d) = c.2.1 ∧
        sumRep A (x+y+2*d) = c.2.2.1 ∧
        (if c.2.2.2 then k * (y-x) < d else k * d < y-x)) _ hx trim ?_
  intro d hd
  obtain ⟨hdS,h₁,h₂⟩ := mem_filter.mp hd
  obtain ⟨hr,T,ht,hT⟩ := mem_filter.mp hdS
  refine ⟨mem_range.mp hr, extract cap k L d h₂ ⟨T,ht,?_⟩⟩
  intro x htx
  obtain ⟨hxA,hdA,he⟩ := hT x htx
  exact ⟨hxA,hdA,he.trans_le h₁⟩

theorem persistent_profile {A : Set ℕ} (h : (A + A)ᶜ.Finite) {M : ℕ}
    (cap : ∀ n, sumRep A n ≤ M) :
    ∃ c ∈ (range (M+1) ×ˢ range (M+1) ×ˢ range (M+1) ×ˢ (univ : Finset Bool)),
      ∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧ ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = c.1 ∧ sumRep A (x+y+d) = c.2.1 ∧
            sumRep A (x+y+2*d) = c.2.2.1 ∧
            (if c.2.2.2 then k * (y-x) < d else k * d < y-x))) := by
  apply (frequently_exists_finset _).mp
  apply Frequently.of_forall
  intro k
  obtain ⟨L,D,hf⟩ := at_size h cap k
  obtain ⟨c,hc,he⟩ := (frequently_exists_finset _).mp hf.frequently
  exact ⟨c,hc,L,D,he⟩

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R3.H2 := by
  intro narrow spaced A h B N
  by_contra! bounded
  let M := max B ((range N).sup (sumRep A))
  have cap : ∀ n, sumRep A n ≤ M := by
    intro n
    rcases lt_or_ge n N with hn|hn
    · exact le_max_of_le_right (le_sup (f := sumRep A) (mem_range.mpr hn))
    · exact le_max_of_le_left (bounded n hn).le
  obtain ⟨⟨p,q,r,b⟩,_,freq⟩ := persistent_profile h cap
  cases b
  · exact spaced A M p q r h cap freq
  · exact narrow A M p q r h cap freq

end OMA.R_Erdos28_erdos_28_R3_H2_R1

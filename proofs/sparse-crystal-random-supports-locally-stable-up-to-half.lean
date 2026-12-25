import OMAStatements.S_sparse_crystal_random_supports_locally_stable_up_to_half

/-!
# Local determination from random cyclic diffraction data, up to half filling

Problem by Ruilin Zhang and Hai Zhang, arXiv:2611.40405, cyclic case.
Formal statement by @nlhoahiep. Proof by @brownjasonlee with Codex.

Mark an occupied location and translate it to zero. Sort the remaining
opposite pairs by occupancy. Write B for the m empty pairs and A for
the doubled pairs. The derivative at an impulse loses just the odd
directions on A. We recover those directions on the empty rows using
an odd perturbation with a window of m+4 sine modes.

The spectral argument uses polynomial interpolation and finite
orthogonality. A counting argument rules out missing coefficients and
loss of cosine rank. Disjoint translates supply isolated rows for
each bounded set of columns. At most four additional columns can lie
in a given span of all but one of the requested columns. Counting
deletions in both directions then controls the large dependent sets.

Comparing adjacent pair counts controls both tails uniformly in the
support size. A compactness argument turns the two derivative tests
into an injective derivative on the given support. Finally, double
counting marked supports removes the conditioning. No hypothesis on
the factorization of the ambient size is needed.

The statement concerns local injectivity of the linearization at a
witness, with no lower bound on its smallest singular value.
-/

section
noncomputable section
open Finset
namespace Crystal
variable {N : ℕ} [NeZero N]
def dirs (N : ℕ) : Finset (Fin N) := univ.filter fun i => 0 < i.val ∧ 2*i.val < N
def IsPivot (B C : Finset (Fin N)) (j : Fin N) : Prop :=
  ∃ b ∈ B, (b-j ∈ B ∨ -(b-j) ∈ B) ∧
    (b+j ∈ dirs N \ B ∨ -(b+j) ∈ dirs N \ B) ∧
    ∀ i ∈ C, i ≠ j →
     (b-i ∈ B ∨ -(b-i) ∈ B) ∧ (b+i ∈ B ∨ -(b+i) ∈ B)
def PivotFree (B : Finset (Fin N)) (L : ℕ) : Prop :=
  ∀ C ⊆ dirs N, C.card ≤ L → ∀ j ∈ C, IsPivot B C j
end Crystal
end
end

section
noncomputable section
open Finset
namespace Crystal
variable {N : ℕ} [NeZero N]

def ends (N : ℕ) : Finset (Fin N) := univ.filter fun i => -i = i

theorem dir_iff {i : Fin N} : i ∈ dirs N ↔ 0 < i.val ∧ 2*i.val < N := by
  simp [dirs]

omit [NeZero N] in
theorem fixed_iff {i : Fin N} : i ∈ ends N ↔ -i = i := by simp [ends]

theorem fixed_val {i : Fin N} : i ∈ ends N ↔ i = 0 ∨ 2*i.val = N := by
  rw [fixed_iff, Fin.ext_iff, Fin.val_neg]
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg hi]
    omega

theorem dir_ne {i : Fin N} (h : i ∈ dirs N) : -i ∉ dirs N := by
  rw [dir_iff] at *
  have hi : i ≠ 0 := by intro h'; simp [h'] at h
  rw [Fin.val_neg, if_neg hi]
  omega

theorem dir_moved {i : Fin N} (h : i ∈ dirs N) : i ∉ ends N := by
  intro he
  exact dir_ne h ((fixed_iff.mp he).symm ▸ h : -i ∈ dirs N)

theorem casesDir (i : Fin N) : i ∈ ends N ∨ i ∈ dirs N ∨ -i ∈ dirs N := by
  rw [fixed_val, dir_iff, dir_iff, Fin.val_neg]
  by_cases h : i = 0
  · exact Or.inl (Or.inl h)
  · rw [if_neg h]
    have hi : i.val ≠ 0 := fun he => h (Fin.ext he)
    omega

def flipSet (U : Finset (Fin N)) := U.image Neg.neg

omit [NeZero N] in
theorem mem_flip {i : Fin N} {U : Finset (Fin N)} : i ∈ flipSet U ↔ -i ∈ U := by
  rw [flipSet, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · exact fun h => ⟨-i,h,neg_neg i⟩

omit [NeZero N] in
theorem card_flip (U : Finset (Fin N)) : (flipSet U).card = U.card :=
  card_image_of_injective _ neg_injective

theorem dir_antidisj (h : Finset (Fin N)) {P Q : Finset (Fin N)}
    (hh : h ⊆ ends N) (hp : P ⊆ dirs N) (hq : Q ⊆ dirs N) :
    Disjoint h (P ∪ flipSet Q) ∧ Disjoint P (flipSet Q) := by
  constructor
  · refine disjoint_left.mpr fun i hi hm => ?_
    rcases mem_union.mp hm with hl | hr
    · exact dir_moved (hp hl) (hh hi)
    · have he := hq (mem_flip.mp hr)
      rw [fixed_iff.mp (hh hi)] at he
      exact dir_moved he (hh hi)
  · exact disjoint_left.mpr fun _ hi hm => dir_ne (hp hi) (hq (mem_flip.mp hm))

theorem all_parts : (univ : Finset (Fin N)) = ends N ∪ (dirs N ∪ flipSet (dirs N)) := by
  ext i
  simp only [mem_univ, mem_union, mem_flip, true_iff]
  exact casesDir i

theorem ends_card : (ends N).card + 2 * (dirs N).card = N := by
  have h := dir_antidisj (ends N) (Subset.refl _) (Subset.refl _) (Subset.refl _)
  have hn := card_fin N
  rw [all_parts, card_union_of_disjoint h.1, card_union_of_disjoint h.2, card_flip] at hn
  omega

theorem ends_le_two : (ends N).card ≤ 2 := by
  have h := ends_card (N := N)
  have hsub : ends N ⊆ {0, (⟨N/2, by have := NeZero.pos N; omega⟩ : Fin N)} := by
    intro i hi
    rcases fixed_val.mp hi with rfl|he
    · simp
    · rw [mem_insert, mem_singleton]
      exact Or.inr (Fin.ext (by simp; omega))
  exact (card_le_card hsub).trans (card_le_two)

theorem ends_pos : 1 ≤ (ends N).card :=
  card_pos.mpr ⟨0, fixed_val.mpr (Or.inl rfl)⟩

def zeros (T : Finset (Fin N)) := (dirs N).filter fun i => i ∉ T ∧ -i ∉ T
def twos (T : Finset (Fin N)) := (dirs N).filter fun i => i ∈ T ∧ -i ∈ T
def center (T : Finset (Fin N)) := ends N ∩ T

omit [NeZero N] in
theorem zeros_sub (T : Finset (Fin N)) : zeros T ⊆ dirs N := filter_subset _ _
omit [NeZero N] in
theorem twos_sub (T : Finset (Fin N)) : twos T ⊆ dirs N \ zeros T := by
  intro i hi
  simp only [twos, mem_filter] at hi
  simp [zeros, hi]

theorem support_size (T : Finset (Fin N)) :
    T.card = (center T).card + ((dirs N).card - (zeros T).card) + (twos T).card := by
  let P := dirs N ∩ T
  let Q := dirs N ∩ flipSet T
  have hp : P ⊆ dirs N := inter_subset_left
  have hq : Q ⊆ dirs N := inter_subset_left
  have h := dir_antidisj (center T) inter_subset_left hp hq
  have he : T = center T ∪ (P ∪ flipSet Q) := by
    ext i
    have hx := casesDir i
    simp only [P, Q, center, mem_union, mem_inter, mem_flip, neg_neg]
    tauto
  have h1 : P ∪ Q = dirs N \ zeros T := by
    ext i
    simp only [P,Q,mem_union,mem_inter,mem_flip,mem_sdiff,zeros,mem_filter]
    tauto
  have h2 : P ∩ Q = twos T := by
    ext i
    simp only [P,Q,mem_inter,mem_flip,twos,mem_filter]
    tauto
  have h3 := card_union_add_card_inter P Q
  rw [h1, h2, card_sdiff_of_subset (zeros_sub _)] at h3
  conv_lhs => rw [he, card_union_of_disjoint h.1, card_union_of_disjoint h.2, card_flip]
  omega

end Crystal
end
end

section
noncomputable section
open Finset
namespace Crystal
variable {N : ℕ} [NeZero N]
variable {T H B A U : Finset (Fin N)}

def free (B A : Finset (Fin N)) := (dirs N \ B) \ A
def part (H B A U : Finset (Fin N)) : Finset (Fin N) :=
  H ∪ ((A ∪ U) ∪ flipSet (A ∪ (free B A \ U)))

omit [NeZero N] in
theorem free_sub : free B A ⊆ dirs N :=
  Subset.trans sdiff_subset sdiff_subset

theorem mem_part (hH : H ⊆ ends N) (hA : A ⊆ dirs N \ B)
    (hU : U ⊆ free B A) (i : Fin N) :
    (i ∈ ends N → (i ∈ part H B A U ↔ i ∈ H)) ∧
    (i ∈ dirs N → (i ∈ part H B A U ↔ i ∈ A ∨ i ∈ U) ∧
      (-i ∈ part H B A U ↔ i ∈ A ∨ (i ∈ free B A ∧ i ∉ U))) := by
  have ha : A ⊆ dirs N := Subset.trans hA sdiff_subset
  have hu : U ⊆ dirs N := Subset.trans hU free_sub
  have hp := union_subset ha hu
  have hq : A ∪ (free B A \ U) ⊆ dirs N :=
    union_subset ha (Subset.trans sdiff_subset free_sub)
  constructor
  · intro hi
    have hni : i ∉ (A ∪ U) ∪ flipSet (A ∪ (free B A \ U)) :=
      disjoint_left.mp (dir_antidisj _ (Subset.refl (ends N)) hp hq).1 hi
    rw [part, mem_union]
    tauto
  · intro hi
    have hn : i ∉ H := fun hx => dir_moved hi (hH hx)
    have hn' : -i ∉ H := by
      intro hx
      have he := fixed_iff.mp (hH hx)
      rw [neg_neg] at he
      exact dir_ne hi (he ▸ hi)
    have hnot : -i ∉ A ∪ U := fun hx => dir_ne hi (hp hx)
    have hnot' : -i ∉ A ∪ (free B A \ U) := fun hx => dir_ne hi (hq hx)
    constructor
    · rw [part, mem_union, mem_union, mem_flip]
      simp only [hn, hnot', false_or, or_false, mem_union]
    · rw [part, mem_union, mem_union, mem_flip, neg_neg]
      simp only [hn',hnot,false_or,mem_union,mem_sdiff]

def side (T : Finset (Fin N)) := (dirs N).filter fun i => i ∈ T ∧ -i ∉ T

theorem read_part (hH : H ⊆ ends N) (hB : B ⊆ dirs N) (hA : A ⊆ dirs N \ B)
    (hU : U ⊆ free B A) :
    center (part H B A U) = H ∧ zeros (part H B A U) = B ∧
    twos (part H B A U) = A ∧ side (part H B A U) = U := by
  have hx := mem_part hH hA hU
  constructor
  · ext i
    rw [center, mem_inter]
    exact ⟨fun h => ((hx i).1 h.1).mp h.2, fun h => ⟨hH h, ((hx i).1 (hH h)).mpr h⟩⟩
  have helper (i : Fin N) (hi : i ∈ dirs N) :
      (i ∉ part H B A U ∧ -i ∉ part H B A U ↔ i ∈ B) ∧
      (i ∈ part H B A U ∧ -i ∈ part H B A U ↔ i ∈ A) ∧
      (i ∈ part H B A U ∧ -i ∉ part H B A U ↔ i ∈ U) := by
    have ha : i ∈ A → i ∈ dirs N \ B := fun h => hA h
    have hu : i ∈ U → i ∈ free B A := fun h => hU h
    obtain ⟨p,q⟩ := (hx i).2 hi
    simp only [p,q,free,mem_sdiff, hi,true_and] at ha hu ⊢
    tauto
  refine ⟨?_,?_,?_⟩
  · ext i
    rw [zeros, mem_filter]
    exact ⟨fun h => (helper i h.1).1.mp h.2, fun h => ⟨hB h, (helper i (hB h)).1.mpr h⟩⟩
  · ext i
    rw [twos, mem_filter]
    have hf : i ∈ A → i ∈ dirs N := fun h => (mem_sdiff.mp (hA h)).1
    exact ⟨fun h => (helper i h.1).2.1.mp h.2, fun h => ⟨hf h,(helper i (hf h)).2.1.mpr h⟩⟩
  · ext i
    rw [side, mem_filter]
    have hf : i ∈ U → i ∈ dirs N := fun h => free_sub (hU h)
    exact ⟨fun h => (helper i h.1).2.2.mp h.2, fun h => ⟨hf h,(helper i (hf h)).2.2.mpr h⟩⟩

omit [NeZero N] in
theorem side_sub (T : Finset (Fin N)) : side T ⊆ free (zeros T) (twos T) := by
  intro i hi
  rcases mem_filter.mp hi with ⟨hi,hp,hq⟩
  simp [free, mem_sdiff, zeros, twos, hi,hp,hq]

theorem recover (T : Finset (Fin N)) : part (center T) (zeros T) (twos T) (side T) = T := by
  have hm := mem_part (show center T ⊆ ends N from inter_subset_left) (twos_sub T) (side_sub T)
  ext i
  rcases casesDir i with h | h | h
  · rw [(hm i).1 h, center, mem_inter, and_iff_right h]
  · rw [((hm i).2 h).1]
    simp only [twos,side,mem_filter,h,true_and]
    tauto
  · have h' := ((hm (-i)).2 h).2
    rw [neg_neg] at h'
    rw [h']
    simp only [free, zeros, twos,side,mem_filter,h,true_and,mem_sdiff,neg_neg]
    tauto

theorem pattern_count (hH : H ⊆ ends N) (hB : B ⊆ dirs N) (hA : A ⊆ dirs N \ B) :
    ((univ : Finset (Finset (Fin N))).filter
      (fun T => center T = H ∧ zeros T = B ∧ twos T = A)).card =
    2^((dirs N).card - B.card - A.card) := by
  have hc : (free B A).powerset.card = 2^((dirs N).card - B.card - A.card) := by
    rw [card_powerset, free, card_sdiff_of_subset hA, card_sdiff_of_subset hB]
  rw [← hc]
  symm
  apply card_bij (fun U _ => part H B A U)
  · intro U hU
    obtain ⟨h1,h2,h3,_⟩ := read_part hH hB hA (mem_powerset.mp hU)
    exact mem_filter.mpr ⟨mem_univ _,h1,h2,h3⟩
  · intro U hU V hV he
    rw [← (read_part hH hB hA (mem_powerset.mp hU)).2.2.2, he,
        (read_part hH hB hA (mem_powerset.mp hV)).2.2.2]
  · intro T ht
    obtain ⟨_, rfl,rfl,rfl⟩ := mem_filter.mp ht
    exact ⟨side T, mem_powerset.mpr (side_sub T), recover T⟩
end Crystal
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal

/-- Count a relation from both sides, allowing a common denominator on the left. -/
theorem countByFibers {α β : Type} (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) (l r w : ℕ)
    (hl : ∀ x ∈ X, l ≤ w * (Y.filter (R x)).card)
    (hr : ∀ y ∈ Y, (X.filter (fun x => R x y)).card ≤ r) :
    l * X.card ≤ w * (r * Y.card) := by
  have he : ∑ x ∈ X, (Y.filter (R x)).card =
      ∑ y ∈ Y, (X.filter fun x => R x y).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact Finset.sum_comm
  calc
    l * X.card = ∑ _x ∈ X, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ X, w * (Y.filter (R x)).card := sum_le_sum hl
    _ = w * ∑ y ∈ Y, (X.filter fun x => R x y).card := by
      rw [← Finset.mul_sum, he]
    _ ≤ w * ∑ _y ∈ Y, r := Nat.mul_le_mul_left _ (sum_le_sum hr)
    _ = w * (r * Y.card) := by simp [Nat.mul_comm]

/-- Binomial double counting identity, with the number of deleted vertices explicit. -/
theorem countChooseShift {n a r : ℕ} (ha : a ≤ n) (hr : r ≤ a) :
    n.choose (a-r) * (n-a+r).choose r = n.choose a * a.choose r := by
  have h := Nat.choose_mul (n := n) (k := a) (s := a-r) (Nat.sub_le _ _)
  rw [Nat.choose_symm hr, show a - (a-r) = r by omega,
    show n - (a-r) = n-a+r by omega] at h
  exact h.symm
private def countDropped {N : ℕ} (mark : Finset (Fin N) → Fin N → Prop) (A B : Finset (Fin N)) : Prop :=
  ∃ i ∈ A, A.erase i = B ∧ mark B i

theorem exchange {N a L : ℕ} (D : Finset (Fin N)) (bad : Finset (Fin N) → Prop) [DecidablePred bad]
    (mark : Finset (Fin N) → Fin N → Prop)
    (ha : a ≤ D.card) (pos : 0 < a)
    (del : ∀ A ⊆ D, A.card = a → bad A → L ≤ (A.filter fun i => mark (A.erase i) i).card)
    (ext : ∀ B ⊆ D, B.card = a-1 → ((D \ B).filter (mark B)).card ≤ 4) :
    L * (D.card-a+1) * ((D.powersetCard a).filter bad).card ≤ 4 * a * (D.card.choose a) := by
  have hb : L * ((D.powersetCard a).filter bad).card ≤ 1 * (4 * (D.powersetCard (a-1)).card) := by
    refine countByFibers _ _ (countDropped mark) _ _ _ ?_ ?_
    · intro A hA
      obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
      rw [one_mul]
      refine (del A hSub hCard (mem_filter.mp hA).2).trans ?_
      refine card_le_card_of_injOn (fun i => A.erase i) ?_ ?_
      · intro i hi
        obtain ⟨hiA, him⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨(erase_subset i A).trans hSub, (card_erase_of_mem hiA).trans (by rw [hCard])⟩,
          i, hiA, rfl, him⟩
      · intro i hi j _ hij
        by_contra hne
        have hd : i ∈ A.erase j := mem_erase.mpr ⟨hne, (mem_filter.mp hi).1⟩
        change A.erase i = A.erase j at hij
        rw [← hij] at hd
        exact notMem_erase i A hd
    · intro B hB
      obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hB
      refine le_trans ?_ (ext B hSub hCard)
      refine le_trans ?_ (card_image_le (f := fun i => insert i B))
      refine card_le_card ?_
      intro A hA
      obtain ⟨hA',i,hi,he,hm⟩ := mem_filter.mp hA
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, hm⟩, ?_⟩
      · exact (mem_powersetCard.mp (mem_filter.mp hA').1).1 hi
      · rw [← he]
        exact notMem_erase i A
      · rw [← he, insert_erase hi]
  rw [one_mul, card_powersetCard] at hb
  have he := countChooseShift ha (show 1 ≤ a from pos)
  rw [Nat.choose_one_right, Nat.choose_one_right] at he
  calc
    _ = L * ((D.powersetCard a).filter bad).card * (D.card-a+1) := by ring
    _ ≤ 4 * D.card.choose (a-1) * (D.card-a+1) := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [Nat.mul_assoc, he]; ring

end Crystal
end
end

section
noncomputable section
open Finset
namespace Crystal

/-- Number of supports in a stratum with m empty, a doubled, n-m-a single pairs
and fixed membership on the self-inverse positions. -/
def mass (n m a : ℕ) := n.choose m * (n-m).choose a * 2^(n-m-a)

theorem mass_step {n m a : ℕ} (h : m+a+2 ≤ n) :
    4*(a+1)*(m+1)*mass n (m+1) (a+1) = (n-m-a)*(n-m-a-1)*mass n m a := by
  have h1 := Nat.choose_succ_right_eq n m
  have h2 := Nat.choose_succ_right_eq (n-(m+1)) a
  have h3 := Nat.choose_mul_succ_eq (n-(m+1)) a
  rw [show n-(m+1)+1=n-m by omega] at h3
  have h4 : n-(m+1)-a = n-m-a-1 := by omega
  have hp : (2:ℕ)^(n-m-a) = 2^(n-(m+1)-(a+1))*4 := by
    conv_lhs => rw [show n-m-a = n-(m+1)-(a+1)+2 by omega,pow_add]
    rfl
  unfold mass
  rw [hp]
  calc
    _ = (n.choose (m+1)*(m+1))*((n-(m+1)).choose (a+1)*(a+1))*
        2^(n-(m+1)-(a+1))*4 := by ring
    _ = n.choose m * ((n-(m+1)).choose a*(n-m)) *
        (n-m-a-1) * 2^(n-(m+1)-(a+1))*4 := by rw [h1,h2,h4]; ring
    _ = _ := by rw [h3]; ring

/-- Compare a stratum with its neighbours. The two exceptional tails cost
at most a 1/k fraction each by a double-to-singles switch. -/
theorem regime {n m a c k N : ℕ} (hk : 8 ≤ k) (hn : 400*k ≤ N)
    (hn' : N ≤ 2*n+2) (hnm : n = m+a+c) (ha : 0 < a) (ham : a ≤ m+1) :
    (0 < m ∧ k*(c+1)*(c+2) ≤ 4*a*m) ∨
    (2 ≤ c ∧ 4*k*(a+1)*(m+1) ≤ c*(c-1)) ∨
    (8 ≤ m ∧ n ≤ (32*k)*m ∧ N ≤ (32*k)*(n-m)^2 ∧
       4*(32*k)*a ≤ (8*(32*k)*k)*(c+1)) := by
  by_cases h : k*(c+1)*(c+2) ≤ 4*a*m
  · left
    refine ⟨?_,h⟩
    by_contra! he
    rw [show m = 0 by omega, mul_zero] at h
    exact (Nat.not_lt.mpr h) (by positivity)
  right
  by_cases g : 4*k*(a+1)*(m+1) ≤ c*(c-1)
  · left
    refine ⟨?_,g⟩
    by_contra! he
    rw [show c-1 = 0 by omega, mul_zero] at g
    exact (Nat.not_lt.mpr g) (by positivity)
  right
  have hc : c ≤ 8*k*(m+1)+1 := by
    by_contra! hb
    have j : 4*k*(a+1) ≤ 8*k*(m+1) := by
      nlinarith [Nat.mul_le_mul_left k ham]
    have t : m+1 ≤ c := by nlinarith
    exact g (by simpa [mul_comm] using Nat.mul_le_mul (show 4*k*(a+1) ≤ c-1 by omega) t)
  have hm : 8 ≤ m := by
    by_contra! hm
    have hcm : 8*k*(m+1) ≤ 8*k*8 := Nat.mul_le_mul_left _ (by omega)
    omega
  have ha2 : a ≤ 2*k*(c+1) := by
    by_contra! ha'
    have ht : k*(c+1)*(c+2) ≤ a*a := Nat.mul_le_mul (by nlinarith) (by nlinarith)
    have ht' := Nat.mul_le_mul_left a (show a ≤ 4*m by omega)
    linarith only [ht,ht',h]
  have hmn : m ≤ k*(n-m)^2 * 2 := by
    have f : k*(c+1)*(c+2) ≤ k*(n-m)*(2*(n-m)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have f' := Nat.mul_le_mul_right m (show 1 ≤ 4*a by omega)
    linarith only [f,f',h]
  refine ⟨hm,?_,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left (8*k) (show m+1 ≤ 2*m by omega)]
  · have hf : n-m ≤ k*(n-m)^2 := by
      have hu : 1 ≤ n-m := by omega
      nlinarith [Nat.mul_le_mul_right ((n-m)^2) (show 1 ≤ k by omega)]
    rw [mul_assoc]
    omega
  · rw [mul_assoc (8*(32*k))]
    calc
      _ ≤ 4*(32*k)*(2*k*(c+1)) := Nat.mul_le_mul_left _ ha2
      _ = _ := by ring
end Crystal
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal

def coreBad {N m : ℕ} (core : Fin (m+5) → Finset (Fin N) → Prop) (B : Finset (Fin N)) : Prop :=
  ∃ i C, C ⊆ B ∧ core i C

private def countCoreWitness {N m : ℕ}
    (core : Fin (m+5) → Finset (Fin N) → Prop)
    (B : Finset (Fin N)) (w : Fin (m+5) × Finset (Fin N)) : Prop :=
  w.2 ⊆ B ∧ ∃ C, core w.1 C ∧ C ⊆ B ∧ B ⊆ w.2 ∪ C

private theorem countCoreScale {m s : ℕ} (hm : 8 ≤ m) (hs : m+4 ≤ 3*s) :
    m.choose 4 ≤ 4096 * s.choose 4 := by
  apply Nat.le_of_mul_le_mul_left (c := Nat.factorial 4) _ (Nat.factorial_pos _)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ m ^ 4 := Nat.descFactorial_le_pow ..
    _ ≤ (8 * (s + 1 - 4)) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = 4096 * (s + 1 - 4) ^ 4 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

private theorem countCoreFinite {N m : ℕ} (D : Finset (Fin N)) (hm : 8 ≤ m)
    (core : Fin (m+5) → Finset (Fin N) → Prop)
    (size : ∀ {i C}, core i C → m+4 ≤ 3*C.card)
    (uni : ∀ {i C E}, core i C → core i E → (C ∪ E).card ≤ m+4 → C=E) :
    m.choose 4 * ((D.powersetCard m).filter (coreBad core)).card ≤
      4096 * ((m+5) * D.card.choose (m-4)) := by
  let W := (univ : Finset (Fin (m+5))) ×ˢ D.powersetCard (m-4)
  have hw : 1 * W.card = (m+5) * D.card.choose (m-4) := by
    simp [W, card_product, card_powersetCard]
  rw [← hw]
  refine countByFibers _ W (countCoreWitness core) _ _ _ ?_ ?_
  · intro B hB
    obtain ⟨hB0, i, C, hCB, hC⟩ := mem_filter.mp hB
    obtain ⟨hBD, hBm⟩ := mem_powersetCard.mp hB0
    refine (countCoreScale hm (size hC)).trans (Nat.mul_le_mul_left _ ?_)
    rw [← card_powersetCard]
    refine card_le_card_of_injOn (fun T => (i, B \ T)) ?_ ?_
    · intro T hT
      obtain ⟨hTC, hT4⟩ := mem_powersetCard.mp hT
      have hTB := hTC.trans hCB
      apply mem_filter.mpr
      constructor
      · exact mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr
          ⟨sdiff_subset.trans hBD, by rw [card_sdiff_of_subset hTB, hBm, hT4]⟩⟩
      · refine ⟨sdiff_subset, C, hC, hCB, ?_⟩
        exact (sdiff_union_of_subset hTB).symm.subset.trans (union_subset_union (Subset.refl _) hTC)
    · intro T hT U hU h
      have he : B \ T = B \ U := congrArg Prod.snd h
      have ht := (mem_powersetCard.mp hT).1.trans hCB
      have hu := (mem_powersetCard.mp hU).1.trans hCB
      exact (Finset.sdiff_sdiff_eq_self ht).symm.trans
        ((congrArg (fun Z => B \ Z) he).trans (Finset.sdiff_sdiff_eq_self hu))
  · rintro ⟨i,F⟩ hwF
    obtain ⟨_, hFm⟩ := mem_powersetCard.mp (mem_product.mp hwF).2
    change F.card = m - 4 at hFm
    apply card_le_one.mpr
    intro B hB B' hB'
    obtain ⟨hb, hf, C, hc, hu, hv⟩ := mem_filter.mp hB
    obtain ⟨hb', hf', C', hc', hu', hv'⟩ := mem_filter.mp hB'
    have hbm := (mem_powersetCard.mp (mem_filter.mp hb).1).2
    have hbm' := (mem_powersetCard.mp (mem_filter.mp hb').1).2
    have he : C = C' := by
      apply uni hc hc'
      have hsub : F ⊆ B ∩ B' := subset_inter hf hf'
      have h₀ := card_le_card hsub
      have h₁ := card_union_add_card_inter B B'
      have h₂ := card_le_card (union_subset_union hu hu')
      omega
    subst C'
    exact Subset.antisymm (hv.trans (union_subset hf' hu')) (hv'.trans (union_subset hf hu))

private theorem countCoreThreshold {k N m d : ℕ} (hN : 1 + 196608 * k^3 ≤ N)
    (hm : 8 ≤ m) (hmN : m ≤ N) (hd : N ≤ k * d^2) :
    k * (4096 * (m+5)) ≤ (d+4).choose 4 := by
  have hk : 0 < k := by
    by_contra h
    rw [show k = 0 by omega, zero_mul] at hd
    omega
  apply Nat.le_of_mul_le_mul_left (c := Nat.factorial 4) _ (Nat.factorial_pos _)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial (d+4) 4)
  refine le_trans ?_ (Nat.pow_le_pow_left (show d ≤ d+4+1-4 by omega) _)
  apply Nat.le_of_mul_le_mul_left (c := k^2) _ (pow_pos hk _)
  change k^2 * (24 * (k * (4096 * (m+5)))) ≤ _
  calc
    _ = (m+5) * (98304*k^3) := by ring
    _ ≤ (2*N) * (98304*k^3) := Nat.mul_le_mul_right _ (by omega)
    _ = N * (196608*k^3) := by ring
    _ ≤ N * N := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (k*d^2) * (k*d^2) := Nat.mul_le_mul hd hd
    _ = _ := by ring

/-- Four independent deletions absorb the union bound over the m+5 functionals. -/
theorem coreBound (k : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ [NeZero N] (m : ℕ),
    m ≤ (dirs N).card → (dirs N).card ≤ k*m → 8 ≤ m → N ≤ k*((dirs N).card-m)^2 →
    ∀ (core : Fin (m+5) → Finset (Fin N) → Prop),
    (∀ {i C}, core i C → m+4 ≤ 3*C.card) →
    (∀ {i C D}, core i C → core i D → (C ∪ D).card ≤ m+4 → C=D) →
    k * (((dirs N).powersetCard m).filter (coreBad core)).card ≤ ((dirs N).powersetCard m).card := by
  refine ⟨1 + 196608 * k^3, ?_⟩
  intro N hN _ m hmD _ hm hd core size uni
  have hmN := hmD.trans ((card_le_univ (dirs N)).trans_eq (Fintype.card_fin N))
  have scale := countCoreThreshold hN hm hmN hd
  have hb := countCoreFinite (dirs N) hm core size uni
  have hm4 : 4 ≤ m := by omega
  apply Nat.le_of_mul_le_mul_left (c := m.choose 4) _ (Nat.choose_pos hm4)
  rw [card_powersetCard m (dirs N)]
  calc
    _ = k * (m.choose 4 * (((dirs N).powersetCard m).filter (coreBad core)).card) := by ring
    _ ≤ k * (4096 * ((m+5) * (dirs N).card.choose (m-4))) := Nat.mul_le_mul_left _ hb
    _ = (dirs N).card.choose (m-4) * (k * (4096 * (m+5))) := by ring
    _ ≤ (dirs N).card.choose (m-4) * ((dirs N).card-m+4).choose 4 :=
      Nat.mul_le_mul_left _ scale
    _ = _ := by rw [countChooseShift hmD hm4, Nat.mul_comm]

end Crystal
end
end

section
noncomputable section
open Finset
namespace Crystal

def Good {N : ℕ} [NeZero N] (B R A : Finset (Fin N)) : Prop :=
  ∃ y : Fin N → ℝ, (∀ j, y (-j) = -y j) ∧ (∀ j ∈ B, y j = 0) ∧
    LinearIndependent ℝ (fun j : ↥A => fun b : ↥R => y (b.val+j.val) - y (b.val-j.val))

end Crystal
end
end

section
noncomputable section
open Finset Module
open scoped Classical
namespace Crystal
variable {N : ℕ} [NeZero N]

private def colMark {R : Finset (Fin N)} (w : Fin N → ↥R → ℝ)
    (T : Finset (Fin N)) (j : Fin N) : Prop :=
  w j ∈ Submodule.span ℝ (w '' (T : Set (Fin N)))

omit [NeZero N] in
private theorem countExtensions {K : ℕ} {R D T : Finset (Fin N)}
    (hK : K ≤ R.card + 4) (hT : T ⊆ D) (hTR : T.card < R.card)
    (hD : D ⊆ dirs N)
    (A : (Fin K → ℝ) →ₗ[ℝ] (↥R → ℝ)) (v : Fin N → Fin K → ℝ)
    (hsur : Function.Surjective A)
    (hind : ∀ S ⊆ dirs N, S.card ≤ K →
      LinearIndependent ℝ (fun j : ↥S => v j.val)) :
    (((D \ T).filter (colMark (fun i => A (v i)) T))).card ≤ 4 := by
  let P := Submodule.span ℝ (v '' (T : Set (Fin N)))
  let Q := P ⊔ A.ker
  have hkernel := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_pi,
    Fintype.card_coe, finrank_pi, Fintype.card_fin] at hkernel
  have hP : finrank ℝ P ≤ T.card := by
    have h₁ := finrank_span_finset_le_card (R := ℝ) (T.image v)
    have h₂ := h₁.trans card_image_le
    rw [coe_image] at h₂
    exact h₂
  have hQ : finrank ℝ Q ≤ T.card + finrank ℝ A.ker := by
    have h := P.finrank_sup_add_finrank_inf_eq A.ker
    dsimp [Q]
    omega
  let M := (D \ T).filter (colMark (fun i => A (v i)) T)
  have hdj : Disjoint T M := by
    exact disjoint_left.mpr fun _ hi hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 hi
  have hm : M ⊆ D := (filter_subset _ _).trans sdiff_subset
  have hAll : (T ∪ M).card ≤ finrank ℝ Q := by
    by_contra h
    obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (show finrank ℝ Q + 1 ≤ (T ∪ M).card by omega)
    have hi := hind S (hS.trans ((union_subset hT hm).trans hD)) (by omega)
    have hsub : Submodule.span ℝ (Set.range fun j : ↥S => v j.val) ≤ Q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rcases mem_union.mp (hS j.property) with hTj | hMj
      · exact (show P ≤ Q from le_sup_left) (Submodule.subset_span ⟨j.val,hTj,rfl⟩)
      · have hz := (mem_filter.mp hMj).2
        change v j.val ∈ P ⊔ A.ker
        rw [← Submodule.comap_map_eq, Submodule.mem_comap]
        dsimp [P]
        rw [Submodule.map_span, Set.image_image]
        exact hz
    have hr := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hi, Fintype.card_coe] at hr
    omega
  rw [card_union_of_disjoint hdj] at hAll
  change M.card ≤ 4
  omega

omit [NeZero N] in
private theorem mark_coeff {R S : Finset (Fin N)}
    (w : Fin N → ↥R → ℝ) (g : ↥S → ℝ)
    (hg : ∑ i : ↥S, g i • w i.val = 0)
    {j : ↥S} (hj : g j ≠ 0) : colMark w (S.erase j.val) j.val := by
  let P := Submodule.span ℝ (w '' ((S.erase j.val : Finset (Fin N)) : Set (Fin N)))
  change w j.val ∈ P
  apply (P.smul_mem_iff hj).mp
  have hsum := sum_erase_add univ (fun i : ↥S => g i • w i.val) (mem_univ j)
  rw [hg] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum]
  apply P.neg_mem
  refine P.sum_mem ?_
  intro i hi
  have hne : i.val ≠ j.val := fun he => (mem_erase.mp hi).1 (Subtype.ext he)
  exact P.smul_mem (g i) (Submodule.subset_span ⟨i.val, mem_erase.mpr ⟨hne, i.property⟩,rfl⟩)

private theorem countDeletions {B R S : Finset (Fin N)} {L : ℕ}
    (hBR : B ⊆ R) (hp : PivotFree B L) (hS : S ⊆ dirs N \ B)
    (y : Fin N → ℝ) (hy : ∀ j, y (-j) = -y j) (hyB : ∀ j ∈ B, y j = 0)
    (hyD : ∀ j ∈ dirs N \ B, y j ≠ 0)
    (w : Fin N → ↥R → ℝ) (hw : ∀ j b, w j b = y (b.val+j) - y (b.val-j))
    (hbad : ¬ Good B R S) :
    L ≤ (S.filter fun i => colMark w (S.erase i) i).card := by
  let C := S.filter fun i => colMark w (S.erase i) i
  by_contra h
  have hCL : C.card ≤ L := Nat.le_of_lt (Nat.lt_of_not_ge h)
  have hCS : C ⊆ S := filter_subset _ _
  have hn : ¬ LinearIndependent ℝ (fun j : ↥S => w j.val) := by
    intro hi
    apply hbad
    refine ⟨y,hy,hyB,?_⟩
    have he : (fun j : ↥S => fun b : ↥R => y (b.val+j.val) - y (b.val-j.val)) =
        (fun j : ↥S => w j.val) := by
      funext j b
      exact (hw _ _).symm
    rw [he]
    exact hi
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  have marked : ∀ i : ↥S, g i ≠ 0 → i.val ∈ C :=
    fun i hi => mem_filter.mpr ⟨i.property, mark_coeff w g hg hi⟩
  obtain ⟨b,hb,h₁,h₂,h₃⟩ :=
    hp C (hCS.trans (hS.trans sdiff_subset)) hCL j.val (marked j hj)
  let r : ↥R := ⟨b,hBR hb⟩
  have hz : ∀ t, t ∈ B ∨ -t ∈ B → y t = 0 := by
    rintro t (ht | ht)
    · exact hyB _ ht
    · simpa [hy t] using hyB _ ht
  have hyj : y (b+j.val) ≠ 0 := by
    rcases h₂ with ht | ht
    · exact hyD _ ht
    · intro he; exact hyD _ ht (by rw [hy, he, neg_zero])
  have hrow : ∑ i : ↥S, g i * w i.val r = 0 := by
    have hgr := congrFun hg r
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hgr
  rw [sum_eq_single j] at hrow
  · apply mul_ne_zero hj _ hrow
    rw [hw]
    change y (b+j.val) - y (b-j.val) ≠ 0
    rwa [hz _ h₁, sub_zero]
  · intro i _ hij
    by_cases hg₀ : g i = 0
    · rw [hg₀, zero_mul]
    obtain ⟨hm,hp'⟩ := h₃ i.val (marked i hg₀) (fun he => hij (Subtype.ext he))
    rw [hw]
    change g i * (y (b+i.val) - y (b-i.val)) = 0
    rw [hz _ hm,hz _ hp',sub_zero,mul_zero]
  · intro hj'
    exact (hj' (mem_univ _)).elim
theorem linearBound {B R : Finset (Fin N)} {a L : ℕ}
    (_hB : B ⊆ dirs N) (hBR : B ⊆ R)
    (ha : a ≤ R.card) (haD : a ≤ (dirs N \ B).card) (hp : PivotFree B L)
    (hspec :
    ∃ y : Fin N → ℝ, (∀ j, y (-j) = -y j) ∧ (∀ j ∈ B, y j = 0) ∧
      (∀ j ∈ dirs N \ B, y j ≠ 0) ∧
      ∃ (A : (Fin (B.card+4) → ℝ) →ₗ[ℝ] (↥R → ℝ)) (v : Fin N → Fin (B.card+4) → ℝ),
        Function.Surjective A ∧
        (∀ j b, A (v j) b = y (b.val+j) - y (b.val-j)) ∧
        (∀ S : Finset (Fin N), S ⊆ dirs N → S.card ≤ B.card+4 →
          LinearIndependent ℝ (fun j : ↥S => v j.val))) :
    L * ((dirs N \ B).card-a+1) *
      (((dirs N \ B).powersetCard a).filter fun A => ¬ Good B R A).card ≤
    4 * a * ((dirs N \ B).card.choose a) := by
  obtain ⟨y,hy,hyB,hyD,A,v,hsur,hw,hind⟩ := hspec
  let w := fun j => A (v j)
  by_cases hpos : 0 < a
  · refine exchange (L := L) _ (fun X => ¬ Good B R X) (colMark w) haD hpos ?_ ?_
    · intro S hS _ hbad
      exact countDeletions hBR hp hS y hy hyB hyD w hw hbad
    · intro T hT hTcard
      have hm := card_le_card hBR
      exact countExtensions (by omega) hT (by omega) sdiff_subset A v hsur hind
  · have he : (((dirs N \ B).powersetCard a).filter fun S => ¬ Good B R S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨hS,hn⟩ := mem_filter.mp hS
      have hSc := (mem_powersetCard.mp hS).2
      apply hn
      refine ⟨y,hy,hyB, Fintype.linearIndependent_iff.mpr ?_⟩
      intro _ _ i
      have hzero : S = ∅ := card_eq_zero.mp (by omega)
      have hi : S.Nonempty := ⟨i.val, i.property⟩
      rw [hzero] at hi
      exact (not_nonempty_empty hi).elim
    rw [he, card_empty, mul_zero]
    exact Nat.zero_le _
end Crystal
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal
variable {N : ℕ} [NeZero N] {T H B A : Finset (Fin N)} {m a t : ℕ}

def layer (t : ℕ) (H : Finset (Fin N)) (a : ℕ) : Finset (Finset (Fin N)) :=
  univ.filter fun T => center T = H ∧ T.card = t ∧ (twos T).card = a

def rows (H B : Finset (Fin N)) := B ∪ (ends N \ H)

omit [NeZero N] in
theorem layer_mem : T ∈ layer t H a ↔ center T = H ∧ T.card = t ∧ (twos T).card = a := by
  simp [layer]

theorem layer_zeros (hm : m ≤ (dirs N).card)
    (ht : t = H.card + ((dirs N).card-m) + a) (hT : T ∈ layer t H a) :
    (zeros T).card = m := by
  obtain ⟨h,h1,h2⟩ := layer_mem.mp hT
  have hu := support_size T
  have he := card_le_card (zeros_sub T)
  rw [h] at hu
  omega

theorem layer_split (hm : m ≤ (dirs N).card)
    (ht : t = H.card + ((dirs N).card-m) + a)
    {S : Finset (Finset (Fin N))} (hS : S ⊆ layer t H a) :
    S.card = ∑ B ∈ (dirs N).powersetCard m,
      ∑ A ∈ ((dirs N) \ B).powersetCard a,
        (S.filter fun T => zeros T = B ∧ twos T = A).card := by
  have hz : Set.MapsTo (zeros (N := N)) (↑S) (↑((dirs N).powersetCard m)) := by
    intro T hT
    exact mem_powersetCard.mpr ⟨zeros_sub _, layer_zeros hm ht (hS hT)⟩
  rw [card_eq_sum_card_fiberwise hz]
  apply sum_congr rfl
  intro b _
  have hp : Set.MapsTo (twos (N := N)) (↑(S.filter fun T => zeros T = b))
      (↑((dirs N \ b).powersetCard a)) := by
    intro T hT
    obtain ⟨h1, rfl⟩ := mem_filter.mp hT
    exact mem_powersetCard.mpr ⟨twos_sub _, (layer_mem.mp (hS h1)).2.2⟩
  rw [card_eq_sum_card_fiberwise hp]
  simp only [filter_filter]

theorem layer_exact (hH : H ⊆ ends N) (ht : t = H.card + ((dirs N).card-m) + a)
    (hB : B ∈ (dirs N).powersetCard m)
    (hA : A ∈ (dirs N \ B).powersetCard a) :
    ((layer t H a).filter fun T => zeros T = B ∧ twos T = A).card =
      2^((dirs N).card-m-a) := by
  obtain ⟨hb, rfl⟩ := mem_powersetCard.mp hB
  obtain ⟨ha, rfl⟩ := mem_powersetCard.mp hA
  rw [← pattern_count hH hb ha]
  congr 1
  ext T
  simp only [mem_filter,mem_univ,true_and,layer_mem]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hc,hz,hd⟩
    exact ⟨⟨hc, by rw [support_size, hc, hz, hd, ht], congrArg Finset.card hd⟩,hz,hd⟩

theorem layer_mass (hH : H ⊆ ends N) (hm : m ≤ (dirs N).card)
    (ht : t = H.card + ((dirs N).card-m) + a) :
    (layer t H a).card = mass (dirs N).card m a := by
  rw [layer_split hm ht (Subset.refl _)]
  calc
    _ = ∑ _B ∈ (dirs N).powersetCard m, ((dirs N).card-m).choose a * 2^((dirs N).card-m-a) := by
      refine sum_congr rfl fun B hB => ?_
      have hh := mem_powersetCard.mp hB
      rw [sum_congr rfl (fun A hA => layer_exact hH ht hB hA)]
      simp [card_powersetCard, card_sdiff_of_subset hh.1, hh.2]
    _ = _ := by simp [mass,card_powersetCard,mul_assoc]

/-- Conditional on the empty pairs, the doubled pairs are uniform. -/
theorem layer_fail (hH : H ⊆ ends N) (hm : m ≤ (dirs N).card)
    (ht : t = H.card + ((dirs N).card-m) + a) :
    ((layer t H a).filter fun T => ¬ Good (zeros T) (rows H (zeros T)) (twos T)).card ≤
      (∑ B ∈ (dirs N).powersetCard m,
        (((dirs N \ B).powersetCard a).filter (fun A => ¬ Good B (rows H B) A)).card) *
        2^((dirs N).card-m-a) := by
  rw [layer_split hm ht (filter_subset _ _), sum_mul]
  apply sum_le_sum
  intro B hB
  rw [card_eq_sum_ones,sum_mul,sum_filter]
  apply sum_le_sum
  intro A hA
  split
  · rw [one_mul, ← layer_exact hH ht hB hA]
    apply card_le_card
    exact filter_subset_filter _ (filter_subset _ _)
  · rename_i hh
    rw [show ((layer t H a).filter (fun T => ¬Good (zeros T) (rows H (zeros T)) (twos T)) |>.filter
       (fun T => zeros T = B ∧ twos T = A)) = ∅ from by
        apply eq_empty_of_forall_notMem
        intro T hT
        obtain ⟨h', rfl, rfl⟩ := mem_filter.mp hT
        exact hh (mem_filter.mp h').2, card_empty]

end Crystal
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace Crystal
variable {N : ℕ} [NeZero N] {T H : Finset (Fin N)} {k a t : ℕ}

def missed (T : Finset (Fin N)) : Prop :=
  ¬ Good (zeros T) (rows (center T) (zeros T)) (twos T)

def Regular (N k : ℕ) [NeZero N] : Prop :=
  ∀ (H : Finset (Fin N)), H ⊆ ends N → 0 ∈ H →
    ∀ (m a : ℕ), m ≤ (dirs N).card → a ≤ (dirs N).card-m →
      a+H.card ≤ m+(ends N).card → 8 ≤ m → (dirs N).card ≤ (32*k)*m →
      N ≤ (32*k)*((dirs N).card-m)^2 → 4*(32*k)*a ≤ (8*(32*k)*k)*((dirs N).card-m-a+1) →
      k*(∑ B ∈ (dirs N).powersetCard m,
          (((dirs N \ B).powersetCard a).filter fun A => ¬Good B (rows H B) A).card) ≤
        3*((dirs N).card.choose m * ((dirs N).card-m).choose a)

theorem miss_pos (ht : missed T) : 0 < (twos T).card := by
  by_contra! h
  have he := card_eq_zero.mp (show (twos T).card = 0 by omega)
  apply ht
  rw [he]
  exact ⟨fun _ => 0, by simp, by simp, linearIndependent_empty_type⟩

theorem switch_mass (hk : 8 ≤ k) (hn : 400*k ≤ N) (hreg : Regular N k)
    (hH : H ⊆ ends N) (h0 : 0 ∈ H) (ht : t ≤ N/2+1) (a : ℕ) :
    k * ((layer t H a).filter missed).card ≤
      (layer t H (a-1)).card + 3*(layer t H a).card + (layer t H (a+1)).card := by
  by_cases hne : ((layer t H a).filter missed).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨T,hh⟩ := hne
  obtain ⟨hT,hb⟩ := mem_filter.mp hh
  obtain ⟨htH, hsize, htw⟩ := layer_mem.mp hT
  let n := (dirs N).card
  let m := (zeros T).card
  let c := n-m-a
  have hm : m ≤ n := card_le_card (zeros_sub T)
  have had : a ≤ n-m := by
    have hh := card_le_card (twos_sub T)
    rw [card_sdiff_of_subset (zeros_sub T), htw] at hh
    exact hh
  have htn : t = H.card + (n-m) + a := by
    have hh := support_size T
    rw [htH, hsize, htw] at hh
    exact hh
  have ha : 0 < a := htw ▸ miss_pos hb
  have hn' : (ends N).card + 2*n = N := ends_card
  have hf := ends_pos (N := N)
  have hu := ends_le_two (N := N)
  have hhc : 0 < H.card := card_pos.mpr ⟨0,h0⟩
  have hcap : a+H.card ≤ m+(ends N).card := by omega
  have hsub := Nat.mul_le_mul_left k (card_le_card (filter_subset missed (layer t H a)))
  have he := layer_mass hH hm htn
  rcases regime (m:=m) (a:=a) (c:=c) (n:=n) hk hn (by omega) (by omega) ha (by omega) with h|h|h
  · obtain ⟨hm',hk'⟩ := h
    suffices k*(layer t H a).card ≤ (layer t H (a-1)).card by omega
    have hsize' : t = H.card + (n-(m-1)) + (a-1) := by omega
    rw [he,layer_mass hH (m:=m-1) (by change m-1 ≤ n; omega) hsize']
    have hw := mass_step (n:=n) (m:=m-1) (a:=a-1) (by omega)
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hm',
      show n-(m-1)-(a-1)=c+2 by omega] at hw
    apply Nat.le_of_mul_le_mul_left (c := (c+2)*(c+1)) _ (by positivity)
    calc
      _ = k*(c+1)*(c+2)*mass n m a := by ring
      _ ≤ 4*a*m*mass n m a := Nat.mul_le_mul_right _ hk'
      _ = _ := hw
  · obtain ⟨hc,hk'⟩ := h
    suffices k*(layer t H a).card ≤ (layer t H (a+1)).card by omega
    have hsize' : t = H.card + (n-(m+1)) + (a+1) := by omega
    rw [he,layer_mass hH (m:=m+1) (by change m+1 ≤ n; omega) hsize']
    apply Nat.le_of_mul_le_mul_left (c := 4*(a+1)*(m+1)) _ (by positivity)
    calc
      _ = 4*k*(a+1)*(m+1)*mass n m a := by ring
      _ ≤ c*(c-1)*mass n m a := Nat.mul_le_mul_right _ hk'
      _ = _ := (mass_step (n:=n) (m:=m) (a:=a) (by omega)).symm
  · obtain ⟨hm8, hden, hsq, hratio⟩ := h
    suffices k*((layer t H a).filter missed).card ≤ 3*(layer t H a).card by omega
    have hm' := hreg H hH h0 m a hm had hcap hm8 hden hsq hratio
    have heq : (layer t H a).filter missed =
        (layer t H a).filter (fun T => ¬ Good (zeros T) (rows H (zeros T)) (twos T)) := by
      refine filter_congr fun x hx => ?_
      rw [missed, (layer_mem.mp hx).1]
    rw [heq,he]
    apply (Nat.mul_le_mul_left k (layer_fail hH hm htn)).trans
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hm').trans_eq (by unfold mass; ring)
end Crystal
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal

theorem sum_switch {k n : ℕ} {f g : ℕ → ℕ} (hf : f (n+1) = 0)
    (h : ∀ a, k*g a ≤ f (a-1) + 3*f a + f (a+1)) :
    k * (∑ a ∈ range (n+1), g a) ≤ 6 * ∑ a ∈ range (n+1), f a := by
  rw [mul_sum]
  apply (sum_le_sum (s := range (n+1)) fun a _ => h a).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have he : (∑ a ∈ range (n+1), f (a-1)) = (∑ a ∈ range n, f a) + f 0 := by
    rw [sum_range_succ']
    simp
  have hh := sum_range_succ' f (n+1)
  rw [sum_range_succ f (n+1), hf] at hh
  have hd := sum_range_succ f n
  have hb := sum_range_succ' f n
  omega

variable {N : ℕ} [NeZero N] {k t : ℕ}

def marked (N t : ℕ) [NeZero N] :=
  ((univ : Finset (Fin N)).powersetCard t).filter (fun T => 0 ∈ T)

def hubs (N : ℕ) [NeZero N] := (ends N).powerset.filter (fun H => 0 ∈ H)

theorem split_marked (N t : ℕ) [NeZero N] (p : Finset (Fin N) → Prop) :
    ((marked N t).filter p).card =
    ∑ H ∈ hubs N, ∑ a ∈ range (N+1), ((layer t H a).filter p).card := by
  have hh : Set.MapsTo (center (N:=N)) (↑((marked N t).filter p)) (↑(hubs N)) := by
    intro T ht
    obtain ⟨ht,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
      mem_inter.mpr ⟨fixed_val.mpr (Or.inl rfl), (mem_filter.mp ht).2⟩⟩
  rw [card_eq_sum_card_fiberwise hh]
  refine sum_congr rfl fun H hH => ?_
  have hd : Set.MapsTo (fun T : Finset (Fin N) => (twos T).card)
      (↑(((marked N t).filter p).filter (fun T => center T = H))) (↑(range (N+1))) := by
    intro T _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using (card_le_univ (twos T))))
  rw [card_eq_sum_card_fiberwise hd]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext T
  have h0 : center T = H → 0 ∈ T := by
    intro he
    have hu := (mem_filter.mp hH).2
    rw [← he] at hu
    exact (mem_inter.mp hu).2
  simp only [marked,mem_filter,mem_powersetCard,subset_univ,true_and,layer_mem]
  tauto

theorem marked_bound (hk : 8 ≤ k) (hn : 400*k ≤ N) (hreg : Regular N k)
    (ht : t ≤ N/2+1) :
    k * ((marked N t).filter missed).card ≤ 6*(marked N t).card := by
  have he := split_marked N t (fun _ => True)
  simp only [filter_true] at he
  rw [split_marked, he, mul_sum, mul_sum]
  refine sum_le_sum fun H hH => ?_
  apply sum_switch
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro T hT
    have ht' : (twos T).card ≤ N := by simpa using (card_le_univ (twos T))
    have hq := (layer_mem.mp hT).2.2
    omega
  · obtain ⟨hs,h0⟩ := mem_filter.mp hH
    exact switch_mass hk hn hreg (mem_powerset.mp hs) h0 ht
end Crystal
end
end

section
noncomputable section
open Finset Filter Topology Metric
open OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half
namespace Crystal

private theorem perturb_eq {N : ℕ} (u z v : Fin N → ℝ) (t : ℝ) (b : Fin N) :
    derivative (u + t • z) v b = derivative u v b + t * derivative z v b := by
  simp only [derivative, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem perturb_scale {N : ℕ} (x v : Fin N → ℝ) (t : ℝ) (b : Fin N) :
    derivative x (t • v) b = t * derivative x v b := by
  simp only [derivative, mul_sum, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem perturb_continuous {N : ℕ} (x : Fin N → ℝ) (b : Fin N) :
    Continuous (fun p : ℝ × (Fin N → ℝ) => derivative x p.2 b) := by
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp continuous_snd).mul continuous_const).add
    (continuous_const.mul ((continuous_apply (i-b)).comp continuous_snd))

/-- Compactness of the normalized potential witnesses of singularity lets one
exclude all sufficiently small positive perturbations at once. -/
theorem nonsingPerturb {N : ℕ} {T R : Finset (Fin N)} {u z : Fin N → ℝ}
    (hu : ∀ i, i ∉ T → u i = 0) (hz : ∀ i, i ∉ T → z i = 0)
    (hzero : ∀ b ∈ R, ∀ v : Fin N → ℝ, (∀ i, i ∉ T → v i = 0) → derivative u v b = 0)
    (hjoint : ∀ v : Fin N → ℝ, (∀ i, i ∉ T → v i = 0) → derivative u v = 0 →
      (∀ b ∈ R, derivative z v b = 0) → v = 0) :
    IsNonsingular T := by
  let S : Set (ℝ × (Fin N → ℝ)) := {p | ∀ i, i ∉ T → p.2 i = 0}
  let D : Set (ℝ × (Fin N → ℝ)) := {p | ∀ b, derivative (u + p.1 • z) p.2 b = 0}
  let Z : Set (ℝ × (Fin N → ℝ)) := {p | ∀ b ∈ R, derivative z p.2 b = 0}
  let P := Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : Fin N → ℝ) 1
  let E := Prod.fst '' (P ∩ (S ∩ D ∩ Z))
  have hS : IsClosed S := by
    dsimp [S]
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq ((continuous_apply i).comp continuous_snd)
      continuous_const
  have hD : IsClosed D := by
    dsimp [D]
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro b
    simp_rw [perturb_eq]
    exact isClosed_eq ((perturb_continuous u b).add
      (continuous_fst.mul (perturb_continuous z b))) continuous_const
  have hZ : IsClosed Z := by
    dsimp [Z]
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro b
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (perturb_continuous z b) continuous_const
  have hc : IsClosed E :=
    (((isCompact_Icc.prod (isCompact_sphere _ _)).inter_right
      ((hS.inter hD).inter hZ)).image continuous_fst).isClosed
  have hn : 0 ∉ E := by
    rintro ⟨⟨t,v⟩,⟨⟨_,h₁⟩,⟨hv,hd⟩,hz'⟩,ht⟩
    change t = 0 at ht
    subst t
    have hdu : derivative u v = 0 := by
      funext b
      simpa using hd b
    have hv₀ := hjoint v hv hdu hz'
    change v ∈ sphere (0 : Fin N → ℝ) 1 at h₁
    simp [hv₀] at h₁
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ E :=
    eventually_nhdsWithin_of_eventually_nhds (hc.isOpen_compl.mem_nhds hn)
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,ht'⟩ := (hi.and hev).exists
  refine ⟨u + t • z, ?_, ?_⟩
  · intro i hi'
    simp [hu i hi', hz i hi']
  intro v hv hd
  by_contra hne
  have hzd : ∀ b ∈ R, derivative z v b = 0 := by
    intro b hb
    have h := congrFun hd b
    rw [perturb_eq, hzero b hb v hv, zero_add, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left ht.1.ne'
  apply ht'
  refine ⟨(t, ‖v‖⁻¹ • v), ⟨⟨⟨ht.1.le,ht.2⟩,?_⟩, ⟨?_,?_⟩, ?_⟩,rfl⟩
  · change ‖v‖⁻¹ • v ∈ sphere (0 : Fin N → ℝ) 1
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · intro i hi'
    simp [hv i hi']
  · intro b
    change derivative (u + t • z) (‖v‖⁻¹ • v) b = 0
    rw [perturb_scale, hd, Pi.zero_apply, mul_zero]
  · intro b hb
    change derivative z (‖v‖⁻¹ • v) b = 0
    rw [perturb_scale, hzd b hb, mul_zero]
end Crystal
end
end

section
open OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half
open Finset
noncomputable section
namespace Crystal
variable {N : ℕ} [NeZero N]

def impulse (i : Fin N) : ℝ := if i = 0 then 1 else 0

theorem derivImpulse (v : Fin N → ℝ) (b : Fin N) :
    derivative impulse v b = v b + v (-b) := by
  rw [derivative, sum_add_distrib]
  simp [impulse, sub_eq_zero, mul_ite, ite_mul]

theorem derivTerms (x v : Fin N → ℝ) (b : Fin N) :
    derivative x v b = ∑ i, v i * (x (i+b) + x (i-b)) := by
  rw [derivative,sum_add_distrib]
  simp only [mul_add,sum_add_distrib]
  rw [add_comm (∑ i, v i * x (i-b))]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addRight b) _ _ (by
    intro i
    simp [mul_comm])).symm

omit [NeZero N] in
theorem noRow (T : Finset (Fin N)) (b : Fin N) (hb : b ∈ rows (center T) (zeros T)) :
    b ∉ T ∧ -b ∉ T := by
  rcases mem_union.mp hb with h|h
  · exact (mem_filter.mp h).2
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  rw [fixed_iff.mp h1]
  exact ⟨fun h => h2 (mem_inter.mpr ⟨h1,h⟩), fun h => h2 (mem_inter.mpr ⟨h1,h⟩)⟩

theorem realize (T : Finset (Fin N)) (y : Fin N → ℝ)
    (hy : ∀ i, y (-i) = -y i) (hB : ∀ j ∈ zeros T, y j = 0) :
    ∃ z : Fin N → ℝ, (∀ i, i ∉ T → z i = 0) ∧ (∀ i, z i - z (-i) = y i) := by
  refine ⟨fun i => if i ∈ T then (if -i ∈ T then y i / 2 else y i) else 0, ?_, ?_⟩
  · intro i hi
    simp [hi]
  intro i
  have hz : i ∉ T → -i ∉ T → y i = 0 := by
    intro hi hj
    rcases casesDir i with h|h|h
    · have h' := hy i
      rw [fixed_iff.mp h] at h'
      linarith
    · exact hB i (mem_filter.mpr ⟨h,hi,hj⟩)
    · have hp := hB (-i) (mem_filter.mpr ⟨h,hj,by simpa using hi⟩)
      rwa [hy, neg_eq_zero] at hp
  by_cases ha : i ∈ T <;> by_cases hb : -i ∈ T <;>
    simp [ha,hb,hy] <;> first | exact (hz ha hb).symm | ring

theorem odd_outside (T : Finset (Fin N)) (v : Fin N → ℝ)
    (hv : ∀ i, i ∉ T → v i = 0) (ho : ∀ i, v (-i) = -v i) :
    ∀ i, i ∉ twos T ∪ flipSet (twos T) → v i = 0 := by
  intro i hi
  by_contra hn
  have hm : i ∈ T := by_contra fun h => hn (hv _ h)
  have hk : -i ∈ T := by_contra fun h => hn ((neg_eq_zero.mp ((ho i).symm.trans (hv _ h))))
  rcases casesDir i with h|h|h
  · have h' := ho i
    rw [fixed_iff.mp h] at h'
    exact hn (by linarith)
  · exact hi (mem_union_left _ (mem_filter.mpr ⟨h,hm,hk⟩))
  · exact hi (mem_union_right _ (mem_flip.mpr (mem_filter.mpr ⟨h,hk,by simpa using hm⟩)))

theorem odd_deriv (T : Finset (Fin N)) (z v y : Fin N → ℝ)
    (hz : ∀ i, z i - z (-i) = y i) (hv : ∀ i, i ∉ T → v i = 0)
    (ho : ∀ i, v (-i) = -v i) (b : Fin N) :
    derivative z v b = ∑ j ∈ twos T, v j * (y (b+j) - y (b-j)) := by
  have hs : twos T ⊆ dirs N := Subset.trans (twos_sub T) sdiff_subset
  have hd := (dir_antidisj _ (Subset.refl (ends N)) hs hs).2
  rw [derivTerms, ← sum_subset (subset_univ (twos T ∪ flipSet (twos T))) (by
      intro x _ hx
      rw [odd_outside T v hv ho x hx, zero_mul]), sum_union hd, flipSet,
      sum_image (neg_injective.injOn), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [ho, ← hz, ← hz, add_comm b j, neg_sub, show -j+b=b-j by abel,
    show -j-b=-(j+b) by abel]
  ring

theorem impulse_full (N : ℕ) [NeZero N] (T : Finset (Fin N)) (h0 : 0 ∈ T)
    (ht : ¬ missed T) : IsNonsingular T := by
  obtain ⟨y,ho,hB,li⟩ := not_not.mp ht
  obtain ⟨z,hs,hz⟩ := realize T y ho hB
  let R := rows (center T) (zeros T)
  refine nonsingPerturb (T:=T) (R:=R) (u:=impulse) (z:=z) ?_ hs ?_ ?_
  · intro i hi
    simp [impulse, show i ≠ 0 from fun he => hi (he.symm ▸ h0)]
  · intro b hb v hv
    obtain ⟨hb1,hb2⟩ := noRow T b hb
    rw [derivImpulse, hv _ hb1, hv _ hb2, add_zero]
  intro v hv hu hvz
  have odd : ∀ i, v (-i) = -v i := by
    intro i
    have hh := congrFun hu i
    rw [derivImpulse, Pi.zero_apply] at hh
    linarith
  have hh := Fintype.linearIndependent_iff.mp li (fun i => v i.val)
  have ht0 : ∀ i ∈ twos T, v i = 0 := by
    intro i hi
    apply hh _ ⟨i,hi⟩
    ext b
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have hx := hvz b.val b.property
    rw [odd_deriv T z v y hz hv odd, sum_subtype (twos T) (fun _ => Iff.rfl)] at hx
    exact hx
  funext i
  by_cases he : i ∈ twos T ∪ flipSet (twos T)
  · rcases mem_union.mp he with h|h
    · exact ht0 i h
    · exact neg_eq_zero.mp ((odd i).symm.trans (ht0 _ (mem_flip.mp h)))
  · exact odd_outside T v hv odd _ he
end Crystal
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal.Iso
variable {N : ℕ} [NeZero N]

def width (L : ℕ) := 2*(1+2*L)

omit [NeZero N] in
theorem nle : (dirs N).card ≤ N := by
  exact (card_le_univ _).trans_eq (Fintype.card_fin N)

theorem Nle : N ≤ 2*(dirs N).card+2 := by
  have h : (N-1)/2 ≤ (dirs N).card := by
    let f : ℕ → Fin N := fun i => ⟨(i+1)%N, Nat.mod_lt _ (NeZero.pos _)⟩
    have he : ∀ i ∈ range ((N-1)/2), (f i).val = i+1 := by
      intro i hi
      simp only [mem_range] at hi
      exact Nat.mod_eq_of_lt (by omega)
    rw [← card_range ((N-1)/2)]
    apply card_le_card_of_injOn f
    · intro i hi
      have eq := he i hi
      have hh := mem_range.mp hi
      simp only [mem_coe, dirs, mem_filter, mem_univ, true_and]
      omega
    · intro i hi j hj eq
      have h := congrArg Fin.val eq
      rw [he i hi, he j hj] at h
      omega
  omega

omit [NeZero N] in
private theorem dd_inj {a b : Fin N} (ha : a ∈ dirs N) (hb : b ∈ dirs N)
    (h : a+a = b+b) : a=b := by
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp hb).2
  have hh := congrArg Fin.val h
  rw [Fin.val_add_eq_of_add_lt (by omega), Fin.val_add_eq_of_add_lt (by omega)] at hh
  exact Fin.ext (by omega)

private theorem dir_nonneg {a b : Fin N} (ha : a ∈ dirs N) (hb : b ∈ dirs N) :
    a ≠ -b := by
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp hb).2
  intro e
  have hh := congrArg Fin.val e
  rw [Fin.val_neg] at hh
  split at hh <;> omega

private theorem sign_choice (a : Fin N) (ha : a ≠ -a) :
    a ∈ dirs N ∨ -a ∈ dirs N := by
  have h0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : (-a).val = N - a.val := by simp [Fin.val_neg,h0]
  have h2 : a.val ≠ 0 := by simpa using h0
  have h3 : a.val ≠ (-a).val := fun h => ha (Fin.ext h)
  simp only [dirs,mem_filter,mem_univ,true_and]
  omega

def shifts (C : Finset (Fin N)) := insert 0 (C ∪ C.image Neg.neg)
def raw (C : Finset (Fin N)) (b : Fin N) :=
  (shifts C).image (fun u => b+u) ∪ (shifts C).image (fun u => -(b+u))
def block (C : Finset (Fin N)) (b : Fin N) := dirs N ∩ raw C b
def mark (j b : Fin N) := if b+j ∈ dirs N then b+j else -(b+j)
def clean (C : Finset (Fin N)) (b : Fin N) :=
  ∀ s ∈ shifts C, ∀ t ∈ shifts C, b+s ≠ -(b+t)

theorem shift_card {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L) :
    (shifts C).card ≤ 1+2*L := by
  unfold shifts
  have h1 := card_insert_le (0 : Fin N) (C ∪ C.image Neg.neg)
  have h2 := card_union_le C (C.image Neg.neg)
  have h3 := card_image_le (s:=C) (f:=Neg.neg)
  omega

theorem raw_card {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L) (b : Fin N) :
    (raw C b).card ≤ width L := by
  have hh := shift_card h
  unfold raw width
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans hh)
    (card_image_le.trans hh)).trans (by omega))

theorem clean_count {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L) :
    ((dirs N).filter (fun b => ¬clean C b)).card ≤ (width L)^2 := by
  let Q := (shifts C ×ˢ shifts C).image (fun p => -p.1-p.2)
  have tq : Q.card ≤ (width L)^2 := by
    apply card_image_le.trans
    rw [card_product,sq]
    have hs : (shifts C).card ≤ width L := (shift_card h).trans (by unfold width; omega)
    exact Nat.mul_le_mul hs hs
  apply le_trans _ tq
  apply card_le_card_of_injOn (fun b => b+b)
  · intro b hb
    have hh := (mem_filter.mp hb).2
    unfold clean at hh
    push Not at hh
    obtain ⟨s,hs,t,ht,hst⟩ := hh
    exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,by
      change -s-t = b+b
      calc
        -s-t = b+b-(b+s)- (b+t) := by abel
        _ = b+b := by rw [hst]; abel⟩
  · intro b hb a ha he
    exact dd_inj (mem_filter.mp hb).1 (mem_filter.mp ha).1 he

private theorem mem_sh {C : Finset (Fin N)} {i : Fin N} (hi : i ∈ C) : i ∈ shifts C :=
  mem_insert_of_mem (mem_union_left _ hi)
private theorem negmem_sh {C : Finset (Fin N)} {i : Fin N} (hi : i ∈ C) : -i ∈ shifts C :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))

theorem mark_mem {C : Finset (Fin N)} {j b : Fin N} (hj : j ∈ C) (hc : clean C b) :
    mark j b ∈ block C b := by
  have hs := mem_sh hj
  have ha := sign_choice _ (hc j hs j hs)
  unfold mark
  split
  · exact mem_inter.mpr ⟨by assumption,mem_union_left _ (mem_image_of_mem (fun u => b+u) hs)⟩
  · exact mem_inter.mpr ⟨ha.resolve_left (by assumption),
      mem_union_right _ (mem_image_of_mem (fun u => -(b+u)) hs)⟩

theorem pivot {C : Finset (Fin N)} {j b : Fin N} (hj : j ∈ C) (hC : C ⊆ dirs N)
    (hb : b ∈ dirs N) (hc : clean C b) (B : Finset (Fin N))
    (hp : B ∩ block C b = (block C b).erase (mark j b)) : IsPivot B C j := by
  have bad : mark j b ∉ B := by
    intro h
    have := mem_inter.mpr ⟨h,mark_mem hj hc⟩
    rw [hp] at this
    exact (mem_erase.mp this).1 rfl
  have ok : ∀ s ∈ shifts C, s ≠ j → b+s ∈ B ∨ -(b+s) ∈ B := by
    intro s hs hsj
    have ha := sign_choice _ (hc s hs s hs)
    have get : ∀ z ∈ block C b, z ≠ mark j b → z ∈ B := by
      intro z hz hne
      have := mem_erase.mpr ⟨hne,hz⟩
      rw [← hp] at this
      exact (mem_inter.mp this).1
    rcases ha with ha | ha
    · left
      apply get _ (mem_inter.mpr ⟨ha,mem_union_left _ (mem_image_of_mem (fun u => b+u) hs)⟩)
      unfold mark
      split
      · exact fun h => hsj (add_left_cancel h)
      · exact hc s hs j (mem_sh hj)
    · right
      apply get _ (mem_inter.mpr ⟨ha,mem_union_right _ (mem_image_of_mem (fun u => -(b+u)) hs)⟩)
      unfold mark
      split
      · exact fun h => hc j (mem_sh hj) s hs h.symm
      · exact fun h => hsj (add_left_cancel (neg_injective h))
  have hj0 : (0 : Fin N) ≠ j := by
    have ht := (mem_filter.mp (hC hj)).2.1
    intro e
    rw [← e] at ht
    exact Nat.lt_irrefl 0 ht
  have hb1 : b ∈ B := by
    have bm : b ∈ block C b := mem_inter.mpr ⟨hb,mem_union_left _
      (mem_image.mpr ⟨0,mem_insert_self _ _,add_zero b⟩)⟩
    have bn : b ≠ mark j b := by
      unfold mark
      split
      · exact fun h => hj0 (add_left_cancel ((add_zero b).trans h))
      · simpa only [add_zero] using hc 0 (mem_insert_self _ _) j (mem_sh hj)
    have : b ∈ (block C b).erase (mark j b) := mem_erase.mpr ⟨bn,bm⟩
    rw [← hp] at this
    exact (mem_inter.mp this).1
  have hneg : ∀ i ∈ C, -i ≠ j := fun i hi h => dir_nonneg (hC hj) (hC hi) h.symm
  refine ⟨b,hb1,?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact ok (-j) (negmem_sh hj) (hneg j hj)
  · have hm := mem_sdiff.mpr ⟨(mem_inter.mp (mark_mem hj hc)).1,bad⟩
    unfold mark at hm
    split at hm
    · exact Or.inl hm
    · exact Or.inr hm
  · intro i hi he
    rw [sub_eq_add_neg]
    exact ⟨ok (-i) (negmem_sh hi) (hneg i hi),ok i (mem_sh hi) he⟩

private def traceB (C : Finset (Fin N)) (x : Fin N) :=
  (shifts C).image (fun s => x-s) ∪ (shifts C).image (fun s => -x-s)

private theorem traceB_mem {C : Finset (Fin N)} {x b : Fin N} (h : x ∈ block C b) :
    b ∈ traceB C x := by
  rcases mem_union.mp (mem_inter.mp h).2 with h|h
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (mem_image.mpr ⟨s,hs,by abel⟩)
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨s,hs,by abel⟩)

theorem block_card {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L) (b : Fin N) :
    (block C b).card ≤ width L :=
  (card_le_card inter_subset_right).trans (raw_card h b)

private theorem traceB_bound {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L) (b : Fin N) :
    ((block C b).biUnion (traceB C)).card ≤ (width L)^2 := by
  have hh : ∀ x, (traceB C x).card ≤ width L := by
    intro x
    unfold traceB width
    exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (shift_card h))
      (card_image_le.trans (shift_card h))).trans (by omega))
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [sum_const,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ (block_card h b)

theorem pack {C : Finset (Fin N)} {L : ℕ} (h : C.card ≤ L)
    (hn : 2*(width L)^2 ≤ (dirs N).card) :
    ∃ P : Finset (Fin N),
      (∀ b ∈ P, b ∈ dirs N ∧ clean C b) ∧
      (∀ b ∈ P, ∀ c ∈ P, b ≠ c → Disjoint (block C b) (block C c)) ∧
      (dirs N).card ≤ 4*(width L)^2*P.card := by
  let D := (dirs N).filter (clean C)
  let good := fun P : Finset (Fin N) =>
    ∀ b ∈ P, ∀ c ∈ P, b ≠ c → Disjoint (block C b) (block C c)
  have hem : ∅ ∈ D.powerset.filter good := by simp [good]
  obtain ⟨P,hP,hmax⟩ := exists_max_image _ Finset.card ⟨_,hem⟩
  obtain ⟨hmem,hgood⟩ := mem_filter.mp hP
  have hsub := mem_powerset.mp hmem
  refine ⟨P,fun b hb => mem_filter.mp (hsub hb),hgood,?_⟩
  have hcov : D ⊆ P.biUnion (fun b => (block C b).biUnion (traceB C)) ∪ P := by
    intro b hb
    by_cases bm : b ∈ P
    · exact mem_union_right _ bm
    by_contra ne
    have hd : ∀ c ∈ P, Disjoint (block C b) (block C c) := by
      intro c hc
      exact disjoint_left.mpr fun x h1 h2 => ne (mem_union_left _ (mem_biUnion.mpr
        ⟨c,hc,mem_biUnion.mpr ⟨x,h2,traceB_mem h1⟩⟩))
    have hm : good (insert b P) := by
      intro c hc a ha ca
      rcases mem_insert.mp hc with hce|hci <;> rcases mem_insert.mp ha with hae|hai
      · exact False.elim (ca (hce.trans hae.symm))
      · rw [hce]; exact hd a hai
      · rw [hae]; exact (hd c hci).symm
      · exact hgood c hci a hai ca
    have := hmax (insert b P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hsub),hm⟩)
    rw [card_insert_of_notMem bm] at this
    omega
  have cnt : D.card ≤ P.card*(width L)^2+P.card := by
    apply (card_le_card hcov).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=P) (fun b _ => traceB_bound h b))
  have hs := card_filter_add_card_filter_not (s:=dirs N) (clean C)
  change D.card + _ = _ at hs
  have bound := clean_count h
  have hw : 1 ≤ width L := by unfold width; omega
  have hp : P.card ≤ (width L)^2 * P.card := Nat.le_mul_of_pos_left _ (Nat.pow_pos hw)
  nlinarith

end Crystal.Iso
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal.Iso
variable {α : Type} [DecidableEq α]
def wt (m d : ℕ) (X B : Finset α) := m^B.card * d^(X \ B).card
def mass (m d : ℕ) (X : Finset α) (p : Finset α → Prop) :=
  ∑ B ∈ X.powerset with p B, wt m d X B

theorem total (m d : ℕ) (X : Finset α) :
    (∑ B ∈ X.powerset, wt m d X B) = (m+d)^X.card := by
  simpa only [wt,prod_const] using
    (Finset.prod_add (fun _ : α => m) (fun _ => d) X).symm

theorem mass_le (m d : ℕ) (X : Finset α) (p : Finset α → Prop) :
    mass m d X p ≤ (m+d)^X.card := by
  rw [← total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

theorem split_mass (m d : ℕ) (X Y : Finset α) (h : Y ⊆ X)
    (p q r : Finset α → Prop)
    (he : ∀ B, r B ↔ p (B ∩ Y) ∧ q (B \ Y)) :
    mass m d X r = mass m d Y p * mass m d (X \ Y) q := by
  let S := Y.powerset.filter p
  let T := (X \ Y).powerset.filter q
  have subS : ∀ a ∈ S, a ⊆ Y := fun a ha => mem_powerset.mp (mem_filter.mp ha).1
  have subT : ∀ b ∈ T, b ⊆ X \ Y := fun b hb => mem_powerset.mp (mem_filter.mp hb).1
  have fst : ∀ a ∈ S, ∀ b ∈ T, (a ∪ b) ∩ Y = a := by
    intro a ha b hb
    ext x
    have h1 := @subS a ha x
    have h2 := @subT b hb x
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have snd : ∀ a ∈ S, ∀ b ∈ T, (a ∪ b) \ Y = b := by
    intro a ha b hb
    ext x
    have h1 := @subS a ha x
    have h2 := @subT b hb x
    simp only [mem_union,mem_sdiff] at *
    tauto
  unfold mass
  rw [sum_mul_sum]
  change _ = ∑ i ∈ S, ∑ j ∈ T, wt m d Y i * wt m d (X \ Y) j
  rw [← sum_product S T (fun x => wt m d Y x.1 * wt m d (X \ Y) x.2)]
  refine sum_bij' (fun B _ => (B ∩ Y,B \ Y)) (fun ab _ => ab.1 ∪ ab.2) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hs,hp⟩ := mem_filter.mp hB
    have hs' := mem_powerset.mp hs
    obtain ⟨h1,h2⟩ := (he B).mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,h1⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (fun x hx =>
        mem_sdiff.mpr ⟨hs' (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩), h2⟩⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset ((subS a ha).trans h)
      ((subT b hb).trans sdiff_subset)), (he _).mpr ?_⟩
    rw [fst a ha b hb,snd a ha b hb]
    exact ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  · intro B _
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact Prod.ext (fst a ha b hb) (snd a ha b hb)
  · intro B hB
    have hb := mem_powerset.mp (mem_filter.mp hB).1
    have hu : (B ∩ Y).card + (B \ Y).card = B.card := by
      have hd : Disjoint (B ∩ Y) (B \ Y) :=
        disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2
      rw [← card_union_of_disjoint hd]
      congr 1
      ext x
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    have hv : (Y \ (B ∩ Y)).card + ((X \ Y) \ (B \ Y)).card = (X \ B).card := by
      have h1 := card_sdiff_add_card_eq_card (show B ∩ Y ⊆ Y from inter_subset_right)
      have h2 := card_sdiff_add_card_eq_card (show B \ Y ⊆ X \ Y from
        fun x hx => mem_sdiff.mpr ⟨hb (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
      have h3 := card_sdiff_add_card_eq_card hb
      have h4 := card_sdiff_add_card_eq_card h
      omega
    simp only [wt]
    rw [← hu,← hv,pow_add,pow_add]
    ring

def misses (P : Finset α) (U : α → Finset α) (y : α → α) (B : Finset α) :=
  ∀ b ∈ P, B ∩ U b ≠ (U b).erase (y b)

theorem one_step (m d k w : ℕ) (hk : 0 < k) (hn : m+d ≤ k*m)
    (Y : Finset α) (y : α) (hy : y ∈ Y) (hw : Y.card ≤ w) :
    mass m d Y (fun B => B ≠ Y.erase y) * (k^w*(m+d)+d) ≤
      (m+d)^Y.card * (k^w*(m+d)) := by
  have cnt := sum_filter_add_sum_filter_not Y.powerset (fun B => B = Y.erase y) (wt m d Y)
  rw [total] at cnt
  have hs : Y.erase y ⊆ Y := erase_subset y Y
  have hat : wt m d Y (Y.erase y) ≤
      ∑ B ∈ Y.powerset with B = Y.erase y, wt m d Y B :=
    single_le_sum (by intros; omega) (mem_filter.mpr ⟨mem_powerset.mpr hs,rfl⟩)
  let W := mass m d Y (fun B => B ≠ Y.erase y)
  have he : wt m d Y (Y.erase y) + W ≤ (m+d)^Y.card := by
    have hh : W = ∑ x ∈ Y.powerset with ¬x = Y.erase y, wt m d Y x := by
      unfold W mass
      congr 1
      ext x
      simp [ne_eq]
    rw [hh]
    exact (Nat.add_le_add_right hat _).trans_eq cnt
  have hw1 : wt m d Y (Y.erase y) = m^(Y.card-1)*d := by
    have hx := card_sdiff_add_card_eq_card hs
    rw [card_erase_of_mem hy] at hx
    have hy1 := card_pos.mpr ⟨_,hy⟩
    unfold wt
    rw [show (Y \ Y.erase y).card = 1 by omega,pow_one,card_erase_of_mem hy]
  have lower : (m+d)^Y.card * d ≤ wt m d Y (Y.erase y) * (k^w*(m+d)) := by
    have ht : (m+d)^(Y.card-1) ≤ k^w*m^(Y.card-1) := by
      apply (Nat.pow_le_pow_left hn _).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega))
    have hy1 := card_pos.mpr ⟨_,hy⟩
    rw [hw1]
    calc
      _ = (m+d)^(Y.card-1)*((m+d)*d) := by
        rw [← mul_assoc,← pow_succ,show Y.card-1+1 = Y.card by omega]
      _ ≤ k^w*m^(Y.card-1)*((m+d)*d) := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  rw [mul_add]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (mass_le m d Y _)) _)
  apply le_trans (Nat.add_le_add_left lower _)
  rw [← add_mul,add_comm]
  exact Nat.mul_le_mul_right _ he

theorem many_steps (m d k w : ℕ) (hk : 0 < k) (hn : m+d ≤ k*m)
    (X P : Finset α) (U : α → Finset α) (y : α → α)
    (hu : ∀ b ∈ P, U b ⊆ X) (hy : ∀ b ∈ P, y b ∈ U b)
    (hw : ∀ b ∈ P, (U b).card ≤ w)
    (hd : ∀ b ∈ P, ∀ c ∈ P, b ≠ c → Disjoint (U b) (U c)) :
    mass m d X (misses P U y) * (k^w*(m+d)+d)^P.card ≤
      (m+d)^X.card * (k^w*(m+d))^P.card := by
  induction P using Finset.induction_on generalizing X with
  | empty =>
    simpa using mass_le m d X (misses ∅ U y)
  | @insert b P hb ih =>
    have h1 := hu b (mem_insert_self _ _)
    have h2 := hy b (mem_insert_self _ _)
    have h3 := hw b (mem_insert_self _ _)
    have h4 : ∀ c ∈ P, Disjoint (U b) (U c) := by
      intro c hc
      exact hd b (mem_insert_self _ _) c (mem_insert_of_mem hc) (by rintro rfl; contradiction)
    have h5 : ∀ c ∈ P, U c ⊆ X \ U b := by
      intro c hc t ht
      exact mem_sdiff.mpr ⟨hu c (mem_insert_of_mem hc) ht,
        fun h => disjoint_left.mp (h4 c hc) h ht⟩
    have hrec := ih (X \ U b) h5 (fun c hc => hy c (mem_insert_of_mem hc))
      (fun c hc => hw c (mem_insert_of_mem hc))
      (fun c hc a ha => hd c (mem_insert_of_mem hc) a (mem_insert_of_mem ha))
    have hsp : ∀ B : Finset α, misses (insert b P) U y B ↔
        B ∩ U b ≠ (U b).erase (y b) ∧ misses P U y (B \ U b) := by
      intro B
      have he : ∀ c ∈ P, (B \ U b) ∩ U c = B ∩ U c := by
        intro c hc
        ext t
        have ht : t ∈ U c → t ∉ U b := fun h h' => disjoint_left.mp (h4 c hc) h' h
        simp only [mem_inter,mem_sdiff]
        tauto
      unfold misses
      rw [forall_mem_insert]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h c hc
        rw [he c hc]
        exact h c hc
      · intro h c hc
        rw [← he c hc]
        exact h c hc
    rw [split_mass m d X (U b) h1 (fun B => B ≠ (U b).erase (y b)) (misses P U y)
       _ hsp,card_insert_of_notMem hb,pow_succ,pow_succ]
    have hl := Nat.mul_le_mul (one_step m d k w hk hn (U b) (y b) h2 h3) hrec
    have hpow : (m+d)^X.card = (m+d)^(X \ U b).card*(m+d)^(U b).card := by
      rw [← pow_add,card_sdiff_add_card_eq_card h1]
    rw [hpow]
    convert hl using 1 <;> ring

end Crystal.Iso
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal.Iso

def term (n m d i : ℕ) := n.choose i * (m^i * d^(n-i))

private theorem adj (n m d i : ℕ) (hi : i < n) :
    term n m d (i+1) * ((i+1)*d) = term n m d i * ((n-i)*m) := by
  unfold term
  rw [pow_succ]
  calc
    _ = (n.choose (i+1)*(i+1)) * (m^i*m) * (d^(n-(i+1))*d) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq,← pow_succ d,show n-(i+1)+1 = n-i by omega]; ring

theorem mode (n m d : ℕ) (_hm : 0 < m) (hd : 0 < d) (hn : n=m+d) (i : ℕ)
    (hi : i ≤ n) : term n m d i ≤ term n m d m := by
  have hlef : ∀ a, a+1 ≤ m → term n m d a ≤ term n m d (a+1) := by
    intro a ha
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos a) hd)
    rw [adj _ _ _ _ (by omega)]
    apply Nat.mul_le_mul_left
    rw [mul_comm (a+1)]
    exact Nat.mul_le_mul (by omega) ha
  have hrig : ∀ a, m ≤ a → a+1 ≤ n → term n m d (a+1) ≤ term n m d a := by
    intro a ha hb
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos a) hd)
    rw [adj _ _ _ _ (by omega)]
    apply Nat.mul_le_mul_left
    rw [mul_comm (a+1)]
    exact Nat.mul_le_mul (by omega) (by omega)
  rcases le_total i m with h|h
  · have hmono : ∀ j, i ≤ j → j ≤ m → term n m d i ≤ term n m d j := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ a _ ih => intro ha; exact (ih (by omega)).trans (hlef _ ha)
    exact hmono m h le_rfl
  · induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ a ha ih => exact (hrig a ha hi).trans (ih (by omega))

variable {α : Type} [DecidableEq α]

theorem uncondition (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (X : Finset α) (hn : X.card = m+d) :
    (m+d)^X.card ≤ (X.card+1) * ((X.powersetCard m).card * (m^m*d^d)) := by
  have hmap : ∀ B ∈ X.powerset, B.card ∈ range (X.card+1) :=
    fun B h => mem_range.mpr (Nat.lt_succ_iff.mpr (card_le_card (mem_powerset.mp h)))
  rw [← total, ← sum_fiberwise_of_maps_to (g:=Finset.card) hmap]
  have aa : ∀ i ∈ range (X.card+1),
      (∑ B ∈ X.powerset with B.card=i, wt m d X B) ≤
      (X.powersetCard m).card * (m^m*d^d) := by
    intro i hi
    have powe : (X.powerset.filter fun B => B.card=i) = X.powersetCard i := by
      ext B
      simp
    rw [powe]
    have hwt : ∀ B ∈ X.powersetCard i, wt m d X B = m^i*d^(X.card-i) := by
      intro B hB
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      unfold wt
      rw [card_sdiff_of_subset hs,hc]
    rw [sum_congr rfl hwt,sum_const,smul_eq_mul,card_powersetCard,card_powersetCard]
    have hh := mode X.card m d hm hd hn i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    unfold term at hh
    rwa [show X.card-m=d by omega] at hh
  simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum aa

theorem condition (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (X : Finset α) (hn : X.card = m+d) (p : Finset α → Prop) (u v : ℕ)
    (h : mass m d X p * u ≤ (m+d)^X.card * v) :
    ((X.powersetCard m).filter p).card * u ≤ (X.card+1) * (X.powersetCard m).card * v := by
  have hsub : (X.powersetCard m).filter p ⊆ X.powerset.filter p := by
    intro B hb
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp hb).1).1,
      (mem_filter.mp hb).2⟩
  have hw : ((X.powersetCard m).filter p).card * (m^m*d^d) ≤ mass m d X p := by
    have hwt : ∀ B ∈ (X.powersetCard m).filter p, wt m d X B = m^m*d^d := by
      intro B hB
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
      unfold wt
      rw [card_sdiff_of_subset hs,hc,show X.card-m=d by omega]
    have he := sum_le_sum_of_subset_of_nonneg (f:=wt m d X) hsub (by intros; omega)
    rwa [sum_congr rfl hwt,sum_const,smul_eq_mul] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=m) hm) (Nat.pow_pos (n:=d) hd))
  have ht := ((Nat.mul_le_mul_right u hw).trans h).trans
    (Nat.mul_le_mul_right v (uncondition m d hm hd X hn))
  convert ht using 1 <;> first | rfl | ring

end Crystal.Iso
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal.Iso

private theorem simple (x d t : ℕ) : t*d*x^t ≤ x*(x+d)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hy := Nat.mul_le_mul_left (x*d) (Nat.pow_le_pow_left (Nat.le_add_right x d) t)
    rw [pow_succ,pow_succ]
    calc
      _ = x*(t*d*x^t)+(x*d)*x^t := by ring
      _ ≤ x*(x*(x+d)^t)+(x*d)*(x+d)^t := Nat.add_le_add (Nat.mul_le_mul_left _ ih) hy
      _ = _ := by ring

private theorem amplify (x d t r K u : ℕ) (hx : 0 < x) (hu : u ≤ t/r)
    (h : x ≤ K*u) : d^r*x^t ≤ K^r*(x+d)^t := by
  have hx1 : d*x^u ≤ K*(x+d)^u := by
    apply Nat.le_of_mul_le_mul_left _ hx
    calc
      _ ≤ K*u*(d*x^u) := Nat.mul_le_mul_right _ h
      _ = K*(u*d*x^u) := by ring
      _ ≤ K*(x*(x+d)^u) := Nat.mul_le_mul_left _ (simple x d u)
      _ = _ := by ring
  have h2 := Nat.pow_le_pow_left hx1 r
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at h2
  have ht : u*r ≤ t := (Nat.mul_le_mul_right r hu).trans (Nat.div_mul_le_self t r)
  calc
    _ = (d^r*x^(u*r))*x^(t-u*r) := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le ht]
    _ ≤ K^r*(x+d)^(u*r)*(x+d)^(t-u*r) :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le ht]

def mult (L k n : ℕ) := k * (L+1) * n^(L+1)
def arm (L : ℕ) := 4*(width L)^2
def expo (L : ℕ) := 2*(L+3)
def constant (L k : ℕ) := k^(width L) * arm L * (2*expo L)
def cutoff (L k : ℕ) := 1 + arm L * expo L +
  (constant L k)^(expo L) * k * (L+1) * 2 * k^(L+3)

theorem growth {L k n d t : ℕ} (hk : 0 < k) (hn : cutoff L k ≤ n) (ha : n ≤ arm L * t)
    (hd : n ≤ k * d^2) :
    mult L k n * (n+1) * (k^(width L)*n)^t ≤ (k^(width L)*n+d)^t := by
  have hh := hn
  unfold cutoff at hh
  have hn0 : 0 < n := by omega
  have ht : expo L ≤ t := by
    by_contra! he
    have := Nat.mul_le_mul_left (arm L) (Nat.le_of_lt he)
    omega
  have hp : 0 < expo L := by unfold expo; omega
  have hu : t ≤ (2*expo L)*(t / expo L) := by
    have ht1 := Nat.mod_lt t hp
    have ht2 := Nat.mod_add_div t (expo L)
    have ht3 : expo L ≤ expo L * (t / expo L) := Nat.le_mul_of_pos_right _ (Nat.div_pos ht hp)
    rw [mul_assoc]
    omega
  have hx : k^(width L)*n ≤ constant L k * (t/expo L) := by
    apply le_trans (Nat.mul_le_mul_left (k^(width L)) ha)
    apply le_trans (Nat.mul_le_mul_left (k^(width L)) (Nat.mul_le_mul_left (arm L) hu))
    unfold constant
    exact le_of_eq (by ring)
  have hc : (constant L k)^(expo L) * k * (L+1) * 2 * k^(L+3) ≤ n := by omega
  have he : (constant L k)^(expo L) * (mult L k n * (n+1)) ≤ d^(expo L) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=L+3) hk)
    unfold mult
    calc
      _ ≤ k^(L+3) * (constant L k ^ expo L * (k * (L+1) * n^(L+1) * (2*n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = (constant L k ^ expo L * k * (L+1)*2*k^(L+3))*n^(L+2) := by
        rw [show L+2 = L+1+1 by omega,pow_succ n (L+1)]
        ring
      _ ≤ n*n^(L+2) := Nat.mul_le_mul_right _ hc
      _ = n^(L+3) := by rw [show L+3 = L+2+1 by omega,pow_succ n (L+2),mul_comm]
      _ ≤ (k*d^2)^(L+3) := Nat.pow_le_pow_left hd _
      _ = _ := by rw [mul_pow,← pow_mul]; rfl
  have hcp : 0 < constant L k := by
    unfold constant arm width expo
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hk)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))) (by omega)
  have hb := amplify _ d t (expo L) (constant L k) _ (Nat.mul_pos (Nat.pow_pos hk) hn0) le_rfl hx
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=expo L) hcp)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ he).trans hb

end Crystal.Iso
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Crystal.Iso
variable {N : ℕ} [NeZero N]

theorem local_fail {L k m : ℕ} (hk : 0 < k) (hn : cutoff L k ≤ (dirs N).card)
    (hm : m ≤ (dirs N).card) (hml : (dirs N).card ≤ k*m)
    (hd : N ≤ k * ((dirs N).card-m)^2)
    {C : Finset (Fin N)} (hc : C ⊆ dirs N) (hl : C.card ≤ L) {j : Fin N} (hj : j ∈ C) :
    mult L k (dirs N).card * (((dirs N).powersetCard m).filter
      (fun B => ¬ IsPivot B C j)).card ≤ ((dirs N).powersetCard m).card := by
  have hn1 := hn
  unfold cutoff arm at hn1
  have hw : 2*(width L)^2 ≤ (dirs N).card := by
    have ht : 1 ≤ expo L := by unfold expo; omega
    have := Nat.le_mul_of_pos_right (4*(width L)^2) ht
    omega
  obtain ⟨P,hP,hdj,hp⟩ := pack hl hw
  let n := (dirs N).card
  let d := n-m
  have hn0 : 0 < n := by unfold n; omega
  have hp0 : 0 < m := by
    by_contra! hx
    have h0 : m=0 := by omega
    rw [h0,mul_zero] at hml
    exact (Nat.not_le_of_lt hn0) hml
  have hn2 : n = m+d := by unfold d n; omega
  have hd0 : 0 < d := by
    by_contra! hx
    have h0 : d=0 := by omega
    change N ≤ k*d^2 at hd
    rw [h0] at hd
    simpa using (Nat.lt_of_lt_of_le (NeZero.pos N) hd)
  have hs := many_steps m d k (width L) hk (show m+d ≤ k*m by rw [← hn2];exact hml)
    (dirs N) P (block C) (mark j) (fun _ _ => inter_subset_left)
    (fun b hb => mark_mem hj (hP b hb).2)
    (fun b _ => block_card hl b) hdj
  have ht := condition m d hp0 hd0 (dirs N) hn2 _ _ _ hs
  rw [← hn2] at ht
  have sub : ((dirs N).powersetCard m).filter (fun B => ¬ IsPivot B C j) ⊆
      ((dirs N).powersetCard m).filter (misses P (block C) (mark j)) := by
    intro B hb
    obtain ⟨hB,hno⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hB,fun b hb he =>
      hno (pivot hj hc (hP b hb).1 (hP b hb).2 B he)⟩
  have hg := growth hk hn (show (dirs N).card ≤ arm L * P.card from hp)
    ((nle (N:=N)).trans hd)
  apply (Nat.mul_le_mul_left _ (card_le_card sub)).trans
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < (n+1)*(k^width L*n)^P.card from
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hk) hn0)))
  calc
    _ = (((dirs N).powersetCard m).filter (misses P (block C) (mark j))).card *
        (mult L k n * (n+1) * (k^width L*n)^P.card) := by unfold n; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hg).trans (ht.trans_eq (by unfold n; ring))

theorem union_fail {L k m : ℕ} (_hL : 0 < L) (hk : 0 < k) (hn : cutoff L k ≤ (dirs N).card)
    (hm : m ≤ (dirs N).card) (hml : (dirs N).card ≤ k*m)
    (hd : N ≤ k * ((dirs N).card-m)^2) :
    k * (((dirs N).powersetCard m).filter (fun B => ¬ PivotFree B L)).card ≤
      ((dirs N).powersetCard m).card := by
  let n := (dirs N).card
  let X := (dirs N).powersetCard m
  let bad := fun (C : Finset (Fin N)) (j : Fin N) => X.filter fun B => ¬ IsPivot B C j
  let allC := (dirs N).powerset.filter (fun C => C.card ≤ L)
  have hn0 : 0 < n := by unfold cutoff at hn; unfold n; omega
  have cover : X.filter (fun B => ¬ PivotFree B L) ⊆
      allC.biUnion (fun C => C.biUnion (bad C)) := by
    intro B hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    unfold PivotFree at hb'
    push Not at hb'
    obtain ⟨C,hC,hc,j,hj,hno⟩ := hb'
    exact mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨mem_powerset.mpr hC,hc⟩,
      mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hb,hno⟩⟩⟩
  have hc : allC.card ≤ (L+1)*n^L := by
    have ht : allC ⊆ (range (L+1)).biUnion (fun i => (dirs N).powersetCard i) := by
      intro C hC
      obtain ⟨hp,hl⟩ := mem_filter.mp hC
      exact mem_biUnion.mpr ⟨C.card, mem_range.mpr (Nat.lt_succ_iff.mpr hl),
        mem_powersetCard.mpr ⟨mem_powerset.mp hp,rfl⟩⟩
    apply ((card_le_card ht).trans card_biUnion_le).trans
    have bound : ∀ i ∈ range (L+1), ((dirs N).powersetCard i).card ≤ n^L := by
      intro i hi
      rw [card_powersetCard]
      exact (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right hn0 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum bound
  have hs : ∀ C ∈ allC, mult L k n * (C.biUnion (bad C)).card ≤ n * X.card := by
    intro C hC
    obtain ⟨hp,hl⟩ := mem_filter.mp hC
    have hsub := mem_powerset.mp hp
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    have bnd : ∀ j ∈ C, mult L k n * (bad C j).card ≤ X.card :=
      fun j hj => local_fail hk hn hm hml hd hsub hl hj
    exact (sum_le_sum bnd).trans (by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hsub))
  have hp : 0 < (L+1) * n^(L+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hn0)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,show (L+1)*n^(L+1)*k=mult L k n by unfold mult; ring]
  apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum hs).trans
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

end Crystal.Iso

namespace Crystal
open Iso
theorem isolated (L k : ℕ) (hL : 0 < L) (hk : 8 ≤ k) :
    ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N →
      ∀ m : ℕ, m ≤ (dirs N).card → (dirs N).card ≤ k*m →
        N ≤ k*((dirs N).card-m)^2 →
        k * (((dirs N).powersetCard m).filter (fun B => ¬ PivotFree B L)).card ≤
          ((dirs N).powersetCard m).card
  := by
    refine ⟨2*cutoff L k + 2,?_⟩
    intro N _ hN m hm hml hd
    have hc : cutoff L k ≤ (dirs N).card := by
      have := Nle (N:=N)
      omega
    exact union_fail hL (by omega) hc hm hml hd

end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

/-- A degree-adapted family spans every initial segment of the polynomial filtration. -/
theorem expand (q : ℕ → ℝ[X]) (hq : ∀ j, (q j).degree = j)
    (k : ℕ) (f : ℝ[X]) (hf : f.degree < ↑k) :
    ∃ z : Fin k → ℝ, f = ∑ i : Fin k, z i • q i.val := by
  induction k generalizing f with
  | zero =>
    have he : f = 0 := by
      ext j
      simp [((degree_lt_iff_coeff_zero f 0).mp hf j (Nat.zero_le j))]
    exact ⟨0, by simp [he]⟩
  | succ k ih =>
    have hc : (q k).coeff k ≠ 0 := by
      intro h
      have : (q k).degree < k := by
        apply (degree_lt_iff_coeff_zero _ _).mpr
        intro j hj
        rcases hj.eq_or_lt with rfl|hl
        · exact h
        · exact coeff_eq_zero_of_degree_lt (by rw [hq]; exact_mod_cast hl)
      exact (lt_irrefl _) ((hq k) ▸ this)
    let a := f.coeff k / (q k).coeff k
    have hsub : (f - a • q k).degree < k := by
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro j hj
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases hj.eq_or_lt with rfl|hl
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hc).symm
      · rw [coeff_eq_zero_of_degree_lt (p := q k) (by rw [hq]; exact_mod_cast hl),
          (degree_lt_iff_coeff_zero _ _).mp hf j hl, mul_zero, sub_zero]
    obtain ⟨z,hz⟩ := ih _ hsub
    refine ⟨Fin.lastCases (motive := fun _ => ℝ) a z, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.val_castSucc, Fin.lastCases_last, Fin.val_last]
    exact (sub_eq_iff_eq_add.mp hz)

theorem expU {k : ℕ} {f : ℝ[X]} (hf : f.degree < ↑k) :
    ∃ z : Fin k → ℝ, f = ∑ i : Fin k, z i • U ℝ (i.val : ℤ) :=
  expand (fun j => U ℝ (j : ℤ)) (degree_U_natCast ℝ) k f hf

theorem expT {k : ℕ} {f : ℝ[X]} (hf : f.degree < ↑k) :
    ∃ z : Fin k → ℝ, f = ∑ i : Fin k, z i • T ℝ (i.val : ℤ) :=
  expand (fun j => T ℝ (j : ℤ)) (by intro j; simp [degree_T]) k f hf

def ang (j : Fin N) := j.val * (2 * π / N)
def cx (j : Fin N) := cos (ang j)

theorem ang_strict {i j : Fin N} (h : i.val < j.val) : ang i < ang j := by
  have hN := NeZero.pos N
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity : 0 < 2 * π / (N:ℝ))

theorem ang_pos {j : Fin N} (h : 0 < j.val) : 0 < ang j := by
  have hN := NeZero.pos N
  unfold ang
  positivity

theorem ang_lt {j : Fin N} (h : 2*j.val < N) : ang j < π := by
  have hN := NeZero.pos N
  have hh : (2:ℝ)*j.val < N := by exact_mod_cast h
  have hn : (N:ℝ) ≠ 0 := by positivity
  unfold ang
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hh Real.pi_pos]

theorem ang_eq {j : Fin N} (h : 2*j.val = N) : ang j = π := by
  have hN := NeZero.pos N
  have hh : (2:ℝ)*j.val = N := by exact_mod_cast h
  have hn : (N:ℝ) ≠ 0 := by positivity
  unfold ang
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*π) hh]

theorem inj {S : Finset (Fin N)} (hS : ∀ j ∈ S, 2*j.val ≤ N) :
    Set.InjOn cx (↑S : Set (Fin N)) := by
  have hm : ∀ i ∈ S, ang i ∈ Set.Icc 0 π := by
    intro i hi
    constructor
    · unfold ang; positivity
    · rcases (hS i hi).eq_or_lt with h|h
      · exact (ang_eq h).le
      · exact (ang_lt h).le
  intro i hi j hj hij
  have he := Real.strictAntiOn_cos.injOn (hm i hi) (hm j hj) hij
  exact Fin.ext (le_antisymm (le_of_not_gt fun h => (ang_strict h).ne he.symm)
    (le_of_not_gt fun h => (ang_strict h).ne he))

theorem dirsInj {S : Finset (Fin N)} (hS : S ⊆ dirs N) : Set.InjOn cx (↑S : Set (Fin N)) :=
  inj (fun _ hj => (mem_filter.mp (hS hj)).2.2.le)

omit [NeZero N] in
theorem rootDeg (S : Finset (Fin N)) :
    (∏ j ∈ S, (X - C (cx j))).natDegree = S.card := by
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

omit [NeZero N] in
theorem rootEval {S : Finset (Fin N)} {j : Fin N} (hj : j ∈ S) :
    (∏ i ∈ S, (X - C (cx i))).eval (cx j) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hj (by simp)

end Spec
end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

def tr (n : ℕ) (w : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := sumZeroes n (w*f)
  map_add' f g := by
    simp [mul_add, sumZeroes, Finset.sum_add_distrib]
  map_smul' a f := by simp [sumZeroes_smul]

theorem tr_apply (n : ℕ) (w f : ℝ[X]) : tr n w f = sumZeroes n (w*f) := rfl

theorem vanish {n : ℕ} {k : ℤ} (hk : k ≠ 0) (he : k.natAbs < 2*n) :
    sumZeroes n (T ℝ k) = 0 := by
  apply sumZeroes_T_of_not_dvd
  intro hd
  have := Int.natAbs_le_of_dvd_ne_zero hd hk
  omega

def sw (j : ℕ) : ℝ[X] := (1 - X^2) * U ℝ (j:ℤ)

theorem sw_eval (i j : ℕ) (s : ℝ) :
    2 * ((sw i * U ℝ (j:ℤ)).eval (cos s)) =
      (T ℝ ((i:ℤ)-j)).eval (cos s) - (T ℝ ((i:ℤ)+j+2)).eval (cos s) := by
  rw [T_real_cos, T_real_cos]
  have h := Real.sin_sq_add_cos_sq s
  simp only [sw, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  rw [show 1 - cos s ^ 2 = sin s ^ 2 by linarith]
  have h₁ := U_real_cos s (i:ℤ)
  have h₂ := U_real_cos s (j:ℤ)
  rw [show (((i:ℤ)-j:ℤ):ℝ)*s = (((i:ℤ):ℝ)+1)*s - (((j:ℤ):ℝ)+1)*s by
      push_cast; ring,
      show (((i:ℤ)+j+2:ℤ):ℝ)*s = (((i:ℤ):ℝ)+1)*s + (((j:ℤ):ℝ)+1)*s by
      push_cast; ring, Real.cos_sub, Real.cos_add, ← h₁, ← h₂]
  ring

theorem sw_orth {n i j : ℕ} (hi : i+1 < n) (hj : j+1 < n) :
    tr n (sw i) (U ℝ (j:ℤ)) = if i=j then π/2 else 0 := by
  have he : 2 * tr n (sw i) (U ℝ (j:ℤ)) =
      sumZeroes n (T ℝ ((i:ℤ)-j)) - sumZeroes n (T ℝ ((i:ℤ)+j+2)) := by
    simp only [tr_apply, sumZeroes]
    rw [mul_left_comm, Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [sw_eval]
  rw [vanish (n := n) (k := (i:ℤ)+j+2) (by omega) (by omega)] at he
  split
  · next h =>
    subst j
    rw [sub_self, sumZeroes_T_zero (by omega)] at he
    linarith
  · next h =>
    rw [vanish (n := n) (k := (i:ℤ)-j) (by omega) (by omega)] at he
    linarith

theorem mode_at_degree {n j : ℕ} {f : ℝ[X]} (hj : j+1 < n)
    (hf : f.natDegree = j) (hne : f ≠ 0) : tr n (sw j) f ≠ 0 := by
  have hd : f.degree < ↑(j+1 : ℕ) := by
    rw [← natDegree_lt_iff_degree_lt hne]
    omega
  obtain ⟨z,hz⟩ := expU hd
  let a := Fin.last j
  have ht : tr n (sw j) f = z a * (π/2) := by
    rw [hz, map_sum, Finset.sum_eq_single a]
    · rw [map_smul, smul_eq_mul, sw_orth hj (by simp [a]; omega), if_pos (by simp [a])]
    · intro b _ hba
      have hbj : b.val < j := by
        have : b.val ≠ j := fun e => hba (Fin.ext e)
        omega
      rw [map_smul, smul_eq_mul, sw_orth hj (by omega), if_neg (by omega), mul_zero]
    · simp
  rw [ht]
  apply mul_ne_zero _ (by positivity)
  intro ha
  have hc : f.coeff j ≠ 0 := by
    rw [← hf, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  apply hc
  change (lcoeff ℝ j) f = 0
  rw [hz, map_sum]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : b=a
  · rw [h, ha, zero_smul, map_zero]
  · change coeff (z b • U ℝ (b.val:ℤ)) j = 0
    apply coeff_eq_zero_of_degree_lt
    refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
    rw [degree_U_natCast]
    have : b.val ≠ j := fun e => h (Fin.ext e)
    exact_mod_cast (show b.val < j by omega)


private def grid (n i : ℕ) := (2*(i:ℝ)+1)/(2*n)*π

private theorem grid_pos {n i : ℕ} (hi : i < n) : grid n i ∈ Set.Ioo 0 π := by
  have hn : 0 < n := by omega
  unfold grid
  constructor
  · positivity
  · have h : (2*(i:ℝ)+1)/(2*n) < 1 := by
      rw [div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)), one_mul]
      exact_mod_cast (show 2*i+1<2*n by omega)
    exact (mul_lt_mul_of_pos_right h Real.pi_pos).trans_eq (one_mul _)

private theorem grid_inj (n : ℕ) : Function.Injective fun i : Fin n => cos (grid n i.val) := by
  intro i j h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he := Real.strictAntiOn_cos.injOn
    (Set.Ioo_subset_Icc_self (grid_pos i.isLt)) (Set.Ioo_subset_Icc_self (grid_pos j.isLt)) h
  unfold grid at he
  have hi := (div_left_inj' (by positivity : (2:ℝ)*n ≠ 0)).mp
    (mul_right_cancel₀ Real.pi_ne_zero he)
  exact Fin.ext (by exact_mod_cast (show (i.val:ℝ)=j.val by linarith))

theorem tr_positive {n : ℕ} {f w : ℝ[X]} (hn : f.natDegree < n) (hne : f ≠ 0)
    (hw : ∀ s ∈ Set.Ioo 0 π, 0 < w.eval (cos s)) : 0 < tr n w (f^2) := by
  have hpos : 0<n := by omega
  have hex : ∃ i : Fin n, f.eval (cos (grid n i.val)) ≠ 0 := by
    by_contra! hs
    exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
      (grid_inj n) hs (by simpa))
  rw [tr_apply, sumZeroes]
  refine mul_pos (by positivity) (Finset.sum_pos' ?_ ?_)
  · intro i hi
    rw [eval_mul, eval_pow]
    exact mul_nonneg (hw _ (grid_pos (mem_range.mp hi))).le (sq_nonneg _)
  · obtain ⟨i,hi⟩ := hex
    refine ⟨i, mem_range.mpr i.isLt, ?_⟩
    rw [eval_mul, eval_pow]
    exact mul_pos (hw _ (grid_pos i.isLt)) (sq_pos_of_ne_zero hi)

end Spec
end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

def seed (h : Bool) : ℝ[X] := if h then 1 + X else 1

def functional (h : Bool) (m : ℕ) (i : Fin (m+5)) : ℝ[X] →ₗ[ℝ] ℝ :=
  tr (m+5) (if i.val < m+4 then sw i.val else seed h)

/-- A functional is supported on a set if every low-degree polynomial vanishing
there is annihilated. -/
def Supp (h : Bool) (m : ℕ) (i : Fin (m+5)) (S : Finset (Fin N)) : Prop :=
  ∀ p : ℝ[X], p.degree < ↑(m+4 : ℕ) → (∀ j ∈ S, p.eval (cx j) = 0) →
    functional h m i p = 0

theorem deg_lt {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) : p.degree < ↑n :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)

private theorem u_nonzero (j : ℕ) : U ℝ (j:ℤ) ≠ 0 := by
  intro he
  have hd := degree_U_natCast ℝ j
  rw [he, degree_zero] at hd
  simp at hd

omit [NeZero N] in
theorem supp_bound {h : Bool} {m : ℕ} {i : Fin (m+5)} {S : Finset (Fin N)}
    (hs : Supp h m i S) : m+4 ≤ 3 * S.card := by
  by_contra! hsmall
  let p := ∏ j ∈ S, (X-C (cx j))
  have pd : p.natDegree = S.card := rootDeg S
  have pne : p ≠ 0 := (monic_prod_X_sub_C cx S).ne_zero
  have pe : ∀ j ∈ S, p.eval (cx j) = 0 := fun j hj => rootEval hj
  by_cases hi : i.val < m+4
  · have em : functional h m i = tr (m+5) (sw i.val) := by simp [functional,hi]
    by_cases hc : S.card ≤ i.val
    · let q : ℝ[X] := p * X^(i.val-S.card)
      have qne : q ≠ 0 := mul_ne_zero pne (pow_ne_zero _ X_ne_zero)
      have qd : q.natDegree = i.val := by
        unfold q
        rw [natDegree_mul pne (pow_ne_zero _ X_ne_zero), natDegree_X_pow, pd]
        omega
      have he := hs q (deg_lt (by omega)) (by intro j hj; simp [q,pe j hj])
      rw [em] at he
      exact mode_at_degree (by omega) qd qne he
    · let u := U ℝ (i.val:ℤ)
      have hu : u.natDegree = i.val := natDegree_U_natCast ℝ i.val
      have hq : (p^2 * u).natDegree < m+4 := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_pow, pd, hu]
        omega
      have he := hs (p^2*u) (deg_lt hq) (by intro j hj; simp [pe j hj])
      have qp := tr_positive (n := m+5) (f := p*u) (w := 1-X^2)
        (lt_of_le_of_lt natDegree_mul_le (by omega)) (mul_ne_zero pne (u_nonzero _))
        (by
          intro s hs'
          simp only [eval_sub, eval_one, eval_pow, eval_X]
          rw [show 1-cos s ^ 2 = sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
          exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hs'.1 hs'.2))
      rw [em,tr_apply] at he
      rw [tr_apply, show (1-X^2)*(p*u)^2 = sw i.val * (p^2*u) by unfold sw u; ring] at qp
      exact qp.ne' he
  · have em : functional h m i = tr (m+5) (seed h) := by simp [functional,hi]
    have qd : (p^2).natDegree < m+4 := by rw [natDegree_pow, pd]; omega
    have he := hs (p^2) (deg_lt qd) (by intro j hj; simp [pe j hj])
    rw [em] at he
    apply (tr_positive (n := m+5) (by omega) pne (w := seed h) ?_).ne' he
    intro s hs'
    have hc := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hs')
      (by exact ⟨Real.pi_pos.le, le_rfl⟩ : π ∈ Set.Icc 0 π) hs'.2
    rw [Real.cos_pi] at hc
    cases h <;> simp [seed]
    linarith

theorem supp_inter {h : Bool} {m : ℕ} {i : Fin (m+5)} {S D : Finset (Fin N)}
    (ha : Supp h m i S) (hb : Supp h m i D) (hin : S ∪ D ⊆ dirs N)
    (hu : (S ∪ D).card ≤ m+4) : Supp h m i (S ∩ D) := by
  intro p hp hv
  let r := fun j => if j ∈ S then p.eval (cx j) else (0:ℝ)
  let q := Lagrange.interpolate (S ∪ D) cx r
  have injU := dirsInj hin
  have qd : q.degree < ↑(m+4 : ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt r injU) (by exact_mod_cast hu)
  have qe : ∀ j ∈ S ∪ D, q.eval (cx j) = r j := fun j hj =>
    Lagrange.eval_interpolate_at_node r injU hj
  have hq := hb q qd (by
    intro j hj
    rw [qe j (mem_union_right _ hj)]
    by_cases hj' : j ∈ S
    · simp [r,hj',hv j (mem_inter.mpr ⟨hj',hj⟩)]
    · simp [r,hj'])
  have hdiff := ha (p-q) (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp qd)) (by
    intro j hj
    rw [eval_sub, qe j (mem_union_left _ hj)]
    simp [r,hj])
  simpa [map_sub,hq] using hdiff

end Spec
open Spec

variable {N : ℕ} [NeZero N]

/-- Minimal supporting sets for the spectral tests. -/
def specCore (h : Bool) (m : ℕ) (i : Fin (m+5)) (C : Finset (Fin N)) : Prop :=
  C ⊆ dirs N ∧ Supp h m i C ∧ ∀ D ⊆ C, Supp h m i D → C ⊆ D

omit [NeZero N] in
theorem specCore_size {h : Bool} {m : ℕ} {i : Fin (m+5)} {C : Finset (Fin N)}
    (ha : specCore h m i C) : m + 4 ≤ 3 * C.card :=
  supp_bound ha.2.1

theorem specCore_unique {h : Bool} {m : ℕ} {i : Fin (m+5)} {C D : Finset (Fin N)}
    (ha : specCore h m i C) (hb : specCore h m i D)
    (hu : (C ∪ D).card ≤ m + 4) : C = D := by
  have hi := supp_inter ha.2.1 hb.2.1 (union_subset ha.1 hb.1) hu
  exact Finset.Subset.antisymm
    ((ha.2.2 _ inter_subset_left hi).trans inter_subset_right)
    ((hb.2.2 _ inter_subset_right hi).trans inter_subset_left)

omit [NeZero N] in
theorem specWitness {h : Bool} {m : ℕ} {i : Fin (m+5)} {B : Finset (Fin N)}
    (hB : B ⊆ dirs N) (hg : ∀ C ⊆ B, ¬specCore h m i C) :
    ∃ p : ℝ[X], p.degree < ↑(m+4 : ℕ) ∧ (∀ j ∈ B, p.eval (cx j) = 0) ∧
      functional h m i p ≠ 0 := by
  classical
  by_contra! hbad
  have hn : (B.powerset.filter (Supp h m i)).Nonempty :=
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hbad⟩⟩
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hn
  obtain ⟨hsub,hann⟩ := mem_filter.mp hs
  have hSB := mem_powerset.mp hsub
  apply hg S hSB
  refine ⟨hSB.trans hB, hann, ?_⟩
  intro D hd hs'
  have hle := hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hd.trans hSB),hs'⟩)
  exact (Finset.eq_of_subset_of_card_le hd hle).symm.subset

end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem add_conditions {ι : Type} (s : Finset ι) (L : ι → ℝ[X] →ₗ[ℝ] ℝ)
    (B : Finset (Fin N)) (K : ℕ)
    (hw : ∀ i ∈ s, ∃ f : ℝ[X], f.degree < ↑K ∧ (∀ j ∈ B, f.eval (cx j) = 0) ∧ L i f ≠ 0) :
    ∃ f : ℝ[X], f.degree < ↑K ∧ (∀ j ∈ B, f.eval (cx j) = 0) ∧ ∀ i ∈ s, L i f ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨g,hg,hgB,hga⟩ := hw a (mem_insert_self _ _)
    obtain ⟨f,hf,hfB,hfs⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    let bad := (insert a s).image fun i => -(L i f) / L i g
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨f+t • g, lt_of_le_of_lt (degree_add_le _ _)
      (max_lt hf ((degree_smul_le _ _).trans_lt hg)), ?_, ?_⟩
    · intro j hj
      simp [hfB j hj,hgB j hj]
    intro i hi he
    rw [map_add, map_smul, smul_eq_mul] at he
    by_cases h : L i g = 0
    · rw [h,mul_zero,add_zero] at he
      rcases mem_insert.mp hi with rfl|hi'
      · exact hga h
      · exact hfs i hi' he
    · apply ht
      exact mem_image.mpr ⟨i,hi,(eq_div_iff h |>.mpr (by linarith)).symm⟩

theorem witness_poly {B : Finset (Fin N)} {h : Bool} (hB : B ⊆ dirs N)
    (hg : ∀ i : Fin (B.card+5), ∀ C ⊆ B, ¬specCore h B.card i C) :
    ∃ p : ℝ[X], p.degree < ↑(B.card+4 : ℕ) ∧ (∀ j ∈ B, p.eval (cx j) = 0) ∧
      (∀ j ∈ dirs N \ B, p.eval (cx j) ≠ 0) ∧
      ∀ i : Fin (B.card+4), tr (B.card+5) (sw i.val) p ≠ 0 := by
  classical
  let V := Fin (B.card+4) ⊕ ↥(dirs N \ B)
  let L : V → ℝ[X] →ₗ[ℝ] ℝ := Sum.elim
    (fun i => tr (B.card+5) (sw i.val)) (fun j => Polynomial.leval (cx j.val))
  have hw : ∀ i ∈ (univ : Finset V), ∃ p : ℝ[X], p.degree < ↑(B.card+4 : ℕ) ∧
      (∀ j ∈ B, p.eval (cx j) = 0) ∧ L i p ≠ 0 := by
    intro i _
    cases i with
    | inl i =>
      have hh := specWitness hB (hg i.castSucc)
      simp only [functional,Fin.val_castSucc,if_pos i.isLt] at hh
      exact hh
    | inr j =>
      refine ⟨∏ i ∈ B, (X-C (cx i)), deg_lt (by rw [rootDeg]; omega),
        fun i hi => rootEval hi, ?_⟩
      change (∏ i ∈ B, (X-C (cx i))).eval (cx j.val) ≠ 0
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i hi
      rw [eval_sub,eval_X,eval_C]
      apply sub_ne_zero.mpr
      intro he
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp j.property
      exact hj' ((dirsInj (Subset.refl (dirs N)) hj (hB hi) he).symm ▸ hi)
  obtain ⟨p,hp,hpB,hne⟩ := add_conditions _ L B _ hw
  exact ⟨p,hp,hpB,fun j hj => hne (.inr ⟨j,hj⟩) (mem_univ _),
    fun i => hne (.inl i) (mem_univ _)⟩

theorem modes_ne {K : ℕ} {p : ℝ[X]} {z : Fin K → ℝ}
    (hz : p = ∑ i : Fin K, z i • U ℝ (i.val:ℤ))
    (hne : ∀ i : Fin K, tr (K+1) (sw i.val) p ≠ 0) (i : Fin K) : z i ≠ 0 := by
  intro h
  apply hne i
  rw [hz,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,smul_eq_mul,sw_orth (by omega) (by omega)]
  by_cases he : i=j
  · rw [← he,h,zero_mul]
  · rw [if_neg (show i.val ≠ j.val from fun eq => he (Fin.ext eq)),mul_zero]

end Spec
end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

def vec (K : ℕ) (j : Fin N) (i : Fin K) :=
  (U ℝ (i.val:ℤ)).eval (cx j) * sin (ang j)

def rows (R : Finset (Fin N)) {K : ℕ} (z : Fin K → ℝ) :
    (Fin K → ℝ) →ₗ[ℝ] (↥R → ℝ) where
  toFun u b := ∑ i : Fin K, (2*z i*(T ℝ ((i.val+1:ℕ):ℤ)).eval (cx b.val)) * u i
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    ext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem indep {K : ℕ} (S : Finset (Fin N)) (hS : S ⊆ dirs N) (hs : S.card ≤ K) :
    LinearIndependent ℝ (fun j : ↥S => vec K j.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let r := fun a : Fin N => if a = j.val then (1:ℝ) else 0
  have hi := dirsInj hS
  let p := Lagrange.interpolate S cx r
  have hp : p.degree < ↑K :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hi) (by exact_mod_cast hs)
  have he : ∀ a : ↥S, p.eval (cx a.val) = if a = j then 1 else 0 := by
    intro a
    rw [show p.eval (cx a.val) = r a.val from Lagrange.eval_interpolate_at_node r hi a.property]
    simp [r]
  obtain ⟨z,hz⟩ := expU hp
  have hz' (a : ↥S) : (∑ i : Fin K, z i * vec K a.val i) = p.eval (cx a.val) * sin (ang a.val) := by
    rw [hz,eval_finsetSum,Finset.sum_mul]
    simp [vec,mul_assoc]
  have hh : (∑ a : ↥S, g a * (p.eval (cx a.val) * sin (ang a.val))) = 0 := by
    simp_rw [← hz',Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro i _
    have h := congrFun hg i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h
    calc
      _ = z i * ∑ a : ↥S, g a * vec K a.val i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = 0 := by rw [h,mul_zero]
  rw [Finset.sum_eq_single j] at hh
  · rw [he j, if_pos rfl, one_mul] at hh
    obtain ⟨hl,hu⟩ := (mem_filter.mp (hS j.property)).2
    exact (mul_eq_zero.mp hh).resolve_right
      (Real.sin_pos_of_pos_of_lt_pi (ang_pos hl) (ang_lt hu)).ne'
  · intro a _ ha
    rw [he a,if_neg ha,zero_mul,mul_zero]
  · simp

private theorem t_coeff_zero {K : ℕ} {f : ℝ[X]} (ht : tr (K+1) 1 f = 0)
    {v : Fin (K+1) → ℝ} (hv : f = ∑ i : Fin (K+1), v i • T ℝ (i.val:ℤ)) :
    v 0 = 0 := by
  rw [hv,map_sum,Finset.sum_eq_single (0:Fin (K+1))] at ht
  · rw [map_smul, smul_eq_mul,tr_apply, one_mul] at ht
    simp only [Fin.val_zero,Nat.cast_zero,sumZeroes_T_zero (Nat.succ_ne_zero _)] at ht
    exact (mul_eq_zero.mp ht).resolve_right Real.pi_ne_zero
  · intro i _ hi
    rw [map_smul, smul_eq_mul,tr_apply,one_mul,vanish _ _,mul_zero]
    · intro e
      apply hi
      exact Fin.ext (by simpa using e)
    · simp
      omega
  · simp

theorem full_rows {R : Finset (Fin N)} {K : ℕ} {z : Fin K → ℝ}
    (hR : ∀ b ∈ R, 2*b.val ≤ N) (hcard : R.card ≤ K)
    (hw : ∃ f : ℝ[X], f.degree < ↑(K+1 : ℕ) ∧ (∀ b ∈ R, f.eval (cx b)=0)
      ∧ tr (K+1) 1 f ≠ 0) (hz : ∀ i, z i ≠ 0) : Function.Surjective (rows R z) := by
  classical
  obtain ⟨f,hf,hfR,hne⟩ := hw
  intro g
  let r := fun a : Fin N => if h : a ∈ R then g ⟨a,h⟩ else 0
  have hi := inj hR
  let p := Lagrange.interpolate R cx r
  let c := tr (K+1) 1 p / tr (K+1) 1 f
  let q := p - c • f
  have hp : p.degree < ↑(K+1 : ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hi) (by exact_mod_cast (show R.card ≤ K+1 by omega))
  have hq : q.degree < ↑(K+1 : ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp ((degree_smul_le _ _).trans_lt hf))
  have he : ∀ b : ↥R, q.eval (cx b.val) = g b := by
    intro b
    have hs : p.eval (cx b.val) = r b.val := Lagrange.eval_interpolate_at_node r hi b.property
    simp [q,hs,hfR b.val b.property,r,b.property]
  have ht : tr (K+1) 1 q = 0 := by
    simp only [q,map_sub,map_smul,smul_eq_mul,c,div_mul_cancel₀ _ hne,sub_self]
  obtain ⟨v,hv⟩ := expT hq
  have hv₀ := t_coeff_zero ht hv
  refine ⟨fun i => v i.succ / (2*z i), ?_⟩
  ext b
  rw [← he, hv, eval_finsetSum, Fin.sum_univ_succ]
  simp only [hv₀,zero_smul,eval_zero,zero_add]
  change (∑ i : Fin K, (2*z i*(T ℝ ((i.val+1:ℕ):ℤ)).eval (cx b.val)) *
    (v i.succ / (2*z i))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_smul,smul_eq_mul,Fin.val_succ]
  have h := hz i
  field_simp

theorem row_witness {B R : Finset (Fin N)} (h : Bool) (hB : B ⊆ dirs N)
    (hR : ∀ b ∈ R, b ∈ B ∨ (h = true ∧ 2*b.val=N))
    (hg : ∀ i : Fin (B.card+5), ∀ C ⊆ B, ¬specCore h B.card i C) :
    ∃ f : ℝ[X], f.degree < ↑(B.card+5 : ℕ) ∧ (∀ b ∈ R, f.eval (cx b) = 0)
      ∧ tr (B.card+5) 1 f ≠ 0 := by
  obtain ⟨p,hp,hpB,hne⟩ := specWitness hB (hg (Fin.last (B.card+4)))
  refine ⟨seed h * p, ?_, ?_, ?_⟩
  · by_cases hzero : p=0
    · exfalso; apply hne; rw [hzero,map_zero]
    apply deg_lt
    have hs : (seed h).natDegree ≤ 1 := by
      cases h
      · simp [seed]
      · simpa [seed] using (natDegree_add_le (1:ℝ[X]) X)
    have hd := (natDegree_lt_iff_degree_lt hzero).mpr hp
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  · intro b hb
    rw [eval_mul]
    rcases hR b hb with h'|⟨rfl,h'⟩
    · rw [hpB b h',mul_zero]
    · simp [seed,cx,ang_eq h']
  · simpa [functional,tr_apply] using hne

end Spec
end Crystal
end
end

section
noncomputable section
open Finset Polynomial Polynomial.Chebyshev Real
namespace Crystal
namespace Spec
variable {N : ℕ} [NeZero N]

private theorem neg_ang (j : Fin N) :
    cos (ang (-j)) = cos (ang j) ∧ sin (ang (-j)) = -sin (ang j) := by
  by_cases hj : j=0
  · simp [hj,ang]
  have hN := NeZero.pos N
  have he : ang (-j) = 2*π-ang j := by
    unfold ang
    rw [Fin.val_neg,if_neg hj,Nat.cast_sub j.isLt.le]
    field_simp
  rw [he,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  exact ⟨rfl,rfl⟩

private theorem add_ang (b j : Fin N) :
    cos (ang (b+j)) = cos (ang b + ang j) ∧ sin (ang (b+j)) = sin (ang b + ang j) := by
  have hN := NeZero.pos N
  by_cases h : N ≤ b.val+j.val
  · have he : ang (b+j) = ang b + ang j - 2*π := by
      unfold ang
      rw [Fin.val_add_eq_ite,if_pos h,Nat.cast_sub h,Nat.cast_add]
      field_simp
    rw [he,Real.cos_sub_two_pi,Real.sin_sub_two_pi]
    exact ⟨rfl,rfl⟩
  · have he : ang (b+j) = ang b + ang j := by
      unfold ang
      rw [Fin.val_add_eq_ite,if_neg h,Nat.cast_add,add_mul]
    rw [he]
    exact ⟨rfl,rfl⟩

def profile (p : ℝ[X]) (j : Fin N) := p.eval (cx j) * sin (ang j)

private theorem eval_add (p : ℝ[X]) (b j : Fin N) :
    profile p (b+j) = p.eval (cos (ang b + ang j))*sin (ang b + ang j) := by
  unfold profile cx
  rw [(add_ang b j).1,(add_ang b j).2]

private theorem eval_sub' (p : ℝ[X]) (b j : Fin N) :
    profile p (b-j) = p.eval (cos (ang b - ang j))*sin (ang b - ang j) := by
  rw [sub_eq_add_neg,eval_add,Real.cos_add,Real.sin_add,(neg_ang j).1,(neg_ang j).2,
    Real.cos_sub,Real.sin_sub]
  ring_nf

theorem matrix_eq {R : Finset (Fin N)} {K : ℕ} {z : Fin K → ℝ} {p : ℝ[X]}
    (hp : p = ∑ i : Fin K, z i • U ℝ (i.val:ℤ)) (j : Fin N) (b : ↥R) :
    rows R z (vec K j) b = profile p (b.val+j) - profile p (b.val-j) := by
  rw [eval_add,eval_sub',hp,eval_finsetSum,eval_finsetSum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  change (∑ i : Fin K, 2*z i*(T ℝ ((i.val+1:ℕ):ℤ)).eval (cx b.val)*vec K j i) = _
  apply Finset.sum_congr rfl
  intro i _
  unfold vec cx
  rw [T_real_cos, U_real_cos, eval_smul,eval_smul,smul_eq_mul,smul_eq_mul,
    mul_assoc (z i) _ (sin (ang b.val+ang j)),mul_assoc (z i) _ (sin (ang b.val-ang j)),
    U_real_cos,U_real_cos,mul_add,mul_sub,Real.sin_add,Real.sin_sub]
  push_cast
  ring

omit [NeZero N] in
theorem rows_card {B R : Finset (Fin N)} {h : Bool}
    (hR : ∀ b ∈ R, b ∈ B ∨ (h = true ∧ 2*b.val=N)) : R.card ≤ B.card+4 := by
  by_cases hall : R ⊆ B
  · have := card_le_card hall
    omega
  · obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp hall
    have hh := ((hR b hb).resolve_left hb').2
    have hr : R ⊆ insert b B := by
      intro i hi
      rcases hR i hi with hv | ⟨_,hv⟩
      · exact mem_insert_of_mem hv
      · exact mem_insert.mpr (Or.inl (Fin.ext (by omega)))
    have := card_le_card hr
    rw [card_insert_of_notMem hb'] at this
    omega

end Spec

open Spec
variable {N : ℕ} [NeZero N]

/-- A generic polynomial in a window four modes wider than the number of empty pairs
gives a surjective left factor and independent right columns on every short set. -/
theorem spectrum {B R : Finset (Fin N)} (h : Bool) (hB : B ⊆ dirs N)
    (hBR : B ⊆ R) (hR : ∀ b ∈ R, b ∈ B ∨ (h = true ∧ 2*b.val=N))
    (hg : ∀ i : Fin (B.card+5), ∀ C ⊆ B, ¬specCore h B.card i C) :
    ∃ y : Fin N → ℝ, (∀ j, y (-j) = -y j) ∧ (∀ j ∈ B, y j = 0) ∧
      (∀ j ∈ dirs N \ B, y j ≠ 0) ∧
      ∃ (A : (Fin (B.card+4) → ℝ) →ₗ[ℝ] (↥R → ℝ)) (v : Fin N → Fin (B.card+4) → ℝ),
        Function.Surjective A ∧
        (∀ j b, A (v j) b = y (b.val+j) - y (b.val-j)) ∧
        (∀ S : Finset (Fin N), S ⊆ dirs N → S.card ≤ B.card+4 →
          LinearIndependent ℝ (fun j : ↥S => v j.val)) := by
  have _h := hBR
  obtain ⟨p,hp,hpB,hpD,hne⟩ := witness_poly hB hg
  obtain ⟨z,hz⟩ := expU hp
  refine ⟨profile p,?_,?_,?_,Spec.rows R z,vec _,?_,matrix_eq hz,indep⟩
  · intro j
    simp [profile,cx,(neg_ang j).1,(neg_ang j).2]
  · intro j hj
    simp [profile,hpB j hj]
  · intro j hj
    obtain ⟨hl,hu⟩ := (mem_filter.mp (mem_sdiff.mp hj).1).2
    exact mul_ne_zero (hpD j hj)
      (Real.sin_pos_of_pos_of_lt_pi (ang_pos hl) (ang_lt hu)).ne'
  · apply full_rows _ (rows_card hR) (row_witness h hB hR hg) (modes_ne hz hne)
    intro b hb
    rcases hR b hb with h'|⟨_,h'⟩
    · exact (mem_filter.mp (hB h')).2.2.le
    · exact h'.le

end Crystal
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace Crystal

private theorem combine_bad {ι : Type} (S : Finset ι) (f : ι → ℕ) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q]
    {k V : ℕ} (hp : k*(S.filter P).card ≤ S.card)
    (hq : k*(S.filter Q).card ≤ S.card) (hf : ∀ i ∈ S, f i ≤ V)
    (hg : ∀ i ∈ S, ¬P i → ¬Q i → k*f i ≤ V) :
    k*(∑ i ∈ S, f i) ≤ 3*(S.card * V) := by
  calc
    _ = ∑ i ∈ S, k*f i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ S, (V + (if P i then k*V else 0) + (if Q i then k*V else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Nat.mul_le_mul_left k (hf i hi)
      by_cases h₁ : P i
      · rw [if_pos h₁]
        omega
      by_cases h₂ : Q i
      · rw [if_pos h₂]
        omega
      simpa [h₁,h₂] using hg i hi h₁ h₂
    _ = S.card*V + k*(S.filter P).card * V + k*(S.filter Q).card * V := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      simp only [sum_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      have := Nat.mul_le_mul_right V hp
      have := Nat.mul_le_mul_right V hq
      omega

private theorem combine_linear {k L d a v : ℕ}
    (hL : 0 < L) (ha : 4*k*a ≤ L*(d-a+1))
    (hv : L*(d-a+1)*v ≤ 4*a*d.choose a) :
    k*v ≤ d.choose a := by
  apply Nat.le_of_mul_le_mul_left (c := L*(d-a+1)) _ (by positivity)
  calc
    _ = k*(L*(d-a+1)*v) := by ring
    _ ≤ k*(4*a*d.choose a) := Nat.mul_le_mul_left _ hv
    _ = 4*k*a*d.choose a := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem regular_all : ∀ k : ℕ, 8 ≤ k →
    ∃ N0, ∀ (N : ℕ) [NeZero N], N0 ≤ N → Regular N k := by
  intro k hk
  let J := 32*k
  let L := 8*J*k
  have hJ : 8 ≤ J := by unfold J; omega
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨u,hu⟩ := isolated L J hL hJ
  obtain ⟨v,hv⟩ := coreBound J
  refine ⟨max u v, ?_⟩
  intro N inst hN H hH h0 m a hm ha hsum hm8 hden hd hratio
  let h := decide ((ends N \ H).Nonempty)
  let S := (dirs N).powersetCard m
  let V := ((dirs N).card-m).choose a
  let f := fun B : Finset (Fin N) =>
    (((dirs N \ B).powersetCard a).filter fun A => ¬Good B (rows H B) A).card
  have hp := hu N (le_trans (le_max_left _ _) hN) m hm hden hd
  have hq := hv N (le_trans (le_max_right _ _) hN) m hm hden hm8 hd
    (specCore h m) specCore_size specCore_unique
  change k*(∑ B ∈ S, f B) ≤ 3*((dirs N).card.choose m * V)
  rw [← Finset.card_powersetCard]
  refine (Nat.mul_le_mul_right _ (show k ≤ J by unfold J; omega)).trans
    (combine_bad S f (fun B => ¬PivotFree B L) (coreBad (specCore h m)) hp hq ?_ ?_)
  · intro B hB
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hB
    apply (Finset.card_filter_le _ _).trans
    rw [card_powersetCard,card_sdiff_of_subset hsub,hcard]
  intro B hB hfree hcore
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hB
  have hBR : B ⊆ rows H B := subset_union_left
  have hR : ∀ b ∈ rows H B, b ∈ B ∨ (h = true ∧ 2*b.val=N) := by
    intro b hb
    rcases mem_union.mp hb with h'|h'
    · exact Or.inl h'
    obtain ⟨hf,hbH⟩ := mem_sdiff.mp h'
    have hn : (ends N \ H).Nonempty := ⟨b,h'⟩
    refine Or.inr ⟨decide_eq_true hn, ?_⟩
    rcases fixed_val.mp hf with rfl|he
    · exact False.elim (hbH h0)
    exact he
  have har : a ≤ (rows H B).card := by
    have hdis : Disjoint B (ends N \ H) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact dir_moved (hsub hi) (mem_sdiff.mp hi').1
    rw [rows,card_union_of_disjoint hdis,card_sdiff_of_subset hH,hcard]
    omega
  have has : a ≤ (dirs N \ B).card := by
    rw [card_sdiff_of_subset hsub,hcard]
    exact ha
  have hspf : PivotFree B L := Classical.byContradiction hfree
  have hs := spectrum h hsub hBR hR (by
    rw [hcard]
    intro i C hc hi
    exact hcore ⟨i,C,hc,hi⟩)
  have hh := linearBound hsub hBR har has hspf hs
  rw [card_sdiff_of_subset hsub,hcard] at hh
  exact combine_linear hL hratio hh

end Crystal
end
end

section
noncomputable section
open Finset Filter Topology
open scoped Classical
open OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half

namespace Crystal
namespace Iso
variable {N : ℕ} [NeZero N]

def move (a : Fin N) (T : Finset (Fin N)) := T.image (fun x => x+a)

theorem move_mem {a j : Fin N} {T : Finset (Fin N)} :
    j ∈ move a T ↔ j-a ∈ T := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using hx
  · intro h
    exact mem_image.mpr ⟨j-a,h,sub_add_cancel _ _⟩

omit [NeZero N] in
theorem move_card (a : Fin N) (T : Finset (Fin N)) :
    (move a T).card = T.card :=
  card_image_of_injOn fun _ _ _ _ h => add_right_cancel h

theorem move_inj (a : Fin N) : Function.Injective (move a) := by
  intro T U h
  ext i
  have ht : i+a ∈ move a T ↔ i+a ∈ move a U := by rw [h]
  simpa only [move_mem,add_sub_cancel_right] using ht

theorem move_good {a : Fin N} {T : Finset (Fin N)} (hu : IsNonsingular (move (-a) T)) :
    IsNonsingular T := by
  obtain ⟨x,hx,hinj⟩ := hu
  refine ⟨fun i => x (i-a), ?_, ?_⟩
  · intro i hi
    exact hx _ (by simpa only [move_mem,sub_neg_eq_add,sub_add_cancel] using hi)
  · intro h hh he
    let g : Fin N → ℝ := fun i => h (i+a)
    have hg : ∀ i, i ∉ move (-a) T → g i = 0 := by
      intro i hi
      exact hh _ (by simpa only [move_mem,sub_neg_eq_add] using hi)
    have hg0 : derivative x g = 0 := by
      funext v
      have ha := congrFun he v
      let f := fun i : Fin N => h i * x (i-v-a) + x (i-a) * h (i-v)
      change (∑ i, f i) = 0 at ha
      rw [← Equiv.sum_comp (Equiv.addRight a) f] at ha
      change ∑ i, (g i*x (i-v)+x i*g (i-v)) = 0
      apply Eq.trans _ ha
      refine sum_congr rfl fun i _ => ?_
      change (h (i+a) * x (i-v)+x i*h (i-v+a)) =
        (h (i+a)*x (i+a-v-a)+x (i+a-a)*h (i+a-v))
      rw [show i+a-v-a=i-v by abel,add_sub_cancel_right,show i+a-v=i-v+a by abel]
    have hz := hinj g hg hg0
    funext i
    have hs := congrFun hz (i-a)
    simpa only [g,sub_add_cancel,Pi.zero_apply] using hs

omit [NeZero N] in
private theorem mark_sum (u : Finset (Finset (Fin N))) {t : ℕ}
    (ht : ∀ T ∈ u, T.card = t) :
    (∑ a : Fin N, (u.filter fun T => a ∈ T).card) = u.card * t := by
  simp only [card_filter]
  rw [sum_comm]
  have he : ∀ T ∈ u, (∑ a : Fin N, if a ∈ T then 1 else 0) = t := by
    intro T hT
    simpa using ht T hT
  rw [sum_congr rfl he,sum_const,smul_eq_mul]

theorem marked_all {k t : ℕ} (hk : 8 ≤ k) (hn : 400*k ≤ N) (hreg : Regular N k)
    (ht : t ≤ N/2+1) (ht0 : 0 < t)
    (himp : ∀ T : Finset (Fin N), 0 ∈ T → ¬ missed T → IsNonsingular T) :
    k * (((univ : Finset (Fin N)).powersetCard t).filter
      (fun T => ¬ IsNonsingular T)).card ≤ 6 * N.choose t := by
  let X := (univ : Finset (Fin N)).powersetCard t
  let bad := X.filter (fun T => ¬IsNonsingular T)
  have hX : ∀ T ∈ X, T.card = t := fun T hT => (mem_powersetCard.mp hT).2
  have hB : ∀ T ∈ bad, T.card = t := fun T hT => hX T (mem_filter.mp hT).1
  have key : ∀ a : Fin N, k * (bad.filter (fun T => a ∈ T)).card ≤
      6 * (X.filter (fun T => a ∈ T)).card := by
    intro a
    have hu : (bad.filter (fun T => a ∈ T)).card ≤ ((marked N t).filter missed).card := by
      apply card_le_card_of_injOn (move (-a)) _ (move_inj _).injOn
      intro T hT
      obtain ⟨hts,ha⟩ := mem_filter.mp hT
      obtain ⟨hx,hnsg⟩ := mem_filter.mp hts
      have hm : 0 ∈ move (-a) T := by simpa only [move_mem,sub_neg_eq_add,zero_add] using ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (move_card _ _).trans (hX T hx)⟩,hm⟩,by
        by_contra hn'
        exact hnsg (move_good (himp _ hm hn'))⟩
    have hv : (marked N t).card ≤ (X.filter (fun T => a ∈ T)).card := by
      apply card_le_card_of_injOn (move a) _ (move_inj _).injOn
      intro T hT
      obtain ⟨hts,ha⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (move_card _ _).trans (hX T hts)⟩,by simpa only [move_mem,sub_self] using ha⟩
    exact (Nat.mul_le_mul_left k hu).trans
      ((marked_bound hk hn hreg ht).trans (Nat.mul_le_mul_left _ hv))
  have hh := sum_le_sum (s:=univ) (fun a _ => key a)
  rw [← mul_sum,← mul_sum,mark_sum bad hB,mark_sum X hX,← mul_assoc,← mul_assoc] at hh
  have hh' := Nat.le_of_mul_le_mul_right hh ht0
  rw [show X.card = N.choose t by simp [X]] at hh'
  exact hh'

end Iso

theorem finalLimit
    (hreg : ∀ k : ℕ, 8 ≤ k → ∃ N0, ∀ (N : ℕ) [NeZero N], N0 ≤ N → Regular N k)
    (himp : ∀ (N : ℕ) [NeZero N] (T : Finset (Fin N)), 0 ∈ T → ¬ missed T → IsNonsingular T) :
    ∀ t : ℕ → ℕ, (∀ N, 2 ≤ N → 1 ≤ t N ∧ t N ≤ N / 2 + 1) →
      Tendsto (fun N => probability N (t N)) atTop (𝓝 1) := by
  intro t ht
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (6/ε)
  let k := j+8
  have hk : 8 ≤ k := by omega
  have hke : 6 < (k:ℝ)*ε := by
    apply (div_lt_iff₀ hε).mp
    exact hj.trans_le (Nat.cast_le.mpr (by omega))
  obtain ⟨N0,hg⟩ := hreg k hk
  refine eventually_atTop.mpr ⟨N0+400*k+2,?_⟩
  intro N hN
  have hn : 2 ≤ N := by omega
  let nz : NeZero N := ⟨by omega⟩
  obtain ⟨ht0,ht1⟩ := ht N hn
  have hn400 : 400*k ≤ N := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hN)
  have hN0 : N0 ≤ N := by omega
  have hrr : Regular N k := @hg N nz hN0
  have hv := Iso.marked_all hk hn400 hrr
      ht1 ht0 (himp N)
  let X := (univ : Finset (Fin N)).powersetCard (t N)
  let r := (X.filter IsNonsingular).card
  let b := (X.filter (fun T => ¬IsNonsingular T)).card
  have hb : (k:ℝ)*b ≤ 6*(N.choose (t N) : ℝ) := by
    change k*b ≤ 6*N.choose (t N) at hv
    exact_mod_cast hv
  have hp : 0 < (N.choose (t N) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsize : r + b = N.choose (t N) := by
    unfold r b
    rw [card_filter_add_card_filter_not]
    simp [X]
  have he : (r:ℝ)+b = N.choose (t N) := by exact_mod_cast hsize
  have he0 : (r:ℝ)/(N.choose (t N)) - 1 ≤ 0 := by
    apply sub_nonpos.mpr
    rw [div_le_iff₀ hp,one_mul]
    exact Nat.cast_le.mpr (by omega)
  have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hbe : (b:ℝ) < ε*(N.choose (t N)) := by
    apply (mul_lt_mul_iff_right₀ hkp).mp
    apply hb.trans_lt
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hke hp
  rw [Real.dist_eq]
  change |(r:ℝ)/(N.choose (t N)) - 1| < ε
  rw [abs_of_nonpos he0,neg_sub,sub_lt_comm,lt_div_iff₀ hp]
  linarith

end Crystal
end
end

theorem OMA.solution : type_of% @OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half.main :=
  Crystal.finalLimit Crystal.regular_all Crystal.impulse_full

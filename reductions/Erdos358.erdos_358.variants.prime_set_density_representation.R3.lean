import FormalConjectures.ErdosProblems.«358»
import Mathlib.Algebra.Order.Chebyshev

/-! A first moment and coincidences on disjoint prime intervals suffice for positive upper density. -/

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3

open Filter Finset

/-- A linear lower bound for the number of blocks counted with multiplicity. -/
def H1 : Prop :=
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  ∀ᶠ x : ℕ in atTop, x ≤ 2 * (blocks x).card

/-- Count four distinct cuts with equal outer and inner pair sums. -/
def H2 : Prop :=
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let separated (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧ total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1
  ∃ C : ℕ, ∃ᶠ x : ℕ in atTop, (separated x).card ≤ C * x

/-- For increasing cumulative sums, every off-diagonal collision comes from a
disjoint pair, possibly by removing the common middle interval. Touching pairs
are determined by the first block. -/
theorem four_point_bound (total : ℕ → ℕ) (total_strict : StrictMono total) (x : ℕ) :
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let collisions (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q => weight q.1 = weight q.2
  let separated (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧ total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1
  (collisions x).card ≤ 3 * (blocks x).card + 4 * (separated x).card := by
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let collisions (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q => weight q.1 = weight q.2
  let separated (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧ total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1
  let disjointPairs (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 ≤ q.2.1 ∧ weight q.1 = weight q.2
  let forward (x : ℕ) := (collisions x).filter fun q => q.1.1 < q.2.1
  let wings (q : (ℕ × ℕ) × (ℕ × ℕ)) := ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have mem_blocks {x a b : ℕ} :
      (a,b) ∈ blocks x ↔ a < b ∧ b < x ∧ total b - total a < x := by
    constructor
    · intro h
      obtain ⟨hm, hab, hw⟩ := mem_filter.mp h
      exact ⟨hab, mem_range.mp (mem_product.mp hm).2, hw⟩
    · rintro ⟨hab,hb,hw⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hab.trans hb),mem_range.mpr hb⟩,hab,hw⟩
  have forward_bound (x : ℕ) : (forward x).card ≤ (disjointPairs x).card + (separated x).card := by
    let s := forward x
    let P := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2 ≤ q.2.1
    have hsplit := card_filter_add_card_filter_not (s := s) P
    have left : (s.filter P).card ≤ (disjointPairs x).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hf,hp⟩ := mem_filter.mp hq
      obtain ⟨hc,_⟩ := mem_filter.mp hf
      obtain ⟨hm,he⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hm,hp,he⟩
    have right : (s.filter fun q => ¬ P q).card ≤ (separated x).card := by
      apply card_le_card_of_injOn wings
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hq
        obtain ⟨hf,hbc⟩ := mem_filter.mp hq
        obtain ⟨hc,hac⟩ := mem_filter.mp hf
        obtain ⟨hm,he⟩ := mem_filter.mp hc
        obtain ⟨hu,hv⟩ := mem_product.mp hm
        obtain ⟨hab,hbx,h₁⟩ := mem_blocks.mp hu
        obtain ⟨hcd,hdx,h₂⟩ := mem_blocks.mp hv
        change ¬ b ≤ c at hbc
        change a < c at hac
        change total b - total a = total d - total c at he
        have ha := total_strict hac
        have hb := total_strict (show c < b by omega)
        have hd := total_strict hcd
        have hbd : b < d := total_strict.lt_iff_lt.mp (by omega)
        change ((a,c),(b,d)) ∈ separated x
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_blocks.mpr ⟨hac, by omega, by omega⟩,
          mem_blocks.mpr ⟨hbd, hdx, by omega⟩⟩, ?_, ?_⟩
        · change c < b
          omega
        · change total a + total d = total c + total b
          omega
      · intro a _ b _ h
        exact congrArg wings h
    change s.card ≤ _
    omega
  have same_start {x : ℕ} {p q : ℕ × ℕ} (hq : (p,q) ∈ collisions x)
      (hs : p.1 = q.1) : p = q := by
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    obtain ⟨hp, hq⟩ := mem_product.mp hm
    have ha := total_strict (mem_blocks.mp hp).1
    have hb := total_strict (mem_blocks.mp hq).1
    change total p.2 - total p.1 = total q.2 - total q.1 at he
    rw [hs] at he ha
    exact Prod.ext hs (total_strict.injective (by omega))
  have collision_bound (x : ℕ) :
      (collisions x).card ≤ (blocks x).card + 2 * (disjointPairs x).card + 2 * (separated x).card := by
    let D := collisions x
    let P := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 < q.2.1
    let E := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1
    let T := D.filter fun q => ¬ P q
    have h₁ := card_filter_add_card_filter_not (s := D) P
    have h₂ := card_filter_add_card_filter_not (s := T) E
    have hd : (T.filter E).card ≤ (blocks x).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro q hq
        exact (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1
      · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
        have ha := same_start (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
        have hb := same_start (mem_filter.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2
        change p = r at he
        exact Prod.ext he (ha.symm.trans (he.trans hb))
    have hr : (T.filter fun q => ¬ E q).card ≤ (forward x).card := by
      apply card_le_card_of_injOn Prod.swap
      · rintro ⟨p,q⟩ h
        obtain ⟨ht,hne⟩ := mem_filter.mp h
        obtain ⟨hc,hnlt⟩ := mem_filter.mp ht
        obtain ⟨hm,he⟩ := mem_filter.mp hc
        obtain ⟨hp,hq⟩ := mem_product.mp hm
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩, he.symm⟩, ?_⟩
        change ¬ p.1 < q.1 at hnlt
        change ¬ p.1 = q.1 at hne
        change q.1 < p.1
        omega
      · intro p _ q _ he
        exact congrArg Prod.swap he
    change (forward x).card + T.card = D.card at h₁
    have hf := forward_bound x
    change D.card ≤ _
    omega
  let T := disjointPairs x
  let P := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2 < q.2.1
  have hsplit := card_filter_add_card_filter_not (s := T) P
  have hs : (T.filter P).card ≤ (separated x).card := by
    apply card_le_card
    rintro ⟨p,q⟩ h
    obtain ⟨ht, hlt⟩ := mem_filter.mp h
    obtain ⟨hm,_,he⟩ := mem_filter.mp ht
    have hp := total_strict (mem_blocks.mp (mem_product.mp hm).1).1
    have hq := total_strict (mem_blocks.mp (mem_product.mp hm).2).1
    change total p.2 - total p.1 = total q.2 - total q.1 at he
    apply mem_filter.mpr
    refine ⟨hm,hlt,?_⟩
    change total p.1 + total q.2 = total p.2 + total q.1
    omega
  have ht : (T.filter fun q => ¬ P q).card ≤ (blocks x).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro q h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · rintro ⟨p,q⟩ h₁ ⟨r,s⟩ h₂ he
      change p = r at he
      subst r
      obtain ⟨h₁, hn₁⟩ := mem_filter.mp h₁
      obtain ⟨h₂, hn₂⟩ := mem_filter.mp h₂
      obtain ⟨hm₁,hle₁,hw₁⟩ := mem_filter.mp h₁
      obtain ⟨hm₂,hle₂,hw₂⟩ := mem_filter.mp h₂
      change ¬ p.2 < q.1 at hn₁
      change ¬ p.2 < s.1 at hn₂
      have hq : p.2 = q.1 := le_antisymm hle₁ (le_of_not_gt hn₁)
      have hs : p.2 = s.1 := le_antisymm hle₂ (le_of_not_gt hn₂)
      exact Prod.ext rfl (same_start (mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp hm₁).2,(mem_product.mp hm₂).2⟩,hw₁.symm.trans hw₂⟩)
        (hq.symm.trans hs))
  have hc := collision_bound x
  change (collisions x).card ≤ 3 * (blocks x).card + 4 * (separated x).card
  change (collisions x).card ≤ (blocks x).card + 2 * T.card + 2 * (separated x).card at hc
  omega

/-- Cauchy–Schwarz bounds the size of the image using ordered pairs of equal values. -/
theorem image_bound {α : Type*} [DecidableEq α] (B : Finset α) (weight : α → ℕ) :
    B.card ^ 2 ≤ (B.image weight).card *
      (((B ×ˢ B).filter fun q => weight q.1 = weight q.2).card) := by
  classical
  let pairs := ((B ×ˢ B).filter fun q => weight q.1 = weight q.2)
  let V := B.image weight
  let F := fun n => B.filter fun p => weight p = n
  have hm : B.card = ∑ n ∈ V, (F n).card := card_eq_sum_card_image weight B
  have he : (pairs).card = ∑ n ∈ V, (F n).card ^ 2 := by
    let g := fun q : α × α => weight q.1
    rw [card_eq_sum_card_fiberwise (f := g) (t := V) (s := pairs) (by
      intro q hq
      exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hq).1).1)]
    apply sum_congr rfl
    intro n _
    have h : ((pairs).filter fun q => g q = n) = (F n) ×ˢ (F n) := by
      ext ⟨p,q⟩
      simp only [pairs, mem_filter, mem_product, g, F]
      grind
    rw [h, card_product, sq]
  change B.card ^ 2 ≤ V.card * _
  rw [hm, he]
  exact sq_sum_le_card_mul_sum_sq

theorem main : H1 → H2 → type_of% @Erdos358.erdos_358.variants.prime_set_density_representation := by
  classical
  intro hm ⟨C,hc⟩
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let collisions (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q => weight q.1 = weight q.2
  let separated (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧ total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1
  change ∀ᶠ x : ℕ in atTop, x ≤ 2 * (blocks x).card at hm
  change ∃ᶠ x : ℕ in atTop, (separated x).card ≤ C * x at hc
  have total_strict : StrictMono total := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [total, sum_range_succ]
    have := (Nat.prime_nth_prime (n+1)).pos
    omega
  have represented {x : ℕ} {p : ℕ × ℕ} (hp : p ∈ blocks x) :
      (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) (weight p)).Nonempty := by
    obtain ⟨a,b⟩ := p
    have hab : a < b := (mem_filter.mp hp).2.1
    refine ⟨(a+1,b), Nat.succ_pos _, by omega, ?_⟩
    have h := sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i+1)) hab.le
    change total a + _ = total b at h
    change total b - total a = _
    have hs : (∑ i ∈ Ico a b, Nat.nth Nat.Prime (i+1)) =
        ∑ i ∈ Icc (a+1) b, Nat.nth Nat.Prime i := by
      apply sum_nbij' (fun i => i+1) (fun i => i-1) <;> simp <;> omega
    omega
  let S := {n : ℕ | (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n).Nonempty}
  let K := 2 * (3 + 8*C)
  change 0 < S.upperDensity
  apply lt_of_lt_of_le (show (0:ℝ) < 1 / (K:ℝ) by dsimp [K]; positivity)
  apply le_limsup_of_frequently_le
  · apply ((hc.and_eventually hm).and_eventually (eventually_gt_atTop 0)).mono
    rintro x ⟨⟨hsep,hmass⟩,hx⟩
    let B := blocks x
    let V := B.image weight
    have hb : 0 < B.card := by change x ≤ 2*B.card at hmass; omega
    have hcol : (collisions x).card ≤ 3 * (blocks x).card + 4 * (separated x).card :=
      four_point_bound total total_strict x
    have hscale := Nat.mul_le_mul_left C hmass
    have hmax : (collisions x).card ≤ B.card * (3+8*C) := by
      dsimp [B]
      nlinarith only [hcol, hsep, hscale]
    have hsq := (image_bound B weight).trans (Nat.mul_le_mul_left V.card hmax)
    have hcount : B.card ≤ V.card * (3+8*C) := by
      apply Nat.le_of_mul_le_mul_left _ hb
      calc
        B.card * B.card = B.card ^ 2 := (sq _).symm
        _ ≤ V.card * (B.card * (3+8*C)) := hsq
        _ = B.card * (V.card * (3+8*C)) := by ring
    have hsub : (V : Set ℕ) ⊆ (S ∩ Set.univ) ∩ Set.Iio x := by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact ⟨⟨represented hp, Set.mem_univ _⟩,(mem_filter.mp hp).2.2⟩
    have hsize := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hsize
    have hxK : x ≤ ((S ∩ Set.univ) ∩ Set.Iio x).ncard * K := calc
      x ≤ 2 * B.card := hmass
      _ ≤ 2 * (V.card * (3+8*C)) := Nat.mul_le_mul_left _ hcount
      _ = V.card * K := by dsimp [K]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
    change 1 / (K:ℝ) ≤ (((S ∩ Set.univ) ∩ Set.Iio x).ncard:ℝ) / _
    simp only [Set.univ_inter, Set.ncard_Iio_nat]
    apply (div_le_div_iff₀ (by dsimp [K]; positivity) (by exact_mod_cast hx)).mpr
    rw [one_mul]
    exact_mod_cast hxK
  · refine ⟨1,?_⟩
    change ∀ᶠ x : ℕ in atTop, S.partialDensity Set.univ x ≤ 1
    exact Eventually.of_forall fun x => S.partialDensity_le_one Set.univ x

end OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3

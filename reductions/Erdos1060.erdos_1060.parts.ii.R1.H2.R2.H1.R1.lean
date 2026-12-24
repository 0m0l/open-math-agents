import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2
import Mathlib

/-! # Shattered prime supports in the compatible-factor count for Erdős 1060 -/
-- Credit: @kumagi

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R1

open Finset Filter ArithmeticFunction

/- Represent a compatible factor by the prime support of the squarefree
cofactor. Within a fixed support size, Hall matches the supports to distinct
subsets on which the family realizes every membership pattern. A rank r
subset needs r spare primes outside a support, since even the empty pattern
must occur at that support size. Bounded ranks cost only a power of log n.
-/

/-- A matching version of the shattering lemma. Proved by match_shattered. -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), ∃ f : A → Finset ℕ, Function.Injective f ∧
    ∀ S : A, f S ⊆ S.val ∧ A.Shatters (f S)

/-- The remaining arithmetic question concerns a single uniform layer.
Each distinct marked subset has all its traces witnessed by compatible
supports of the same size, and is assigned to its own containing support. -/
def H2 : Prop :=
  ∃ D a : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ s r : ℕ, D < r → r ≤ s → s + r ≤ n.primeFactors.card → 2^s ∣ n →
    ∀ A : Finset (Finset ℕ),
      (∀ S ∈ A, S ⊆ n.primeFactors ∧ S.card = s ∧
        ∃ c ∈ n.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧
          (∀ p ∈ S, ¬ p ∣ c) ∧ (c * sigma 1 c) * (∏ p ∈ S, p*(p+1)) = n) →
    ∀ (V : Finset A) (f : A → Finset ℕ), Set.InjOn f (V : Set A) →
      (∀ S ∈ V, f S ⊆ S.val ∧ (f S).card = r ∧
        ∀ T ⊆ f S, ∃ W ∈ A, f S ∩ W = T) →
      (V.card : ℝ) ≤ (Real.log n)^a

lemma match_shattered : H1 := by
  classical
  intro A
  let N (S : A) := A.shatterer.filter fun P => P ⊆ S.val
  obtain ⟨f,hf,hm⟩ : ∃ f, Function.Injective f ∧ ∀ S : A, f S ∈ N S := by
    apply (all_card_le_biUnion_card_iff_exists_injective N).mp
    intro B
    let C := B.image (fun S : A => S.val)
    have hC : C ⊆ A := by
      intro W hW
      obtain ⟨S,_,rfl⟩ := mem_image.mp hW
      exact S.property
    calc
      B.card = C.card := (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ C.shatterer.card := card_le_card_shatterer C
      _ ≤ (B.biUnion N).card := by
        apply card_le_card
        intro P hP
        obtain ⟨W,hW,hs⟩ := (mem_shatterer.mp hP).exists_superset
        obtain ⟨S,hS,rfl⟩ := mem_image.mp hW
        exact mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨shatterer_mono hC hP,hs⟩⟩
  exact ⟨f,hf,fun S => ⟨(mem_filter.mp (hm S)).2,mem_shatterer.mp (mem_filter.mp (hm S)).1⟩⟩

lemma rank_room (P : Finset ℕ) (A : Finset (Finset ℕ)) (s : ℕ)
    (hA : ∀ S ∈ A, S ⊆ P ∧ S.card = s)
    (R : Finset ℕ) (hr : A.Shatters R) :
    R.card ≤ s ∧ s + R.card ≤ P.card := by
  obtain ⟨S,hS,hrs⟩ := hr.exists_superset
  obtain ⟨W,hW,he⟩ := hr (empty_subset _)
  have hsub := union_subset (hrs.trans (hA S hS).1) (hA W hW).1
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr he), (hA W hW).2] at hcard
  exact ⟨(card_le_card hrs).trans (hA S hS).2.le, by omega⟩

lemma two_budget (S : Finset ℕ) (n : ℕ) (hd : (∏ p ∈ S, p*(p+1)) ∣ n) :
    2^S.card ∣ n := by
  rw [← Finset.prod_const (s := S) (b := 2)]
  exact (prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.two_dvd_mul_add_one p)).trans hd

lemma by_layers {α : Type} (V : Finset α) (g : α → ℕ) (m : ℕ)
    (hg : ∀ x ∈ V, g x ≤ m) (L : ℝ)
    (hb : ∀ i ≤ m, ((V.filter fun x => g x = i).card : ℝ) ≤ L) :
    (V.card : ℝ) ≤ ((m:ℝ)+1)*L := by
  have hg' : ∀ x ∈ V, g x ∈ range (m+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hg x hx))
  calc
    _ = ∑ i ∈ range (m+1), ∑ _x ∈ V with g _x = i, (1:ℝ) := by
      rw [sum_fiberwise_of_maps_to hg']
      simp
    _ ≤ ∑ _i ∈ range (m+1), L := by
      apply sum_le_sum
      intro i hi
      simpa using hb i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp

-- Adapted from prime_count_log in Erdos1060.erdos_1060.parts.ii.R1.H2.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/reductions/Erdos1060.erdos_1060.parts.ii.R1.H2.R1.lean#L424-L435
lemma log_room (n : ℕ) (hn : 0 < n) (hl : 4 ≤ Real.log n) :
    (n.primeFactors.card : ℝ) + 1 ≤ (Real.log n)^2 := by
  have hp : 2 ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hr : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast hp
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n.primeFactors.card : (0:ℝ) ≤ _)]

lemma small_layer (n r D : ℕ) (hn : 0 < n) (hl : 4 ≤ Real.log n)
    (hr : r ≤ D) (A : Finset (Finset ℕ)) (V : Finset A) (f : A → Finset ℕ)
    (hinj : Function.Injective f)
    (h : ∀ S ∈ V, f S ⊆ n.primeFactors ∧ (f S).card = r) :
    (V.card : ℝ) ≤ (Real.log n)^(2*D) := by
  have hle : V.card ≤ n.primeFactors.card^r := by
    calc
      _ ≤ (n.primeFactors.powersetCard r).card :=
        card_le_card_of_injOn f (fun S hS => mem_powersetCard.mpr (h S hS)) hinj.injOn
      _ = n.primeFactors.card.choose r := card_powersetCard _ _
      _ ≤ _ := Nat.choose_le_pow _ _
  calc
    _ ≤ (n.primeFactors.card:ℝ)^r := by exact_mod_cast hle
    _ ≤ ((Real.log n)^2)^r :=
      pow_le_pow_left₀ (by positivity) (by linarith [log_room n hn hl]) r
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hr)

/-- For each factor choose witnesses. Equal supports give equal cofactor
products, so cancellation gives the same factor. -/
lemma encode (n : ℕ) (hn : 0 < n) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∣ n ∧
      ∃ c ∈ t.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ c * sigma 1 c = t ∧
        ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ b * sigma 1 b = n/t) :
    ∃ A : Finset (Finset ℕ), T.card = A.card ∧
      ∀ S ∈ A, S ⊆ n.primeFactors ∧
        ∃ c ∈ n.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧
          (∀ p ∈ S, ¬ p ∣ c) ∧ (c * sigma 1 c) * (∏ p ∈ S, p*(p+1)) = n := by
  classical
  have hex (t : T) : ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧
      (∃ c ∈ n.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧
        (∀ p ∈ S, ¬ p ∣ c) ∧ c * sigma 1 c = t.val) ∧
      t.val * (∏ p ∈ S, p*(p+1)) = n := by
    obtain ⟨ht,c,hc,hpow,hfc,b,hb,hsq,hcop,hfb⟩ := hT t.val t.property
    have hbn := (Nat.mem_divisors.mp hb).1.trans (Nat.div_dvd_of_dvd ht)
    refine ⟨b.primeFactors,Nat.primeFactors_mono hbn hn.ne',
      ⟨c,Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hc).1.trans ht,hn.ne'⟩,hpow,?_,hfc⟩,?_⟩
    · intro p hp hpc
      have h := Nat.dvd_gcd hpc (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h
    · -- The squarefree product formula used in the parent reduction.
      have he : b * sigma 1 b = ∏ p ∈ b.primeFactors, p*(p+1) := by
        rw [prod_mul_distrib, Nat.prod_primeFactors_of_squarefree hsq,
          ← isMultiplicative_sigma.prod_primeFactors hsq]
        congr 1
        apply prod_congr rfl
        intro p hp
        simpa [sum_range_succ, Nat.add_comm] using
          (sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp))
      rw [← he,hfb,Nat.mul_div_cancel' ht]
  choose f hf using hex
  have hi : Function.Injective f := by
    intro x y hxy
    have h := (hf x).2.2
    rw [hxy] at h
    have hp : 0 < ∏ p ∈ f y, p*(p+1) := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at h
      omega)
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hp (h.trans (hf y).2.2.symm))
  refine ⟨T.attach.image f,by rw [card_image_of_injective _ hi,card_attach],?_⟩
  intro S hS
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  obtain ⟨hsub,⟨c,hc,hpow,hd,hfc⟩,he⟩ := hf x
  exact ⟨hsub,c,hc,hpow,hd,by rw [hfc,he]⟩

/- An unconditional bound at bounded two-adic valuation. There are at most
choose(ω(n),s) supports in layer s and no layers beyond the valuation. -/
lemma bounded_two (n D : ℕ) (hn : 0 < n) (hl : 4 ≤ Real.log n)
    (hd : n.factorization 2 ≤ D) (A : Finset (Finset ℕ))
    (ha : ∀ S ∈ A, S ⊆ n.primeFactors ∧ (∏ p ∈ S, p*(p+1)) ∣ n) :
    (A.card : ℝ) ≤ (Real.log n)^(2+2*D) := by
  rw [pow_add]
  apply le_trans (by_layers A card n.primeFactors.card
    (fun S hS => card_le_card (ha S hS).1) ((Real.log n)^(2*D)) ?_)
  · exact mul_le_mul_of_nonneg_right (log_room n hn hl) (by positivity)
  intro s _
  let B := A.filter fun S => S.card = s
  change (B.card : ℝ) ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨S,hS⟩ := h
    obtain ⟨haS,hs⟩ := mem_filter.mp hS
    have hb := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
      (two_budget S n (ha S haS).2)
    have hsd : s ≤ D := hs ▸ hb.trans hd
    rw [← card_attach (s := B)]
    exact small_layer n s D hn hl hsd B B.attach Subtype.val Subtype.val_injective
      (fun x _ => ⟨(ha x.val (mem_filter.mp x.property).1).1,(mem_filter.mp x.property).2⟩)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero]
    positivity

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2.H1 := by
  rintro hm ⟨D,a,hh⟩
  let M := max (2*D) a
  refine ⟨2+(2+M),?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh,ht.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)] with n hhigh hl hn
  let L := Real.log n
  have hL : 1 ≤ L := by dsimp [L]; linarith
  let F := fun k : ℕ => k * sigma 1 k
  let T := n.divisors.filter fun t =>
    ∃ c ∈ t.divisors, (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ F c = t ∧
      ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ F b = n/t
  change (T.card : ℝ) ≤ L^(2+(2+M))
  obtain ⟨B,hB,hgood⟩ := encode n hn T (by
    intro t ht'
    obtain ⟨htd,hw⟩ := mem_filter.mp ht'
    exact ⟨(Nat.mem_divisors.mp htd).1,hw⟩)
  rw [hB,pow_add]
  have hlog : (n.primeFactors.card:ℝ)+1 ≤ L^2 := log_room n hn hl
  have hpos : 0 < L := by linarith
  apply le_trans (by_layers B card n.primeFactors.card
    (fun S hS => card_le_card (hgood S hS).1) (L^(2+M)) ?_)
  · exact mul_le_mul_of_nonneg_right hlog (by positivity)
  intro s _
  let A := B.filter fun S => S.card = s
  have hA (S : Finset ℕ) (hS : S ∈ A) : S ⊆ n.primeFactors ∧ S.card = s :=
    ⟨(hgood S (mem_filter.mp hS).1).1,(mem_filter.mp hS).2⟩
  obtain ⟨f,hf,hmatch⟩ := hm A
  change (A.card : ℝ) ≤ _
  rw [← card_attach (s := A),pow_add]
  apply le_trans (by_layers A.attach (fun S => (f S).card) n.primeFactors.card
    (fun S _ => card_le_card ((hmatch S).1.trans (hA S.val S.property).1)) (L^M) ?_)
  · exact mul_le_mul_of_nonneg_right hlog (by positivity)
  intro r _
  let V := A.attach.filter fun S => (f S).card = r
  change (V.card : ℝ) ≤ L^M
  by_cases hr : r ≤ D
  · apply le_trans (small_layer n r D hn hl hr A V f hf ?_)
    · exact pow_le_pow_right₀ hL (le_max_left _ _)
    intro S hS
    exact ⟨(hmatch S).1.trans (hA S.val S.property).1,(mem_filter.mp hS).2⟩
  by_cases hv : V.Nonempty
  · obtain ⟨S,hS⟩ := hv
    have he : (f S).card = r := (mem_filter.mp hS).2
    have hroom := rank_room n.primeFactors A s hA (f S) (hmatch S).2
    rw [he] at hroom
    have htwo : 2^s ∣ n := by
      obtain ⟨_,c,_,_,_,hc⟩ := hgood S.val (mem_filter.mp S.property).1
      rw [← (hA S.val S.property).2]
      apply two_budget
      exact ⟨c * sigma 1 c, by rw [mul_comm]; exact hc.symm⟩
    apply le_trans _ (pow_le_pow_right₀ hL (show a ≤ M from le_max_right _ _))
    apply hhigh s r (by omega) hroom.1 hroom.2 htwo A _ V f hf.injOn
    · intro W hW
      exact ⟨(hmatch W).1,(mem_filter.mp hW).2,fun _ ht' => (hmatch W).2 ht'⟩
    · intro W hW
      exact ⟨(hA W hW).1,(hA W hW).2,(hgood W (mem_filter.mp hW).1).2⟩
  · rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
    positivity

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R1

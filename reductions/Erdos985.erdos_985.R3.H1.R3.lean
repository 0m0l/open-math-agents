import OMAReductions.R_Erdos985_erdos_985_R3

/-
# Truncating the even-intersection sieve for Erdős 985

For k distinct prime divisors of p-1, keep only primes at most 3k²+k.
A telescoping product for the m retained primes and a union bound for
the k-m others show that the discarded factors cost at most a quarter
of the retained negative Euler product. No distribution estimates are
needed for the discarded tests.
-/

namespace OMA.R_Erdos985_erdos_985_R3_H1_R3
open Finset

theorem prime_spacing (S : Finset ℕ) (r : ℕ) (hr : r.Prime)
    (hs : ∀ x ∈ S, x.Prime) (lt : ∀ x ∈ S, x < r) :
    2 * S.card + 1 ≤ r := by
  have h : S.card ≤ (range ((r-1)/2)).card := by
    apply card_le_card_of_injOn (fun x => (x-1)/2)
    · intro x hx
      have := (hs x hx).two_le
      have := lt x hx
      have := hr.eq_two_or_odd
      simp only [mem_coe, mem_range]
      omega
    · intro x hx y hy he
      have := (hs x hx).two_le
      have := (hs y hy).two_le
      have := (hs x hx).eq_two_or_odd
      have := (hs y hy).eq_two_or_odd
      dsimp at he
      omega
  rw [card_range] at h
  have := hr.two_le
  omega

theorem euler_ratio (S : Finset ℕ) (hs : ∀ x ∈ S, x.Prime) (hne : S.Nonempty) :
    (∏ r ∈ S, (1+(r:ℚ)⁻¹)) ≤ 3 * S.card * ∏ r ∈ S, (1-(r:ℚ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert r S lt ih =>
    have hr := hs r (mem_insert_self ..)
    have hs' : ∀ x ∈ S, x.Prime := fun x hx => hs x (mem_insert_of_mem hx)
    have out : r ∉ S := fun h => (lt r h).false
    have hr2 : (2:ℚ) ≤ r := by exact_mod_cast hr.two_le
    have rp : 0 < (r:ℚ) := by linarith
    rw [prod_insert out, prod_insert out, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one]
    by_cases hn : S.Nonempty
    · have hspan : 2 * (S.card:ℚ) + 1 ≤ r := by
        exact_mod_cast prime_spacing S r hr hs' lt
      have factor : (1+(r:ℚ)⁻¹) * (3*S.card) ≤ 3*((S.card:ℚ)+1)*(1-(r:ℚ)⁻¹) := by
        field_simp
        linarith
      have b : 0 ≤ ∏ x ∈ S, (1-(x:ℚ)⁻¹) := by
        apply prod_nonneg
        intro x hx
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs' x hx).one_le))
      refine (mul_le_mul_of_nonneg_left (ih hs' hn) (by positivity : (0:ℚ) ≤ 1+(r:ℚ)⁻¹)).trans ?_
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right factor b
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp only [card_empty, Nat.cast_zero, prod_empty]
      field_simp
      linarith

theorem tail_loss (D : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, D < r) :
    (D:ℚ) * ((∏ r ∈ S, (1+(r:ℚ)⁻¹))-1) ≤
      S.card * ∏ r ∈ S, (1+(r:ℚ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S out ih =>
    have hr : (D:ℚ) < r := by exact_mod_cast hS r (mem_insert_self ..)
    have rp : (0:ℚ) < r := by exact lt_of_le_of_lt (by positivity) hr
    have one : (D:ℚ)*(r:ℚ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one rp).mpr hr.le
    have h := ih (fun x hx => hS x (mem_insert_of_mem hx))
    rw [prod_insert out, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one]
    let a := ∏ x ∈ S, (1+(x:ℚ)⁻¹)
    have ha : 0 ≤ a := by unfold a; positivity
    change (D:ℚ) * ((1+(r:ℚ)⁻¹)*a-1) ≤ ((S.card:ℚ)+1)*((1+(r:ℚ)⁻¹)*a)
    change (D:ℚ)*(a-1) ≤ S.card*a at h
    linarith [mul_le_mul_of_nonneg_right one ha,
      show 0 ≤ ((S.card:ℚ)+1)*(r:ℚ)⁻¹*a by positivity]


theorem truncate_algebra (k m a b t : ℚ) (hk : 0 < k) (hm : 0 ≤ m)
    (hmk : m ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (ratio : a ≤ 3*m*b) (tail : (3*k^2+k)*(t-1) ≤ (k-m)*t) :
    t*a ≤ a+b/4 := by
  have key : 3*k^2*(t-1) ≤ k-m := by nlinarith [mul_nonneg hm (sub_nonneg.mpr ht)]
  have one := mul_le_mul_of_nonneg_right key ha
  have two := mul_le_mul_of_nonneg_left ratio (sub_nonneg.mpr hmk)
  have three := mul_nonneg (sq_nonneg (k-2*m)) hb
  apply le_of_mul_le_mul_left _ (show 0 < 3*k^2 by positivity)
  linarith

theorem core_bound (F : Finset ℕ) (hf : ∀ x ∈ F, x.Prime)
    (G : Finset ℕ) (hG : G = F.filter (fun r => r ≤ 3*F.card^2+F.card))
    (hne : G.Nonempty) :
    (∏ r ∈ F, (1+(r:ℚ)⁻¹)) ≤
      (∏ r ∈ G, (1+(r:ℚ)⁻¹)) + (∏ r ∈ G, (1-(r:ℚ)⁻¹))/4 := by
  have sub : G ⊆ F := hG ▸ filter_subset _ _
  have hgp : ∀ x ∈ G, x.Prime := fun x hx => hf x (sub hx)
  have tail := tail_loss (3*F.card^2+F.card) (F \ G) (by
    intro r h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    rw [hG, mem_filter] at h2
    exact lt_of_not_ge fun h => h2 ⟨h1,h⟩)
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at tail
  push_cast at tail
  rw [← prod_sdiff sub]
  refine truncate_algebra F.card G.card _ _ _ ?_ (by positivity)
    (by exact_mod_cast card_le_card sub) (by positivity) ?_ ?_ (euler_ratio G hgp hne) tail
  · exact_mod_cast card_pos.mpr (hne.mono sub)
  · apply prod_nonneg
    intro r hr
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hgp r hr).one_le))

  · exact one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))

theorem small_core (G : Finset ℕ) (gp : ∀ r ∈ G, r.Prime) (two : 2 ∈ G)
    (small : G.card ≤ 2) (big : 2 < (∏ r ∈ G, (1+(r:ℚ)⁻¹)) +
      (∏ r ∈ G, (1-(r:ℚ)⁻¹))/4) : G = {2,3} := by
  have he : (G.erase 2).card ≤ 1 := by rw [card_erase_of_mem two]; omega
  have recov := insert_erase two
  by_cases h : (G.erase 2).Nonempty
  · obtain ⟨r,hr⟩ := card_eq_one.mp (show (G.erase 2).card = 1 from
      le_antisymm he (card_pos.mpr h))
    have mem : r ∈ G.erase 2 := by simp [hr]
    obtain ⟨hne,hg⟩ := mem_erase.mp mem
    have prime := gp r hg
    rw [hr] at recov
    rw [← recov]
    by_cases h3 : r = 3
    · rw [h3]
    have h5 : 5 ≤ r := by
      have := prime.two_le
      have := prime.eq_two_or_odd
      omega
    have inv : (r:ℚ)⁻¹ ≤ (5:ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h5)
    rw [← recov] at big
    simp only [prod_insert (show 2 ∉ ({r} : Finset ℕ) by simp [Ne.symm hne]),
      prod_singleton, Nat.cast_ofNat] at big
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h] at recov
    rw [← recov] at big
    norm_num at big

theorem pair_mass (P : Finset ℕ) (test : ℕ → ℕ → Prop) [DecidableRel test]
    (bound : (P.card:ℚ) ≤ 24 *
      ((P.filter fun q => test q 2 ∧ test q 3).card:ℚ)) :
    let C := fun T : Finset ℕ => ((P.filter fun q => ∀ r ∈ T, test q r).card:ℚ)
    (P.card:ℚ)*(2+1/12) ≤
      2 * ∑ T ∈ ({2,3} : Finset ℕ).powerset.filter (fun T => Even T.card), C T := by
  intro C
  have sub : ({∅, {2,3}} : Finset (Finset ℕ)) ⊆
      ({2,3} : Finset ℕ).powerset.filter (fun T => Even T.card) := by
    intro T ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [show (2:ℕ) ≠ 3 by decide]
  have ub := sum_le_sum_of_subset_of_nonneg (f := C) sub
    (fun T _ _ => by unfold C; positivity)
  have lhs : (∑ T ∈ ({∅, {2,3}} : Finset (Finset ℕ)), C T) =
      (P.card:ℚ) + ((P.filter fun q => test q 2 ∧ test q 3).card:ℚ) := by
    rw [sum_insert (by decide), sum_singleton]
    simp [C]
  rw [lhs] at ub
  linarith


-- Adapted from PrimeRootSieve.even_cheap by @sturdy4days in the parent.
theorem even_from_mass (P F : Finset ℕ) (test : ℕ → ℕ → Prop) [DecidableRel test]
    (mass : (P.card:ℚ) * (∏ r ∈ F, (1+(r:ℚ)⁻¹)) ≤
      2 * ∑ T ∈ F.powerset.filter (fun T => Even T.card),
        ((P.filter fun q => ∀ r ∈ T, test q r).card:ℚ)) :
    let count := fun T : Finset ℕ => ((P.filter fun q => ∀ r ∈ T, test q r).card:ℚ)
    let expected := fun T : Finset ℕ => (P.card:ℚ) * ∏ r ∈ T, (r:ℚ)⁻¹
    (∑ T ∈ F.powerset.filter (fun T => Even T.card), (expected T-count T)) ≤
      ((P.card:ℚ) * ∏ r ∈ F, (1-(r:ℚ)⁻¹))/2 := by
  classical
  intro count expected
  let ev := F.powerset.filter (fun T => Even T.card)
  let od := F.powerset.filter (fun T => ¬Even T.card)
  let sign := fun T : Finset ℕ => (-1:ℚ)^T.card * expected T
  have tot : (∑T ∈ ev,expected T) + (∑T ∈ od,expected T) = ∑T ∈ F.powerset,expected T :=
    Finset.sum_filter_add_sum_filter_not ..
  have upper : (∑T ∈ F.powerset,expected T) ≤ 2 * ∑ T ∈ ev, count T := by
    dsimp [expected]
    rw [← Finset.mul_sum, ← Finset.prod_one_add]
    exact mass
  have stot : (∑T ∈ ev,sign T) + (∑T ∈ od,sign T) = ∑T ∈ F.powerset,sign T :=
    Finset.sum_filter_add_sum_filter_not ..
  have es : (∑T ∈ ev,sign T) = ∑T ∈ ev,expected T := by
    exact Finset.sum_congr rfl fun T h => by
      have hh : Even T.card := (Finset.mem_filter.mp h).2
      simp [sign,hh.neg_one_pow]
  have os : (∑T ∈ od,sign T) = -(∑T ∈ od,expected T) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun T h => by
      have hh : ¬Even T.card := (Finset.mem_filter.mp h).2
      simp [sign,(Nat.not_even_iff_odd.mp hh).neg_one_pow]
  have signed : (P.card:ℚ) * (∏ r ∈ F, (1-(r:ℚ)⁻¹)) = ∑T ∈ F.powerset,sign T :=
    PrimeRootSieve.independent_mass P F
  change (∑T ∈ ev,(expected T-count T)) ≤ _
  rw [Finset.sum_sub_distrib]
  rw [es,os,← signed] at stot
  linarith

/-- When the retained primes are exactly 2 and 3 we need only a lower
bound for primes passing both tests. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2791 < p →
    let P := (range p).filter Nat.Prime
    let F := (p-1).primeFactors
    F.filter (fun r => r ≤ 3*F.card^2+F.card) = {2,3} →
    2 < (∏ r ∈ F, (1+(r:ℚ)⁻¹)) →
    (P.card:ℚ) ≤ 24 * ((P.filter fun (q : ℕ) =>
      (q:ZMod p)^((p-1)/2) = 1 ∧ (q:ZMod p)^((p-1)/3) = 1).card:ℚ)

/-- For larger retained sets, count only even intersections of the small
tests. The allowance vanishes when no prime was discarded. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2791 < p →
    let P := (range p).filter Nat.Prime
    let F := (p-1).primeFactors
    let G := F.filter (fun r => r ≤ 3*F.card^2+F.card)
    let C := fun T : Finset ℕ => ((P.filter fun (q : ℕ) =>
      ∀ r ∈ T, (q:ZMod p)^((p-1)/r) = 1).card:ℚ)
    3 ≤ G.card → 2 < (∏ r ∈ F, (1+(r:ℚ)⁻¹)) →
    (P.card:ℚ) * ((∏ r ∈ G, (1+(r:ℚ)⁻¹)) +
      (if G = F then 0 else (∏ r ∈ G, (1-(r:ℚ)⁻¹))/4)) ≤
      2 * ∑ T ∈ G.powerset.filter (fun T => Even T.card), C T

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R3.H1 := by
  intro pair many p hp hbig costly
  let P := (range p).filter Nat.Prime
  let F := (p-1).primeFactors
  let G := F.filter (fun r => r ≤ 3*F.card^2+F.card)
  let test := fun q r : ℕ => (q:ZMod p)^((p-1)/r) = 1
  let : DecidableRel test := fun q r => inferInstanceAs (Decidable ((q:ZMod p)^((p-1)/r) = 1))
  let C := fun T : Finset ℕ => ((P.filter fun (q : ℕ) => ∀ r ∈ T, test q r).card:ℚ)
  have sub : G ⊆ F := filter_subset _ _
  have fp : ∀ r ∈ F, r.Prime := fun r h => (Nat.mem_primeFactors.mp h).1
  have twoF : 2 ∈ F := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, by have := hp.eq_two_or_odd; omega, by omega⟩
  have two : 2 ∈ G := by
    have hc := card_pos.mpr (show F.Nonempty from ⟨2,twoF⟩)
    exact mem_filter.mpr ⟨twoF,by nlinarith⟩
  have cut := core_bound F fp G rfl ⟨2,two⟩
  apply even_from_mass P F test
  have mono : (∑ T ∈ G.powerset.filter (fun T => Even T.card), C T) ≤
      ∑ T ∈ F.powerset.filter (fun T => Even T.card), C T := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro T ht
      obtain ⟨ht,ev⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ht).trans sub),ev⟩
    · intro T _ _
      unfold C
      positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℚ) ≤ 2))
  by_cases small : G.card ≤ 2
  · have eq := small_core G (fun r h => fp r (sub h)) two small (costly.trans_le cut)
    have h := pair_mass P test (pair p hp hbig eq costly)
    rw [eq] at cut ⊢
    have cheap : (∏ r ∈ F, (1+(r:ℚ)⁻¹)) ≤ 2+1/12 := by norm_num at cut ⊢; exact cut
    exact (mul_le_mul_of_nonneg_left cheap (by positivity : (0:ℚ) ≤ P.card)).trans h
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℚ) ≤ P.card))
      (many p hp hbig (show 3 ≤ G.card by omega) costly)
    change (∏ r ∈ F, (1+(r:ℚ)⁻¹)) ≤ (∏ r ∈ G, (1+(r:ℚ)⁻¹)) +
      (if G = F then 0 else (∏ r ∈ G, (1-(r:ℚ)⁻¹))/4)
    split
    · next eq => rw [eq, add_zero]
    · exact cut

end OMA.R_Erdos985_erdos_985_R3_H1_R3


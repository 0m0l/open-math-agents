import OMAStatements.S_oeis_a373421

-- Reduction oeis-a373421.R2 of A373421: Positive integers that cannot be written as a sum of a practical number and a pentagonal number.
-- Credit: @minimumnz
/-!
# A power saving for the exceptional set of A373421

At most 12000 * 6^r exceptions lie below or at 9^r. In fact this
bound holds for the survivors of the modular test alone. See survivors
and powerSaving. This is independent of both remaining hypotheses.

In an annulus 8 R² < 3 n, 5 n ≤ 14 R², choose a different power of two
at each ternary scale to keep M = 2^a 3^(i+3) in [R,2R]. One of the
three lifts of every residue has an even pentagonal index 2j with j < M/3
and the right congruence modulo M. The pentagonal number is below n.
Scaling divisors of 432 shows σ(M) ≥ 14 M / 5, so the remainder is
practical. Counting the two surviving branches and covering smaller
annuli gives the power saving.

The practical and smooth-modulus lemmas through even_index_surjective
are reused from reductions/oeis-a373421.R1.H2.R1.H2.R1.lean by
@jh005479-sudo and the credited work of @timzbinden08-afk under
the project Apache-2.0 license.
-/

namespace OMA.R_oeis_a373421_R2

open Finset OMA.S_oeis_a373421

/-- The finite range checked computationally in the OEIS entry. -/
def H1 : Prop := IsGreatest {n : ℕ | 0 < n ∧ n ≤ 10^8 ∧ ¬ IsRepresentable n} 2671

/-- Only the sparse residue tree remains above the finite cutoff. -/
def H2 : Prop := ∀ n : ℕ, 10^8 < n →
    (∀ R : ℕ, 8*R^2 < 3*n → 5*n ≤ 14*R^2 →
      ∀ i a : ℕ, 4 ≤ a → R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
        ∀ j < 2^a*3^(i+2), ¬ n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) → IsRepresentable n

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalPentagonal
open OMA.S_oeis_a373421

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

theorem practical_smooth (a b : ℕ) (ha : 1≤a) : IsPractical (2^a*3^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have H : 2 ≤ 2^a*3^b := by
      exact le_trans (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ha))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have H' := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ih.1.ne')
    omega

end PracticalPentagonal


namespace PracticalPentagonal
open OMA.S_oeis_a373421

theorem even_index (x : ℕ) : polygonal (2*x) = x*(6*x-1) := by
  unfold polygonal
  rw [show 3*(2*x)=6*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(6*x-1) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 1≤6*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring

/-- Even-indexed pentagonal numbers permute the residues modulo any 2-3-smooth modulus. -/
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(6*x-1)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 6*((x+y).val:ℤ)-1
    have h2 : IsCoprime z 2 := ⟨-1, 3*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 2*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 6*(x+y)-1 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(6*(x.val : ZMod t)-1) = _
  rwa [ZMod.natCast_zmod_val]
end PracticalPentagonal

open PracticalPentagonal

lemma scale {R A i : ℕ} (r : 16*3^(i+2+1) ≤ R) (big : R ≤ 2^A) :
    ∃ a : ℕ, 4 ≤ a ∧ a ≤ A ∧ R ≤ 2^a * 3^(i+2+1) ∧ 2^a * 3^(i+2+1) ≤ 2*R := by
  have ha : 4 ≤ A := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show A ≤ 3 by omega)
    have e : 16 ≤ 16*3^(i+2+1) := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hh
    omega
  have aux : ∃ a : ℕ, 4 ≤ a ∧ R ≤ 2^a*3^(i+2+1) :=
    ⟨A,ha,big.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩
  let a := Nat.find aux
  obtain ⟨ap,al⟩ := Nat.find_spec aux
  have au : a ≤ A := Nat.find_min' aux ⟨ha,big.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩
  refine ⟨a,ap,au,al,?_⟩
  change 4 ≤ a at ap
  rcases eq_or_lt_of_le ap with h|h
  · rw [← h]; norm_num; omega
  have p : 2^(a-1)*3^(i+2+1) < R := by
    by_contra! he
    have : a ≤ a-1 := Nat.find_min' aux ⟨by omega,he⟩
    omega
  calc
    _ = 2 * (2^(a-1)*3^(i+2+1)) := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
    _ ≤ _ := by omega

lemma missingLift {R A i : ℕ} (r : 16*3^(i+2+1) ≤ R) (big : R ≤ 2^A)
    (y : ℕ) :
    ∃ z < 2^A*3^(i+2+1), z ≡ y [MOD 2^A*3^(i+2)] ∧
      ∃ a : ℕ, 4 ≤ a ∧ a ≤ A ∧ R ≤ 2^a*3^(i+2+1) ∧ 2^a*3^(i+2+1) ≤ 2*R ∧
        ∃ j < 2^a*3^(i+2), z ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)] := by
  obtain ⟨a,ap,au,hl,hu⟩ := scale r big
  obtain ⟨j,hj,he⟩ := even_index_surjective a (i+2) y
  have co (u v : ℕ) : Nat.Coprime (2^u) (3^v) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let z := Nat.chineseRemainder (co A (i+2+1)) y (polygonal (2*j))
  obtain ⟨h₂,h₉⟩ := z.property
  refine ⟨z.val,Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by positivity),?_,
    a,ap,au,hl,hu,j,hj,?_⟩
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (co A (i+2))).mp
    exact ⟨h₂,(h₉.of_dvd (pow_dvd_pow _ (by omega : i+2 ≤ i+2+1))).trans
      (he.of_dvd (dvd_mul_left _ _))⟩
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (co a (i+2+1))).mp
    exact ⟨(h₂.of_dvd (pow_dvd_pow _ au)).trans (he.symm.of_dvd (dvd_mul_right _ _)),h₉⟩

lemma fiberTwo {s : Finset ℕ} {L y z : ℕ} (hl : 0 < L)
    (bound : ∀ u ∈ s, u < L*3) (hz : z < L*3) (he : z % L = y) (hn : z ∉ s) :
    #{u ∈ s | u % L = y} ≤ 2 := by
  let t := s.filter fun u => u % L = y
  have h : (insert z t).card ≤ (range 3).card := by
    have data : ∀ u ∈ insert z t, u < L*3 ∧ u % L = y := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hm
      · exact ⟨hz,he⟩
      · exact ⟨bound _ (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
    apply card_le_card_of_injOn (fun u => u/L)
    · intro u hu
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr (by rw [mul_comm]; exact (data u hu).1))
    · intro u hu v hv hd
      change u/L = v/L at hd
      have e := Nat.mod_add_div u L
      rw [hd,(data u hu).2,← (data v hv).2,Nat.mod_add_div] at e
      exact e.symm
  rw [card_insert_of_notMem (show z ∉ t from fun h => hn (mem_filter.mp h).1),card_range] at h
  exact Nat.le_of_succ_le_succ h

lemma sieve {R A r : ℕ} (hr : 16*3^(r+2) ≤ R) (big : R ≤ 2^A)
    (s : Finset ℕ) (bound : ∀ u ∈ s, u < 2^A * 3^(r+2))
    (avoid : ∀ u ∈ s, ∀ i < r, ∀ a : ℕ, 4 ≤ a → a ≤ A →
      R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
      ∀ j < 2^a*3^(i+2), ¬ u ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) :
    s.card ≤ (2^A*9) * 2^r := by
  induction r generalizing s with
  | zero =>
    have h : s ⊆ range (2^A*3^(0+2)) := fun u hu => mem_range.mpr (bound u hu)
    simpa using card_le_card h
  | succ r ih =>
    let L := 2^A*3^(r+2)
    have hl : 0 < L := by dsimp [L]; positivity
    let f := fun u : ℕ => u % L
    have hL : 2^A*3^(r+1+2) = L*3 := by dsimp [L]; ring
    have ih' : (s.image f).card ≤ (2^A*9) * 2^r := by
      apply ih (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ (r+2)))) hr)
      · intro u hu
        obtain ⟨v,_,rfl⟩ := mem_image.mp hu
        exact Nat.mod_lt _ hl
      · intro u hu i hi a ap au lo up j hj eq
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        have mod : v ≡ f v [MOD L] := (Nat.mod_mod _ _).symm
        have dvd : 2^a*3^(i+2+1) ∣ L := mul_dvd_mul (pow_dvd_pow _ au) (pow_dvd_pow _ (by omega : i+2+1 ≤ r+2))
        exact avoid v hv i (by omega) a ap au lo up j hj ((mod.of_dvd dvd).trans eq)
    have fibers : ∀ y ∈ s.image f, #{u ∈ s | f u = y} ≤ 2 := by
      intro y hy
      obtain ⟨z,hz,he,a,ap,au,lo,up,j,hj,hmod⟩ := missingLift (i:=r) hr big y
      have yl : y < L := by
        obtain ⟨u,_,rfl⟩ := mem_image.mp hy
        exact Nat.mod_lt _ hl
      have hn : z ∉ s := fun h => avoid z h r (by omega) a ap au lo up j hj hmod
      change z < 2^A*3^(r+1+2) at hz
      rw [hL] at hz
      exact fiberTwo hl (by simpa only [hL] using bound) hz
        ((show z % L = y % L from he).trans (Nat.mod_eq_of_lt yl)) hn
    rw [card_eq_sum_card_fiberwise (s:=s) (t:=s.image f) (f:=f) (by
      intro u hu; exact mem_image_of_mem _ hu)]
    apply (sum_le_sum fibers).trans
    rw [sum_const,smul_eq_mul,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right _ ih'

lemma fromLift {R n i a j : ℕ} (small : 8*R^2 < 3*n) (large : 5*n ≤ 14*R^2)
    (ha : 4 ≤ a) (lo : R ≤ 2^a*3^(i+2+1)) (up : 2^a*3^(i+2+1) ≤ 2*R)
    (hj : j < 2^a*3^(i+2)) (he : n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) :
    IsRepresentable n := by
  let M := 2^a * 3^(i+2+1)
  have hm : 0 < M := by dsimp [M]; positivity
  have hp : IsPractical M := practical_smooth a _ (by omega)
  have hj' : 3*j < 2*R := by rw [pow_succ 3,← mul_assoc] at up; omega
  have ht : polygonal (2*j) < n := by
    rw [even_index]
    have h₁ := Nat.pow_lt_pow_left hj' (by decide : 2 ≠ 0)
    have h₂ := Nat.mul_le_mul_left j (Nat.sub_le (6*j) 1)
    nlinarith
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' ht.le).mp he.symm
  change n-polygonal (2*j) = M*q at hq
  have hpos : 0 < q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hq; omega
  have hle : 5*q ≤ 14*M := by
    apply le_of_mul_le_mul_left _ hm
    change R ≤ M at lo
    nlinarith [Nat.sub_le n (polygonal (2*j)),Nat.pow_le_pow_left lo 2]
  have hv : 432 ∣ M := by
    rw [show 432 = 2^4*3^3 from rfl]
    exact mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ (by omega : 3 ≤ i+2+1))
  have hs : 14*M ≤ 5*(∑ d ∈ M.divisors, d) := by
    obtain ⟨z,hz⟩ := hv
    rw [mul_comm] at hz
    have hpz : 0 < z := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hz; omega
    have t := sigma_mul_lower z 432 hpz (by decide)
    have u : (∑ d ∈ (432:ℕ).divisors, d) = 1240 := by decide
    rw [u,← hz] at t
    omega
  exact ⟨M*q,2*j,practical_mul hp hpos (by omega),by omega⟩


lemma avoid_of_exception {n : ℕ} (h : ¬ IsRepresentable n) :
    ∀ R : ℕ, 8*R^2 < 3*n → 5*n ≤ 14*R^2 →
      ∀ i a : ℕ, 4 ≤ a → R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
        ∀ j < 2^a*3^(i+2), ¬ n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)] := by
  intro R lo up i a ha l u j hj he
  exact h (fromLift lo up ha l u hj he)

lemma annular {R r : ℕ} (hr : R ≤ 3^r) (hp : 243 ≤ R) (s : Finset ℕ)
    (bounds : ∀ n ∈ s, 8*R^2 < 3*n ∧ 5*n ≤ 14*R^2)
    (bad : ∀ n ∈ s, ∀ R : ℕ, 8*R^2 < 3*n → 5*n ≤ 14*R^2 →
      ∀ i a : ℕ, 4 ≤ a → R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
        ∀ j < 2^a*3^(i+2), ¬ n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) :
    s.card ≤ 144*R*2^r := by
  let A := Nat.log 2 R + 9
  let k := Nat.log 3 R - 5
  have h₀ : R ≠ 0 := by omega
  have ha : R*256 ≤ 2^A ∧ 2^A ≤ R*512 := by
    have l := Nat.pow_log_le_self 2 h₀
    have u := Nat.lt_pow_succ_log_self (by decide : 1<2) R
    dsimp [A]; rw [pow_add]; rw [pow_succ] at u
    norm_num; omega
  have hk : 16*3^(k+2) ≤ R ∧ R < 729*3^k := by
    have l := Nat.pow_log_le_self 3 h₀
    have u := Nat.lt_pow_succ_log_self (by decide : 1<3) R
    have v : 5 ≤ Nat.log 3 R := (Nat.le_log_iff_pow_le (by decide : 1<3) h₀).mpr hp
    have e : Nat.log 3 R = k+5 := (Nat.sub_add_cancel v).symm
    rw [e,pow_add] at l
    rw [e,pow_succ,pow_add] at u
    rw [pow_add]
    norm_num at l u ⊢
    omega
  have kr : k+5 ≤ r := by
    have w := Nat.log_mono_right (b:=3) hr
    rw [Nat.log_pow (by decide : 1<3)] at w
    have v : 5 ≤ Nat.log 3 R := (Nat.le_log_iff_pow_le (by decide : 1<3) h₀).mpr hp
    dsimp [k]; omega
  have cover : 3*R^2 ≤ 2^A*3^(k+2) := by
    rw [pow_add 3 k 2]
    nlinarith only [Nat.mul_le_mul_left R hk.2.le,
      Nat.mul_le_mul_right (3^k) ha.1,show 0 ≤ R*3^k by omega]
  have h := sieve hk.1 (by omega : R ≤ 2^A) s
    (fun n hn => by have := (bounds n hn).2; have hR := pow_pos (show 0 < R by omega) 2; omega)
    (fun n hn _ _ _ hl _ lo up _ hj he => bad n hn R (bounds n hn).1 (bounds n hn).2 _ _ hl lo up _ hj he)
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) kr
  rw [pow_add 2 k 5] at e
  exact h.trans (by nlinarith only [Nat.mul_le_mul_left R e,Nat.mul_le_mul_right (2^k) ha.2])

lemma globalBound {r R : ℕ} (hr : R ≤ 3^r) (hp : 0 < R) (s : Finset ℕ)
    (bounds : ∀ n ∈ s, 5*n ≤ 14*R^2) (bad : ∀ n ∈ s, ∀ R : ℕ, 8*R^2 < 3*n → 5*n ≤ 14*R^2 →
      ∀ i a : ℕ, 4 ≤ a → R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
        ∀ j < 2^a*3^(i+2), ¬ n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) :
    s.card ≤ 12000*R*2^r := by
  induction R using Nat.strong_induction_on generalizing s with
  | h R ih =>
    by_cases h : 243 ≤ R
    · let T := R - R/60
      have ht : T < R ∧ 0 < T ∧ 59*R ≤ 60*T ∧ 80*T ≤ 79*R := by
        dsimp [T]; omega
      let u := s.filter fun n => 5*n ≤ 14*T^2
      have us : u ⊆ s := filter_subset _ _
      have a := ih T ht.1 (ht.1.le.trans hr) ht.2.1 u (fun _ h => (mem_filter.mp h).2)
        (fun n h => bad n (us h))
      have b : (s \ u).card ≤ 144*R*2^r := by
        apply annular hr h
        · intro n hn
          obtain ⟨hs,hnu⟩ := mem_sdiff.mp hn
          have h' : 14*T^2 < 5*n := lt_of_not_ge fun h => hnu (mem_filter.mpr ⟨hs,h⟩)
          exact ⟨by nlinarith [Nat.pow_le_pow_left ht.2.2.1 2],bounds n hs⟩
        · exact fun n hn => bad n (mem_sdiff.mp hn).1
      rw [← card_sdiff_add_card_eq_card us]
      exact (Nat.add_le_add b a).trans (by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))
    · have sub : s ⊆ range (3*R^2+1) := fun n hn =>
        mem_range.mpr (by have := bounds n hn; omega)
      apply (card_le_card sub).trans
      rw [card_range]
      exact le_trans (by nlinarith : 3*R^2+1 ≤ 12000*R) (Nat.le_mul_of_pos_right _ (by positivity))

lemma survivors (r : ℕ) (s : Finset ℕ)
    (bounds : ∀ n ∈ s, n ≤ 9^r) (bad : ∀ n ∈ s, ∀ R : ℕ, 8*R^2 < 3*n → 5*n ≤ 14*R^2 →
      ∀ i a : ℕ, 4 ≤ a → R ≤ 2^a*3^(i+2+1) → 2^a*3^(i+2+1) ≤ 2*R →
        ∀ j < 2^a*3^(i+2), ¬ n ≡ polygonal (2*j) [MOD 2^a*3^(i+2+1)]) :
    s.card ≤ 12000*6^r := by
  have h := globalBound (r:=r) le_rfl (by positivity) s (by
    intro n hn
    rw [← pow_mul,mul_comm r,pow_mul]
    have : n ≤ (3^2)^r := bounds n hn
    omega) bad
  rw [show (6:ℕ)=3*2 from rfl,mul_pow,← mul_assoc]; exact h

lemma powerSaving (r : ℕ) (s : Finset ℕ)
    (bounds : ∀ n ∈ s, n ≤ 9^r) (bad : ∀ n ∈ s, ¬ IsRepresentable n) :
    s.card ≤ 12000*6^r :=
  survivors r s bounds (fun n hn => avoid_of_exception (bad n hn))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373421.main := by
  intro h₁ h₂
  refine ⟨⟨h₁.1.1,h₁.1.2.2⟩,?_⟩
  intro n hn
  obtain ⟨hp,he⟩ := hn
  rcases le_or_gt n (10^8) with l|l
  · exact h₁.2 ⟨hp,l,he⟩
  · exact (he (h₂ n l (avoid_of_exception he))).elim

end OMA.R_oeis_a373421_R2

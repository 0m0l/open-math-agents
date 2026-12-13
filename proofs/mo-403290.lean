import OMAStatements.S_mo_403290
import Mathlib
-- Credit: @pankajarm

namespace X211W4E

open OMA.S_mo_403290 ArithmeticFunction

theorem dvd_mul_iff_div_gcd (M a v : ℕ) (hM : 0 < M) :
    M ∣ a * v ↔ M / Nat.gcd a M ∣ v := by
  have hg : 0 < Nat.gcd a M := Nat.gcd_pos_of_pos_right _ hM
  obtain ⟨a', d, hcop, ha, hMd⟩ := Nat.exists_coprime a M
  have e2 : M / Nat.gcd a M = d := Nat.div_eq_of_eq_mul_left hg hMd
  rw [e2]
  generalize Nat.gcd a M = G at ha hMd hg
  subst ha hMd
  constructor
  · intro h
    have h' : G * d ∣ G * (a' * v) := by
      have : a' * G * v = G * (a' * v) := by ring
      rw [mul_comm G d, ← this]; exact h
    have := Nat.dvd_of_mul_dvd_mul_left hg h'
    exact hcop.symm.dvd_of_dvd_mul_left this
  · intro h
    have : a' * G * v = G * (a' * v) := by ring
    rw [this, mul_comm d G]
    exact Nat.mul_dvd_mul_left _ (Dvd.dvd.mul_left h a')

theorem card_ker (M : ℕ) [NeZero M] (c : ℤ) :
    (Finset.univ.filter fun x : ZMod M => (c : ZMod M) * x = 0).card = Nat.gcd c.natAbs M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set g := Nat.gcd c.natAbs M with hg
  set d := M / g with hd
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have hdg : d * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmem : ∀ x : ZMod M, (c : ZMod M) * x = 0 ↔ d ∣ x.val := by
    intro x
    rw [hd, ← dvd_mul_iff_div_gcd M c.natAbs x.val hM]
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [show (c : ZMod M) * ((x.val : ℕ) : ZMod M) = ((c * (x.val : ℤ) : ℤ) : ZMod M) by push_cast; ring,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have heq : (Finset.univ.filter fun x : ZMod M => (c : ZMod M) * x = 0) =
      (Finset.range g).image (fun j => ((d * j : ℕ) : ZMod M)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hmem]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_, ?_⟩
      · have hx := ZMod.val_lt x
        rw [hj, ← hdg] at hx
        have hd0 : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h | h
          · rw [h, zero_mul] at hdg; omega
          · exact h
        exact Nat.lt_of_mul_lt_mul_left hx
      · rw [← hj, ZMod.natCast_zmod_val]
    · rintro ⟨j, hj, rfl⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      · exact Dvd.intro j rfl
      · rw [← hdg]
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h, zero_mul] at hdg; omega
        · exact Nat.mul_lt_mul_of_pos_left hj h
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hdg; omega
    · exact h
  have hi' : d * i < M := by rw [← hdg]; exact Nat.mul_lt_mul_of_pos_left hi hd0
  have hj' : d * j < M := by rw [← hdg]; exact Nat.mul_lt_mul_of_pos_left hj hd0
  have := congrArg ZMod.val hij
  simp only at this
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  exact Nat.eq_of_mul_eq_mul_left hd0 this

end X211W4E

namespace X211W4E

open OMA.S_mo_403290 ArithmeticFunction

section Per

variable {M : ℕ} [NeZero M] (β : ZMod M) (h : ℕ) (hh : 0 < h) (hβ : β ^ h = 1)

include hh hβ in
theorem exists_per (x : ZMod M) : ∃ k, 0 < k ∧ β ^ k * x = x := ⟨h, hh, by rw [hβ, one_mul]⟩

/-- minimal period -/
def per (x : ZMod M) : ℕ := Nat.find (exists_per β h hh hβ x)

theorem per_spec (x : ZMod M) : 0 < per β h hh hβ x ∧ β ^ per β h hh hβ x * x = x :=
  Nat.find_spec (exists_per β h hh hβ x)

theorem per_min (x : ZMod M) (k : ℕ) (hk : k < per β h hh hβ x) (hk0 : 0 < k) :
    β ^ k * x ≠ x := fun e => Nat.find_min (exists_per β h hh hβ x) hk ⟨hk0, e⟩

theorem pow_mul_fix (x : ZMod M) (p t : ℕ) (hp : β ^ p * x = x) : β ^ (p * t) * x = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, mul_comm (β ^ (p * t)), mul_assoc, ih, hp]

theorem fix_iff (x : ZMod M) (n : ℕ) : β ^ n * x = x ↔ per β h hh hβ x ∣ n := by
  obtain ⟨hp0, hp⟩ := per_spec β h hh hβ x
  set p := per β h hh hβ x
  constructor
  · intro hn
    have e : β ^ (n % p) * x = x := by
      have h1 := Nat.div_add_mod n p
      have h2 : β ^ n * x = β ^ (n % p) * (β ^ (p * (n / p)) * x) := by
        conv_lhs => rw [← h1]
        rw [pow_add]; ring
      rw [pow_mul_fix β x p _ hp] at h2
      rw [← h2, hn]
    by_contra hnd
    have hm : n % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    exact per_min β h hh hβ x (n % p) (Nat.mod_lt _ hp0) (Nat.pos_of_ne_zero hm) e
  · rintro ⟨t, rfl⟩
    exact pow_mul_fix β x p t hp

theorem fix_iff' (x : ZMod M) (n : ℕ) : (β ^ n - 1) * x = 0 ↔ β ^ n * x = x := by
  rw [sub_mul, one_mul, sub_eq_zero]

theorem per_le (x : ZMod M) : per β h hh hβ x ≤ h :=
  Nat.le_of_dvd hh ((fix_iff β h hh hβ x h).mp (by rw [hβ, one_mul]))

include hh hβ in
theorem isUnit_pow (j : ℕ) : IsUnit (β ^ j) :=
  (IsUnit.of_mul_eq_one (a := β) (β ^ (h - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hh, hβ])).pow j

theorem per_mul (x : ZMod M) (j : ℕ) : per β h hh hβ (β ^ j * x) = per β h hh hβ x := by
  apply Nat.dvd_antisymm
  · rw [← fix_iff]
    have := (per_spec β h hh hβ x).2
    rw [mul_left_comm, this]
  · rw [← fix_iff]
    have := (per_spec β h hh hβ (β ^ j * x)).2
    apply (isUnit_pow β h hh hβ j).mul_left_cancel
    generalize per β h hh hβ (β ^ j * x) = p at this ⊢
    calc β ^ j * (β ^ p * x) = β ^ p * (β ^ j * x) := by ring
      _ = β ^ j * x := this

theorem reg_iff (α : ℤ) (hα : (α : ZMod M) = β) (x : ZMod M) :
    x ∈ coxeterRegularSet M α h ↔ per (α : ZMod M) h hh (hα ▸ hβ) x = h := by
  subst hα
  simp only [coxeterRegularSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · intro H
    apply le_antisymm (per_le _ h hh _ x)
    by_contra hlt
    push Not at hlt
    obtain ⟨hp0, hp⟩ := per_spec (α : ZMod M) h hh hβ x
    exact H _ hlt hp0 ((fix_iff' _ x _).mpr hp)
  · intro H k hk hk0 e
    rw [fix_iff', fix_iff _ h hh hβ, H] at e
    exact absurd (Nat.le_of_dvd hk0 e) (by omega)

end Per

end X211W4E

namespace X211W4E

open OMA.S_mo_403290 ArithmeticFunction

theorem fixset_card (M : ℕ) [NeZero M] (α : ℤ) (k : ℕ) :
    (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M := by
  rw [← card_ker M (α ^ k - 1)]
  unfold coxeterFixedSet
  congr 1
  ext x
  simp

theorem fix_card' (M : ℕ) [NeZero M] (α : ℤ) (k : ℕ) :
    (Finset.univ.filter fun x : ZMod M => (α : ZMod M) ^ k * x = x).card =
      Nat.gcd (α ^ k - 1).natAbs M := by
  rw [← fixset_card]
  unfold coxeterFixedSet
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (fix_iff' _ x k).symm

theorem pow_mod_h {M : ℕ} (β : ZMod M) (h : ℕ) (hβ : β ^ h = 1) (n : ℕ) : β ^ n = β ^ (n % h) := by
  conv_lhs => rw [← Nat.div_add_mod n h, pow_add, pow_mul, hβ, one_pow, one_mul]

theorem part1 (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) (hh : 1 ≤ h) (hβ : (α : ZMod M) ^ h = 1) :
      (∀ k : ℕ, (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M) ∧
      ((coxeterRegularSet M α h).card : ℤ) =
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) ∧
      h ∣ (coxeterRegularSet M α h).card := by
  have hh' : 0 < h := hh
  set β : ZMod M := (α : ZMod M) with hβdef
  have hreg : ∀ x, x ∈ coxeterRegularSet M α h ↔ per β h hh' hβ x = h := fun x => reg_iff β h hh' hβ α rfl x
  refine ⟨fixset_card M α, ?_, ?_⟩
  · -- Mobius inversion
    let f : ℕ → ℤ := fun e => ((Finset.univ.filter fun x => per β h hh' hβ x = e).card : ℤ)
    let g : ℕ → ℤ := fun n => ((Finset.univ.filter fun x : ZMod M => β ^ n * x = x).card : ℤ)
    have hsum : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n := by
      intro n hn
      simp only [f, g]
      rw [← Nat.cast_sum]
      congr 1
      have hs : (Finset.univ.filter fun x : ZMod M => β ^ n * x = x) =
          Finset.univ.filter fun x => per β h hh' hβ x ∣ n := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fix_iff β h hh' hβ x n
      rw [hs, Finset.card_eq_sum_card_fiberwise (f := per β h hh' hβ) (t := n.divisors)]
      · refine Finset.sum_congr rfl fun e he => ?_
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h'
          refine ⟨?_, h'⟩
          rw [h']; exact Nat.dvd_of_mem_divisors he
        · exact fun h' => h'.2
      · intro x hx
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2, by omega⟩
    have hmob := (sum_eq_iff_sum_mul_moebius_eq.mp hsum) h hh'
    simp only [Int.cast_id] at hmob
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => moebius a * g b)] at hmob
    have hf : f h = ((coxeterRegularSet M α h).card : ℤ) := by
      simp only [f]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hreg x).symm
    rw [← hf, ← hmob]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [g]
    rw [fix_card']
  · -- orbit counting
    set R := coxeterRegularSet M α h
    let O : ZMod M → Finset (ZMod M) := fun x => (Finset.range h).image fun j => β ^ j * x
    have hu : ∀ j : ℕ, IsUnit (β ^ j) := isUnit_pow β h hh' hβ
    have hRmul : ∀ x j, x ∈ R → β ^ j * x ∈ R := by
      intro x j hx
      rw [hreg] at hx ⊢
      rw [per_mul]; exact hx
    have hcard : ∀ r ∈ R, (O r).card = h := by
      intro r hr
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      simp only at hij
      by_contra hne
      have hpr := (hreg r).mp hr
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : β ^ (j - i) * r = r := by
          apply (hu i).mul_left_cancel
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, hij]
        rw [fix_iff β h hh' hβ, hpr] at this
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      · have : β ^ (i - j) * r = r := by
          apply (hu j).mul_left_cancel
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, hij]
        rw [fix_iff β h hh' hβ, hpr] at this
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hself : ∀ x, x ∈ O x := by
      intro x
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hh', by simp⟩
    have hsub : ∀ x r, x ∈ O r → O x ⊆ O r := by
      intro x r hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨(j + i) % h, Finset.mem_range.mpr (Nat.mod_lt _ hh'), ?_⟩
      rw [← pow_mod_h β h hβ, pow_add, mul_assoc]
    have hback : ∀ x r, x ∈ O r → r ∈ O x := by
      intro x r hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hi
      refine Finset.mem_image.mpr ⟨(h - i) % h, Finset.mem_range.mpr (Nat.mod_lt _ hh'), ?_⟩
      rw [← pow_mod_h β h hβ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le, hβ, one_mul]
    have hfib : ∀ r ∈ R, R.filter (fun x => O x = O r) = O r := by
      intro r hr
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hx⟩; rw [← hx]; exact hself x
      · intro hx
        refine ⟨?_, Finset.Subset.antisymm (hsub x r hx) (hsub r x (hback x r hx))⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hRmul r i hr
    rw [Finset.card_eq_sum_card_image O R]
    apply Finset.dvd_sum
    intro S hS
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hS
    rw [hfib r hr, hcard r hr]

end X211W4E

namespace X211W4E

open OMA.S_mo_403290 ArithmeticFunction

theorem sum_mu (n : ℕ) (hn : n ≠ 1) : ∑ d ∈ n.divisors, (moebius d : ℤ) = 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at this
  rw [this, one_apply_ne hn]

theorem cast_one_of_dvd (M a : ℕ) (ha : 1 ≤ a) (hd : M ∣ a - 1) : (a : ZMod M) = 1 := by
  have : a = (a - 1) + 1 := by omega
  rw [this, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add, Nat.cast_one]

theorem natAbs_q (q k : ℕ) (hq : 1 ≤ q) : ((q : ℤ) ^ k - 1).natAbs = q ^ k - 1 := by
  have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq
  have : (q : ℤ) ^ k - 1 = ((q ^ k - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub h1]; ring
  rw [this, Int.natAbs_natCast]

theorem part2 (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) [NeZero (q ^ n - 1)] :
    ((coxeterRegularSet (q ^ n - 1) (q : ℤ) n).card : ℤ) = irredPolyCountNum q n := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hβ : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = 1 := by
    have : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = ((q ^ n : ℕ) : ZMod (q ^ n - 1)) := by push_cast; rfl
    rw [this, cast_one_of_dvd _ _ h1 dvd_rfl]
  rw [(part1 (q ^ n - 1) (q : ℤ) n (by omega) hβ).2.1, irredPolyCountNum]
  have : ∀ d ∈ n.divisors, (moebius d : ℤ) * (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ) =
      (moebius d : ℤ) * (q ^ (n / d) : ℤ) - moebius d := by
    intro d hd
    rw [natAbs_q q _ (by omega), Nat.gcd_eq_left]
    · have : 1 ≤ q ^ (n / d) := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub this]; ring
    · exact Nat.pow_sub_one_dvd_pow_sub_one q (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_mu n (by omega), sub_zero]

theorem part4 (q n : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hodd : n % 2 = 1) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (-(q : ℤ)) n).card : ℤ) = irredPolyCountNum q n := by
  have hon : Odd n := Nat.odd_iff.mpr hodd
  have hβ : ((-(q : ℤ) : ℤ) : ZMod (q ^ n + 1)) ^ n = 1 := by
    have h0 : ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0 ⊢
    rw [Odd.neg_pow hon]
    linear_combination -h0
  rw [(part1 (q ^ n + 1) (-(q : ℤ)) n (by omega) hβ).2.1, irredPolyCountNum]
  have : ∀ d ∈ n.divisors, (moebius d : ℤ) *
      (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
      (moebius d : ℤ) * (q ^ (n / d) : ℤ) + moebius d := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hodd' : Odd (n / d) := Odd.of_dvd_nat hon (Nat.div_dvd_of_dvd hdn)
    have hd_odd : Odd d := Odd.of_dvd_nat hon hdn
    have e : ((-(q : ℤ)) ^ (n / d) - 1).natAbs = q ^ (n / d) + 1 := by
      rw [Odd.neg_pow hodd']
      have : -(q : ℤ) ^ (n / d) - 1 = -((q ^ (n / d) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [e, Nat.gcd_eq_left]
    · push_cast; ring
    · have := Odd.nat_add_dvd_pow_add_pow (q ^ (n / d)) 1 hd_odd
      rwa [← pow_mul, Nat.div_mul_cancel hdn, one_pow] at this
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, sum_mu n (by omega), add_zero]

theorem gcd3' (q : ℕ) (hq : 2 ≤ q) (k m : ℕ) :
    Nat.gcd (q ^ k - 1) ((q ^ (k * m) - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) m := by
  have hA : q ^ k - 1 = (q - 1) * ((q ^ k - 1) / (q - 1)) :=
    (Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q k)).symm
  set A := (q ^ k - 1) / (q - 1)
  set S := ∑ i ∈ Finset.range m, (q ^ k) ^ i with hSdef
  have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (k * m) := Nat.one_le_pow _ _ (by omega)
  have hS : q ^ (k * m) - 1 = (q ^ k - 1) * S := by
    zify [h1, h2]
    rw [pow_mul, hSdef]
    push_cast
    rw [mul_comm]
    exact (geom_sum_mul _ _).symm
  have hq1 : 0 < q - 1 := by omega
  have e : (q ^ (k * m) - 1) / (q - 1) = A * S := by
    rw [hS, hA, mul_assoc, Nat.mul_div_cancel_left _ hq1]
  rw [e, hA, mul_comm (q - 1) A, Nat.gcd_mul_left]
  congr 1
  have hmod : S ≡ m [MOD q - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hq' : (q : ZMod (q - 1)) = 1 := cast_one_of_dvd (q - 1) q (by omega) dvd_rfl
    rw [hSdef]
    push_cast
    simp [hq']
  rw [Nat.gcd_comm, hmod.gcd_eq, Nat.gcd_comm]

theorem gcd3 (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) (hk : k ∣ n) :
    Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
  obtain ⟨m, hm⟩ := hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  rw [hm, Nat.mul_div_cancel_left m hk0]
  exact gcd3' q hq k m

theorem part3a (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q ^ n - 1) / (q - 1))] :
    ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℤ) *
          (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ) := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hβ : ((q : ℤ) : ZMod ((q ^ n - 1) / (q - 1))) ^ n = 1 := by
    have : ((q : ℤ) : ZMod ((q ^ n - 1) / (q - 1))) ^ n =
        ((q ^ n : ℕ) : ZMod ((q ^ n - 1) / (q - 1))) := by push_cast; rfl
    rw [this, cast_one_of_dvd _ _ h1 (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one q n))]
  rw [(part1 _ (q : ℤ) n hn hβ).2.1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  rw [natAbs_q q _ (by omega), gcd3 q n hq hn (n / d) (Nat.div_dvd_of_dvd hdn),
    Nat.div_div_self hdn (by omega)]

theorem part3b (q : ℕ) (hq : 2 ≤ q) [NeZero ((q ^ 2 - 1) / (q - 1))] :
    (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card / 2 =
      if q % 2 = 0 then q / 2 else (q - 1) / 2 := by
  have h := part3a q 2 hq (by norm_num)
  generalize (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card = c at h ⊢
  rw [Nat.Prime.divisors Nat.prime_two] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, moebius_apply_one,
    moebius_apply_prime Nat.prime_two] at h
  have e1 : (q ^ (2 / 1) - 1) / (q - 1) = q + 1 := by
    rw [show q ^ (2 / 1) - 1 = (q - 1) * (q + 1) by
      rw [Nat.div_one]
      zify [Nat.one_le_pow 2 q (by omega), (show 1 ≤ q by omega)]
      ring]
    rw [Nat.mul_div_cancel_left _ (by omega)]
  have e2 : (q ^ (2 / 2) - 1) / (q - 1) = 1 := by
    rw [Nat.div_self (by norm_num), pow_one, Nat.div_self (by omega)]
  rw [e1, e2, Nat.gcd_one_right] at h
  rcases Nat.even_or_odd q with he | ho
  · have hg : Nat.gcd (q - 1) 2 = 1 := by
      apply Nat.Coprime.gcd_eq_one
      rw [Nat.coprime_two_right]
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    rw [hg] at h
    have hc : c = q := by
      have : (c : ℤ) = q := by
        rw [h]; push_cast; ring
      exact_mod_cast this
    rw [hc, if_pos (Nat.even_iff.mp he)]
  · have hg : Nat.gcd (q - 1) 2 = 2 := by
      apply Nat.gcd_eq_right
      obtain ⟨r, hr⟩ := ho
      exact ⟨r, by omega⟩
    rw [hg] at h
    have hc : c = q - 1 := by
      have : (c : ℤ) = ((q - 1 : ℕ) : ℤ) := by
        rw [h]; push_cast [Nat.cast_sub (show 1 ≤ q by omega)]; ring
      exact_mod_cast this
    rw [hc, if_neg (by have := Nat.odd_iff.mp ho; omega)]

end X211W4E

namespace X211W4E

open OMA.S_mo_403290 ArithmeticFunction

theorem zmod_pow_one (g q k : ℕ) (hq : 1 ≤ q) (hd : g ∣ q ^ k - 1) : (q : ZMod g) ^ k = 1 := by
  have := cast_one_of_dvd g (q ^ k) (Nat.one_le_pow _ _ hq) hd
  push_cast at this; exact this

theorem zmod_pow_neg (g q n : ℕ) (hd : g ∣ q ^ n + 1) : (q : ZMod g) ^ n = -1 := by
  have := (ZMod.natCast_eq_zero_iff (q ^ n + 1) g).mpr hd
  push_cast at this
  linear_combination this

theorem gcd5 (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) (hk : k ∣ 2 * n) :
    Nat.gcd (q ^ k - 1) (q ^ n + 1) = if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
  set g := Nat.gcd (q ^ k - 1) (q ^ n + 1) with hgdef
  have hg1 : g ∣ q ^ k - 1 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ q ^ n + 1 := Nat.gcd_dvd_right _ _
  have hX : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  split_ifs with hkn
  · have hg2' : g ∣ 2 := by
      have a1 := zmod_pow_one g q k (by omega) hg1
      have a2 := zmod_pow_neg g q n hg2
      obtain ⟨t, ht⟩ := hkn
      rw [ht, pow_mul, a1, one_pow] at a2
      have : ((2 : ℕ) : ZMod g) = 0 := by push_cast; linear_combination a2
      exact (ZMod.natCast_eq_zero_iff 2 g).mp this
    rcases Nat.even_or_odd q with he | ho
    · have hqe : q % 2 = 0 := Nat.even_iff.mp he
      have hXe : q ^ k % 2 = 0 := by
        rw [Nat.pow_mod, hqe, zero_pow (by omega)]; norm_num
      have hgc : Nat.gcd (q - 1) 2 = 1 := by
        apply Nat.Coprime.gcd_eq_one
        rw [Nat.coprime_two_right, Nat.odd_iff]; omega
      rw [hgc]
      rcases (Nat.dvd_prime Nat.prime_two).mp hg2' with h | h
      · exact h
      · exfalso; rw [h] at hg1; omega
    · have hqo : q % 2 = 1 := Nat.odd_iff.mp ho
      have hXo : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqo, one_pow]; norm_num
      have hYo : q ^ n % 2 = 1 := by rw [Nat.pow_mod, hqo, one_pow]; norm_num
      have hgc : Nat.gcd (q - 1) 2 = 2 := Nat.gcd_eq_right (by omega)
      rw [hgc]
      apply Nat.dvd_antisymm hg2'
      exact Nat.dvd_gcd (by omega) (by omega)
  · have hkeven : 2 ∣ k := by
      by_contra hodd
      have hcop : Nat.Coprime k 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]; omega
      exact hkn (hcop.dvd_of_dvd_mul_left hk)
    obtain ⟨j, rfl⟩ := hkeven
    have hj0 : 0 < j := by omega
    have hjn : j ∣ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hk
    obtain ⟨m, hm⟩ := hjn
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ho
      · exfalso; apply hkn; exact ⟨t, by rw [hm, ht]; ring⟩
      · exact ho
    rw [Nat.mul_div_cancel_left j (by norm_num)]
    have hY : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    apply Nat.dvd_antisymm
    · obtain ⟨t, ht⟩ := hmodd
      have a1 := zmod_pow_one g q (2 * j) (by omega) hg1
      have a2 := zmod_pow_neg g q n hg2
      rw [hm, ht, show j * (2 * t + 1) = (2 * j) * t + j by ring, pow_add, pow_mul, a1,
        one_pow, one_mul] at a2
      have : ((q ^ j + 1 : ℕ) : ZMod g) = 0 := by push_cast; rw [a2]; ring
      exact (ZMod.natCast_eq_zero_iff _ g).mp this
    · apply Nat.dvd_gcd
      · refine ⟨q ^ j - 1, ?_⟩
        zify [hX, hY]
        ring
      · have := Odd.nat_add_dvd_pow_add_pow (q ^ j) 1 hmodd
        rwa [← pow_mul, ← hm, one_pow] at this

theorem part5 (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (q : ℤ) (2 * n)).card : ℤ) =
      (∑ d ∈ n.divisors.filter (fun d => d % 2 = 1),
        (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) + 1 : ℕ) : ℤ)) +
      (Nat.gcd (q - 1) 2 : ℤ) *
        ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (2 * e) : ℤ) := by
  have hβ : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) = 1 := by
    have := zmod_pow_neg (q ^ n + 1) q n dvd_rfl
    push_cast
    rw [pow_mul', this]; norm_num
  rw [(part1 (q ^ n + 1) (q : ℤ) (2 * n) (by omega) hβ).2.1]
  rw [← Finset.sum_filter_add_sum_filter_not (2 * n).divisors (fun d => d % 2 = 1)]
  congr 1
  · have hset : (2 * n).divisors.filter (fun d => d % 2 = 1) =
        n.divisors.filter (fun d => d % 2 = 1) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hodd⟩
        have hcop : Nat.Coprime d 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; exact hodd
        exact ⟨⟨hcop.dvd_of_dvd_mul_left hd, by omega⟩, hodd⟩
      · rintro ⟨⟨hd, _⟩, hodd⟩
        exact ⟨⟨Dvd.dvd.mul_left hd 2, by omega⟩, hodd⟩
    rw [hset]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, hodd⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have e1 : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
    have hnk : ¬ (2 * (n / d) ∣ n) := by
      intro h
      have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0
      have : 2 * (n / d) ∣ d * (n / d) := by rwa [Nat.mul_div_cancel' hdn]
      have h2 : 2 ∣ d := Nat.dvd_of_mul_dvd_mul_right hnd this
      omega
    rw [natAbs_q q _ (by omega), e1, gcd5 q n hq hn _ (by rw [← e1]; exact Nat.div_dvd_of_dvd (Dvd.dvd.mul_left hdn 2)),
      if_neg hnk, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hset : (2 * n).divisors.filter (fun d => ¬ d % 2 = 1) =
        n.divisors.image (fun e => 2 * e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hev⟩
        obtain ⟨e, he⟩ : 2 ∣ d := by omega
        subst he
        exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, by omega⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, by omega⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hen := Nat.dvd_of_mem_divisors he
    have e1 : 2 * n / (2 * e) = n / e := Nat.mul_div_mul_left n e (by norm_num)
    rw [natAbs_q q _ (by omega), e1,
      gcd5 q n hq hn _ (Dvd.dvd.mul_left (Nat.div_dvd_of_dvd hen) 2),
      if_pos (Nat.div_dvd_of_dvd hen)]
    ring

end X211W4E

theorem OMA.solution : type_of% @OMA.S_mo_403290.main :=
  ⟨fun M _ α h hh hβ => X211W4E.part1 M α h hh hβ,
   fun q n hq hn _ => X211W4E.part2 q n hq hn,
   fun q n hq hn => ⟨fun k hk => X211W4E.gcd3 q n hq hn k hk, X211W4E.part3a q n hq hn⟩,
   fun q hq _ => X211W4E.part3b q hq,
   fun q n hq hn hodd _ => X211W4E.part4 q n hq hn hodd,
   fun q n hq hn => ⟨fun k hk => X211W4E.gcd5 q n hq hn k hk, X211W4E.part5 q n hq hn⟩⟩

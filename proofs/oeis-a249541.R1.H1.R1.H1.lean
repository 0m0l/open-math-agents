import OMAReductions.R_oeis_a249541_R1_H1_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Lower bound `193 ≤ k.primeFactors.card` for `3 * k.totient = k + 1`

Proves `oeis-a249541.R1.H1.R1.H1`: if `5 ≤ k`, `Odd k`, `¬ 3 ∣ k`, and `3 * k.totient = k + 1`,
then `193 ≤ k.primeFactors.card`.

We split on whether `5 ∣ k` and whether `7 ∣ k`. Because `3 * φ(k) = k + 1` implies `¬ q ∣ (p - 1)`
for all `p, q ∈ k.primeFactors`, each branch excludes primes congruent to `1 mod 5` or `1 mod 7`.
In all four branches, the 192 smallest allowed primes already satisfy
`10004 * ∏ q ≤ 30000 * ∏ (q - 1)`, verified via balanced binary-tree products,
forcing `4 * k ≤ 10000` (`k ≤ 2500`) and hence `k.primeFactors.card ≤ 3`, which contradicts `5 ≤ k`.
-/

-- Step oeis-a249541.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a249541.R1.H1.R1
-- Credit: @emirhanbakir

namespace OMA_oeis_a249541_R1_H1_R1_H1

private lemma no_dvd_pred_of_totient_eq {k p q : ℕ}
    (heq : 3 * k.totient = k + 1)
    (hp : p ∈ k.primeFactors) (hq : q ∈ k.primeFactors) :
    ¬ q ∣ (p - 1) := by
  intro hdvd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
  have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
  have hptot : p - 1 ∣ k.totient := by
    rw [← Nat.totient_prime hpp]
    exact Nat.totient_dvd_of_dvd hpk
  have hqtot : q ∣ k.totient := hdvd.trans hptot
  have hqk1 : q ∣ k + 1 := by
    rw [← heq]
    exact dvd_mul_of_dvd_right hqtot 3
  have hq1 : q ∣ 1 := (Nat.dvd_add_right hqk).mp hqk1
  exact hqp.not_dvd_one hq1

private lemma mod_ne_one_of_dvd {k p q : ℕ}
    (heq : 3 * k.totient = k + 1)
    (hp : p ∈ k.primeFactors) (hq : q ∈ k.primeFactors) :
    p % q ≠ 1 := by
  intro hmod
  apply no_dvd_pred_of_totient_eq heq hp hq
  have hdiv := Nat.div_add_mod p q
  rw [hmod] at hdiv
  exact ⟨p / q, by omega⟩

private lemma totient_mul_prod_eq (k : ℕ) :
    k.totient * ∏ p ∈ k.primeFactors, p = k * ∏ p ∈ k.primeFactors, (p - 1) := by
  induction k using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p e hp hpa he ih =>
    have ha0 : a ≠ 0 := by
      intro h; subst h; simp at hpa
    have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    have hcop : (p ^ e).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left e
    have hpf : (p ^ e * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul hpe0 ha0, Nat.primeFactors_pow p he.ne', hp.primeFactors,
        Finset.singleton_union]
    have hpnot : p ∉ a.primeFactors := by
      intro hm; exact hpa (Nat.dvd_of_mem_primeFactors hm)
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he, hpf,
      Finset.prod_insert hpnot, Finset.prod_insert hpnot]
    have hpow : p ^ (e - 1) * p = p ^ e := by
      conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ]
    calc p ^ (e - 1) * (p - 1) * a.totient * (p * ∏ q ∈ a.primeFactors, q)
        = (p ^ (e - 1) * p) * (p - 1) * (a.totient * ∏ q ∈ a.primeFactors, q) := by ring
      _ = p ^ e * (p - 1) * (a * ∏ q ∈ a.primeFactors, (q - 1)) := by rw [hpow, ih]
      _ = p ^ e * a * ((p - 1) * ∏ q ∈ a.primeFactors, (q - 1)) := by ring

private lemma prod_ratio_le_of_le_card {S Q : Finset ℕ} {M : ℕ}
    (hM : 2 ≤ M)
    (hcard : S.card ≤ Q.card)
    (hsub : ∀ p ∈ S, p ≤ M → p ∈ Q)
    (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ M) :
    (∏ q ∈ Q, (q - 1)) * (∏ p ∈ S, p) ≤ (∏ q ∈ Q, q) * (∏ p ∈ S, (p - 1)) := by
  let Ss := S.filter (· ≤ M)
  let Sb := S.filter (fun p => ¬ p ≤ M)
  have hSdisj : Disjoint Ss Sb := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hSunion : Ss ∪ Sb = S := by
    ext x; simp only [Ss, Sb, Finset.mem_union, Finset.mem_filter]; tauto
  have hSsub : Ss ⊆ Q := fun p hp => by
    have := Finset.mem_filter.mp hp
    exact hsub p this.1 this.2
  let Qu := Q \ Ss
  have hQdisj : Disjoint Ss Qu := Finset.disjoint_sdiff
  have hQunion : Ss ∪ Qu = Q := Finset.union_sdiff_of_subset hSsub
  have hcard_le : Sb.card ≤ Qu.card := by
    have h1 : Ss.card + Sb.card = S.card := by
      rw [← Finset.card_union_of_disjoint hSdisj, hSunion]
    have h2 : Ss.card + Qu.card = Q.card := by
      rw [← Finset.card_union_of_disjoint hQdisj, hQunion]
    omega
  have hSb_prod : (M - 1) ^ Sb.card * ∏ p ∈ Sb, p ≤ M ^ Sb.card * ∏ p ∈ Sb, (p - 1) := by
    calc (M - 1) ^ Sb.card * ∏ p ∈ Sb, p
        = ∏ p ∈ Sb, ((M - 1) * p) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ p ∈ Sb, (M * (p - 1)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hgt : M < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
          have : (M - 1) * p + p = M * p := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ M)
            calc (M - 1) * p + p = (M - 1 + 1) * p := by ring
              _ = M * p := by rw [this]
          have : M * (p - 1) + M = M * p := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ p)
            calc M * (p - 1) + M = M * (p - 1 + 1) := by ring
              _ = M * p := by rw [this]
          omega
      _ = M ^ Sb.card * ∏ p ∈ Sb, (p - 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hQu_prod : (∏ q ∈ Qu, (q - 1)) * M ^ Qu.card ≤ (∏ q ∈ Qu, q) * (M - 1) ^ Qu.card := by
    calc (∏ q ∈ Qu, (q - 1)) * M ^ Qu.card
        = ∏ q ∈ Qu, ((q - 1) * M) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ q ∈ Qu, (q * (M - 1)) := by
          refine Finset.prod_le_prod' fun q hq => ?_
          have hqM := hQ q (Finset.mem_sdiff.mp hq).1
          have : (q - 1) * M + M = q * M := by
            have := Nat.sub_add_cancel hqM.1
            calc (q - 1) * M + M = (q - 1 + 1) * M := by ring
              _ = q * M := by rw [this]
          have : q * (M - 1) + q = q * M := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ M)
            calc q * (M - 1) + q = q * (M - 1 + 1) := by ring
              _ = q * M := by rw [this]
          omega
      _ = (∏ q ∈ Qu, q) * (M - 1) ^ Qu.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpow_le : M ^ Sb.card * (M - 1) ^ Qu.card ≤ M ^ Qu.card * (M - 1) ^ Sb.card := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard_le
    rw [hd, pow_add, pow_add]
    have hd_le : (M - 1) ^ d ≤ M ^ d := Nat.pow_le_pow_left (by omega) d
    calc M ^ Sb.card * ((M - 1) ^ Sb.card * (M - 1) ^ d)
        = (M ^ Sb.card * (M - 1) ^ Sb.card) * (M - 1) ^ d := by ring
      _ ≤ (M ^ Sb.card * (M - 1) ^ Sb.card) * M ^ d := Nat.mul_le_mul_left _ hd_le
      _ = M ^ Sb.card * M ^ d * (M - 1) ^ Sb.card := by ring
  have hpos : 0 < M ^ Qu.card * (M - 1) ^ Sb.card :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hmid : (∏ q ∈ Qu, (q - 1)) * (∏ p ∈ Sb, p) ≤ (∏ q ∈ Qu, q) * (∏ p ∈ Sb, (p - 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (M ^ Qu.card * (M - 1) ^ Sb.card) * ((∏ q ∈ Qu, (q - 1)) * ∏ p ∈ Sb, p)
        = ((∏ q ∈ Qu, (q - 1)) * M ^ Qu.card) * ((M - 1) ^ Sb.card * ∏ p ∈ Sb, p) := by ring
      _ ≤ ((∏ q ∈ Qu, q) * (M - 1) ^ Qu.card) * (M ^ Sb.card * ∏ p ∈ Sb, (p - 1)) :=
          Nat.mul_le_mul hQu_prod hSb_prod
      _ = (M ^ Sb.card * (M - 1) ^ Qu.card) * ((∏ q ∈ Qu, q) * ∏ p ∈ Sb, (p - 1)) := by ring
      _ ≤ (M ^ Qu.card * (M - 1) ^ Sb.card) * ((∏ q ∈ Qu, q) * ∏ p ∈ Sb, (p - 1)) :=
          Nat.mul_le_mul_right _ hpow_le
  rw [← hQunion, ← hSunion, Finset.prod_union hQdisj, Finset.prod_union hSdisj,
    Finset.prod_union hQdisj, Finset.prod_union hSdisj]
  calc (∏ q ∈ Ss, (q - 1)) * (∏ q ∈ Qu, (q - 1)) * ((∏ p ∈ Ss, p) * ∏ p ∈ Sb, p)
      = ((∏ q ∈ Ss, (q - 1)) * ∏ p ∈ Ss, p) * ((∏ q ∈ Qu, (q - 1)) * ∏ p ∈ Sb, p) := by ring
    _ ≤ ((∏ q ∈ Ss, (q - 1)) * ∏ p ∈ Ss, p) * ((∏ q ∈ Qu, q) * ∏ p ∈ Sb, (p - 1)) :=
        Nat.mul_le_mul_left _ hmid
    _ = (∏ q ∈ Ss, q) * (∏ q ∈ Qu, q) * ((∏ p ∈ Ss, (p - 1)) * ∏ p ∈ Sb, (p - 1)) := by ring

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDivFrom n (d + 2) fuel

private lemma noDivFrom_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → noDivFrom p d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro d hd
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
      have hlt : d < p := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · exact ih (d + 2) (by omega)

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivFrom n 3 23

private lemma isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  split_ifs with h1 h2 h3
  · have := hp.two_le; omega
  · rfl
  · exfalso
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  · exact noDivFrom_of_prime hp 23 3 (by omega)

private lemma isPrimeBool_ge_two {n : ℕ} (h : isPrimeBool n = true) : 2 ≤ n := by
  by_contra hlt
  have hlt' : n < 2 := by omega
  simp [isPrimeBool, hlt'] at h

/-- Structural binary tree over `[lo, lo + 2^d)`, reducing cleanly in `decide`. -/
private def filterPow2 (filt : ℕ → Bool) (M : ℕ) : ℕ → ℕ → List ℕ
  | 0, lo => if lo ≤ M then (if isPrimeBool lo && filt lo then [lo] else []) else []
  | d + 1, lo =>
    if M < lo then []
    else filterPow2 filt M d lo ++ filterPow2 filt M d (lo + 2 ^ d)

private lemma mem_filterPow2_iff (filt : ℕ → Bool) (M : ℕ) :
    ∀ d lo x, x ∈ filterPow2 filt M d lo ↔
      lo ≤ x ∧ x < lo + 2 ^ d ∧ x ≤ M ∧ isPrimeBool x = true ∧ filt x = true := by
  intro d
  induction d with
  | zero =>
    intro lo x
    simp only [filterPow2, pow_zero]
    split_ifs with hM hpf
    · simp only [List.mem_singleton, Bool.and_eq_true] at hpf ⊢
      constructor
      · rintro rfl; exact ⟨le_rfl, by omega, hM, hpf.1, hpf.2⟩
      · rintro ⟨h1, h2, _, _, _⟩; omega
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro h1 h2 _ hp hf
      have hx : x = lo := by omega
      subst hx
      exact hpf (by simp [hp, hf])
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro h1 h2 hxM _ _
      omega
  | succ d ih =>
    intro lo x
    simp only [filterPow2]
    split_ifs with hM
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro h1 _ hxM _ _
      omega
    · simp only [List.mem_append, ih lo, ih (lo + 2 ^ d)]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [hpow]
      constructor
      · rintro (⟨a, b, c, p, f⟩ | ⟨a, b, c, p, f⟩) <;> exact ⟨by omega, by omega, c, p, f⟩
      · rintro ⟨a, b, c, p, f⟩
        by_cases hx : x < lo + 2 ^ d
        · exact Or.inl ⟨a, hx, c, p, f⟩
        · exact Or.inr ⟨by omega, by omega, c, p, f⟩

private lemma nodup_filterPow2 (filt : ℕ → Bool) (M : ℕ) :
    ∀ d lo, (filterPow2 filt M d lo).Nodup := by
  intro d
  induction d with
  | zero =>
    intro lo
    simp only [filterPow2]
    split_ifs <;> simp
  | succ d ih =>
    intro lo
    simp only [filterPow2]
    split_ifs with hM
    · simp
    · rw [List.nodup_append]
      refine ⟨ih lo, ih _, fun a ha b hb hab => ?_⟩
      subst hab
      have ha' := (mem_filterPow2_iff filt M d lo a).mp ha
      have hb' := (mem_filterPow2_iff filt M d (lo + 2 ^ d) a).mp hb
      omega

private def mkList (M : ℕ) (filt : ℕ → Bool) : List ℕ :=
  filterPow2 filt M 11 0

private lemma mkList_nodup (M : ℕ) (filt : ℕ → Bool) : (mkList M filt).Nodup :=
  nodup_filterPow2 filt M 11 0

private lemma mem_mkList_of_prime {M : ℕ} {filt : ℕ → Bool} {p : ℕ}
    (hM : M < 2048) (hp : p.Prime) (hle : p ≤ M) (hf : filt p = true) :
    p ∈ mkList M filt := by
  rw [mkList, mem_filterPow2_iff]
  have h211 : (2 : ℕ) ^ 11 = 2048 := rfl
  exact ⟨Nat.zero_le p, by omega, hle, isPrimeBool_of_prime hp, hf⟩

private lemma mkList_bounds {M : ℕ} {filt : ℕ → Bool} {q : ℕ}
    (hq : q ∈ mkList M filt) : 1 ≤ q ∧ q ≤ M := by
  rw [mkList, mem_filterPow2_iff] at hq
  rcases hq with ⟨_, _, hle, hpb, _⟩
  have h2 := isPrimeBool_ge_two hpb
  omega

private lemma prod_toFinset_map (L : List ℕ) (h : L.Nodup) (f : ℕ → ℕ) :
    ∏ q ∈ L.toFinset, f q = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.prod_insert (by simp [h.1]), List.map_cons, List.prod_cons,
      ih h.2]

private def treeCount (filt : ℕ → Bool) (M : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if lo ≤ M then (if isPrimeBool lo && filt lo then 1 else 0) else 0
  | d + 1, lo =>
    if M < lo then 0
    else treeCount filt M d lo + treeCount filt M d (lo + 2 ^ d)

private lemma treeCount_eq_length (filt : ℕ → Bool) (M : ℕ) :
    ∀ d lo, treeCount filt M d lo = (filterPow2 filt M d lo).length := by
  intro d
  induction d with
  | zero =>
    intro lo
    simp only [treeCount, filterPow2]
    split_ifs <;> rfl
  | succ d ih =>
    intro lo
    simp only [treeCount, filterPow2]
    split_ifs with hM
    · rfl
    · rw [List.length_append, ih lo, ih (lo + 2 ^ d)]

private def treeProd (g : ℕ → ℕ) (filt : ℕ → Bool) (M : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if lo ≤ M then (if isPrimeBool lo && filt lo then g lo else 1) else 1
  | d + 1, lo =>
    if M < lo then 1
    else treeProd g filt M d lo * treeProd g filt M d (lo + 2 ^ d)

private lemma treeProd_eq_prod (g : ℕ → ℕ) (filt : ℕ → Bool) (M : ℕ) :
    ∀ d lo, treeProd g filt M d lo = ((filterPow2 filt M d lo).map g).prod := by
  intro d
  induction d with
  | zero =>
    intro lo
    simp only [treeProd, filterPow2]
    split_ifs <;> simp
  | succ d ih =>
    intro lo
    simp only [treeProd, filterPow2]
    split_ifs with hM
    · simp
    · rw [List.map_append, List.prod_append, ih lo, ih (lo + 2 ^ d)]

private lemma k_bound_of_list {k M A D : ℕ} {filt : ℕ → Bool}
    (hM : 2 ≤ M ∧ M < 2048)
    (heq : 3 * k.totient = k + 1)
    (hcard : k.primeFactors.card ≤ (mkList M filt).length)
    (hfilt : ∀ p ∈ k.primeFactors, filt p = true)
    (hprod : (D + A) * ((mkList M filt).map id).prod ≤
        3 * D * ((mkList M filt).map (· - 1)).prod) :
    A * k ≤ D := by
  have hnodup : (mkList M filt).Nodup := mkList_nodup M filt
  let Q : Finset ℕ := (mkList M filt).toFinset
  have hQcard : Q.card = (mkList M filt).length := List.toFinset_card_of_nodup hnodup
  have hQprod : ∏ q ∈ Q, q = ((mkList M filt).map id).prod :=
    prod_toFinset_map (mkList M filt) hnodup id
  have hQprod1 : ∏ q ∈ Q, (q - 1) = ((mkList M filt).map (· - 1)).prod :=
    prod_toFinset_map (mkList M filt) hnodup (fun q => q - 1)
  have hratio : (∏ q ∈ Q, (q - 1)) * (∏ p ∈ k.primeFactors, p) ≤
      (∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, (p - 1)) := by
    refine prod_ratio_le_of_le_card hM.1 (by rw [hQcard]; exact hcard) ?_ ?_
    · intro p hp hle
      exact List.mem_toFinset.mpr
        (mem_mkList_of_prime hM.2 (Nat.prime_of_mem_primeFactors hp) hle (hfilt p hp))
    · intro q hq
      exact mkList_bounds (List.mem_toFinset.mp hq)
  have hQpos : 0 < ∏ q ∈ Q, q :=
    Finset.prod_pos fun q hq => by have := (mkList_bounds (List.mem_toFinset.mp hq)).1; omega
  have hSpos : 0 < ∏ p ∈ k.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have htot := totient_mul_prod_eq k
  have h1 : (D + A) * (∏ q ∈ Q, q) ≤ 3 * D * (∏ q ∈ Q, (q - 1)) := by
    rw [hQprod, hQprod1]
    exact hprod
  have h2 : (D + A) * k * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, p)) ≤
      D * (k + 1) * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, p)) := by
    calc (D + A) * k * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, p))
        = ((D + A) * (∏ q ∈ Q, q)) * (k * (∏ p ∈ k.primeFactors, p)) := by ring
      _ ≤ (3 * D * (∏ q ∈ Q, (q - 1))) * (k * (∏ p ∈ k.primeFactors, p)) :=
          Nat.mul_le_mul_right _ h1
      _ = 3 * D * k * ((∏ q ∈ Q, (q - 1)) * (∏ p ∈ k.primeFactors, p)) := by ring
      _ ≤ 3 * D * k * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, (p - 1))) :=
          Nat.mul_le_mul_left _ hratio
      _ = 3 * D * (∏ q ∈ Q, q) * (k * (∏ p ∈ k.primeFactors, (p - 1))) := by ring
      _ = 3 * D * (∏ q ∈ Q, q) * (k.totient * (∏ p ∈ k.primeFactors, p)) := by rw [← htot]
      _ = D * (3 * k.totient) * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, p)) := by ring
      _ = D * (k + 1) * ((∏ q ∈ Q, q) * (∏ p ∈ k.primeFactors, p)) := by rw [heq]
  have h3 : (D + A) * k ≤ D * (k + 1) :=
    Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hQpos hSpos)
  nlinarith

private lemma prod_ge_5005_of_four_primes {k : ℕ}
    (hk0 : k ≠ 0) (ho : Odd k) (h3 : ¬ 3 ∣ k) (h4 : 4 ≤ k.primeFactors.card) :
    5005 ≤ k := by
  let Q4 : Finset ℕ := {5, 7, 11, 13}
  let Ss := k.primeFactors.filter (· ≤ 13)
  let Sb := k.primeFactors.filter (fun p => ¬ p ≤ 13)
  have hSdisj : Disjoint Ss Sb := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hSunion : Ss ∪ Sb = k.primeFactors := by
    ext x; simp only [Ss, Sb, Finset.mem_union, Finset.mem_filter]; tauto
  have hSsub : Ss ⊆ Q4 := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hle := (Finset.mem_filter.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have hpk := Nat.dvd_of_mem_primeFactors hmem
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpk)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpk
    have hp_ge5 : 5 ≤ p := by
      have := hpp.two_le
      have : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
      omega
    have hcases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Q4] <;> exact absurd hpp (by decide)
  let Qu := Q4 \ Ss
  have hQdisj : Disjoint Ss Qu := Finset.disjoint_sdiff
  have hQunion : Ss ∪ Qu = Q4 := Finset.union_sdiff_of_subset hSsub
  have hcard_le : Qu.card ≤ Sb.card := by
    have h1 : Ss.card + Sb.card = k.primeFactors.card := by
      rw [← Finset.card_union_of_disjoint hSdisj, hSunion]
    have h2 : Ss.card + Qu.card = 4 := by
      rw [← Finset.card_union_of_disjoint hQdisj, hQunion]; decide
    omega
  have hprod_le : ∏ q ∈ Q4, q ≤ ∏ p ∈ k.primeFactors, p := by
    rw [← hQunion, ← hSunion, Finset.prod_union hQdisj, Finset.prod_union hSdisj]
    refine Nat.mul_le_mul_left _ ?_
    calc ∏ q ∈ Qu, q ≤ ∏ _q ∈ Qu, 13 := by
          refine Finset.prod_le_prod' fun q hq => ?_
          have := (Finset.mem_sdiff.mp hq).1
          simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at this
          omega
      _ = 13 ^ Qu.card := Finset.prod_const _
      _ ≤ 13 ^ Sb.card := Nat.pow_le_pow_right (by omega) hcard_le
      _ = ∏ _p ∈ Sb, 13 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Sb, p := Finset.prod_le_prod' fun p hp => by
          have := (Finset.mem_filter.mp hp).2; omega
  have hQ4val : ∏ q ∈ Q4, q = 5005 := by decide
  have hdvd : ∏ p ∈ k.primeFactors, p ∣ k := Nat.prod_primeFactors_dvd k
  have hle_k : ∏ p ∈ k.primeFactors, p ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
  omega

private def f11 (n : ℕ) : Bool := decide (n = 5 ∨ n = 7 ∨ (11 ≤ n ∧ n % 5 ≠ 1 ∧ n % 7 ≠ 1))
private def f10 (n : ℕ) : Bool := decide (n = 5 ∨ (11 ≤ n ∧ n % 5 ≠ 1))
private def f01 (n : ℕ) : Bool := decide (n = 7 ∨ (11 ≤ n ∧ n % 7 ≠ 1))
private def f00 (n : ℕ) : Bool := decide (11 ≤ n)
private def f3  (n : ℕ) : Bool := decide (5 ≤ n)

private lemma c11_len : (mkList 1997 f11).length = 192 := by
  rw [mkList, ← treeCount_eq_length]; decide
private lemma c11_prod :
    (10000 + 4) * ((mkList 1997 f11).map id).prod ≤
      3 * 10000 * ((mkList 1997 f11).map (· - 1)).prod := by
  rw [mkList, ← treeProd_eq_prod, ← treeProd_eq_prod]; decide

private lemma c10_len : (mkList 1627 f10).length = 192 := by
  rw [mkList, ← treeCount_eq_length]; decide
private lemma c10_prod :
    (10000 + 4) * ((mkList 1627 f10).map id).prod ≤
      3 * 10000 * ((mkList 1627 f10).map (· - 1)).prod := by
  rw [mkList, ← treeProd_eq_prod, ← treeProd_eq_prod]; decide

private lemma c01_len : (mkList 1453 f01).length = 192 := by
  rw [mkList, ← treeCount_eq_length]; decide
private lemma c01_prod :
    (10000 + 4) * ((mkList 1453 f01).map id).prod ≤
      3 * 10000 * ((mkList 1453 f01).map (· - 1)).prod := by
  rw [mkList, ← treeProd_eq_prod, ← treeProd_eq_prod]; decide

private lemma c00_len : (mkList 1193 f00).length = 192 := by
  rw [mkList, ← treeCount_eq_length]; decide
private lemma c00_prod :
    (10000 + 4) * ((mkList 1193 f00).map id).prod ≤
      3 * 10000 * ((mkList 1193 f00).map (· - 1)).prod := by
  rw [mkList, ← treeProd_eq_prod, ← treeProd_eq_prod]; decide

private lemma c3_len : (mkList 11 f3).length = 3 := by
  rw [mkList, ← treeCount_eq_length]; decide
private lemma c3_prod :
    (10 + 8) * ((mkList 11 f3).map id).prod ≤
      3 * 10 * ((mkList 11 f3).map (· - 1)).prod := by
  rw [mkList, ← treeProd_eq_prod, ← treeProd_eq_prod]; decide

private lemma prime_ge_five {k p : ℕ} (ho : Odd k) (h3 : ¬ 3 ∣ k) (hp : p ∈ k.primeFactors) :
    5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpk := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpk)
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpk
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
  have := hpp.two_le
  omega

private lemma prime_ge_eleven {k p : ℕ} (ho : Odd k) (h3 : ¬ 3 ∣ k) (hp : p ∈ k.primeFactors)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7) : 11 ≤ p := by
  have hge5 := prime_ge_five ho h3 hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp6 : p ≠ 6 := by rintro rfl; exact absurd hpp (by decide)
  have hp8 : p ≠ 8 := by rintro rfl; exact absurd hpp (by decide)
  have hp9 : p ≠ 9 := by rintro rfl; exact absurd hpp (by decide)
  have hp10 : p ≠ 10 := by rintro rfl; exact absurd hpp (by decide)
  omega

end OMA_oeis_a249541_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a249541_R1_H1_R1.H1 := by
  intro k hk ho h3 heq
  by_contra hlt
  have hle192 : k.primeFactors.card ≤ 192 := by omega
  have hk0 : k ≠ 0 := by omega
  have h4k : 4 * k ≤ 10000 := by
    by_cases h5 : 5 ∣ k
    · have h5mem : 5 ∈ k.primeFactors := (by norm_num : Nat.Prime 5).mem_primeFactors h5 hk0
      by_cases h7 : 7 ∣ k
      · have h7mem : 7 ∈ k.primeFactors := (by norm_num : Nat.Prime 7).mem_primeFactors h7 hk0
        refine OMA_oeis_a249541_R1_H1_R1_H1.k_bound_of_list (by omega) heq
          (by rw [OMA_oeis_a249541_R1_H1_R1_H1.c11_len]; exact hle192) ?_
          OMA_oeis_a249541_R1_H1_R1_H1.c11_prod
        intro p hp
        simp only [OMA_oeis_a249541_R1_H1_R1_H1.f11, decide_eq_true_eq]
        by_cases hp5 : p = 5
        · exact Or.inl hp5
        · by_cases hp7 : p = 7
          · exact Or.inr (Or.inl hp7)
          · exact Or.inr (Or.inr ⟨OMA_oeis_a249541_R1_H1_R1_H1.prime_ge_eleven ho h3 hp hp5 hp7,
              OMA_oeis_a249541_R1_H1_R1_H1.mod_ne_one_of_dvd heq hp h5mem,
              OMA_oeis_a249541_R1_H1_R1_H1.mod_ne_one_of_dvd heq hp h7mem⟩)
      · refine OMA_oeis_a249541_R1_H1_R1_H1.k_bound_of_list (by omega) heq
          (by rw [OMA_oeis_a249541_R1_H1_R1_H1.c10_len]; exact hle192) ?_
          OMA_oeis_a249541_R1_H1_R1_H1.c10_prod
        intro p hp
        simp only [OMA_oeis_a249541_R1_H1_R1_H1.f10, decide_eq_true_eq]
        by_cases hp5 : p = 5
        · exact Or.inl hp5
        · have hp7 : p ≠ 7 := by rintro rfl; exact h7 (Nat.dvd_of_mem_primeFactors hp)
          exact Or.inr ⟨OMA_oeis_a249541_R1_H1_R1_H1.prime_ge_eleven ho h3 hp hp5 hp7,
            OMA_oeis_a249541_R1_H1_R1_H1.mod_ne_one_of_dvd heq hp h5mem⟩
    · by_cases h7 : 7 ∣ k
      · have h7mem : 7 ∈ k.primeFactors := (by norm_num : Nat.Prime 7).mem_primeFactors h7 hk0
        refine OMA_oeis_a249541_R1_H1_R1_H1.k_bound_of_list (by omega) heq
          (by rw [OMA_oeis_a249541_R1_H1_R1_H1.c01_len]; exact hle192) ?_
          OMA_oeis_a249541_R1_H1_R1_H1.c01_prod
        intro p hp
        simp only [OMA_oeis_a249541_R1_H1_R1_H1.f01, decide_eq_true_eq]
        by_cases hp7 : p = 7
        · exact Or.inl hp7
        · have hp5 : p ≠ 5 := by rintro rfl; exact h5 (Nat.dvd_of_mem_primeFactors hp)
          exact Or.inr ⟨OMA_oeis_a249541_R1_H1_R1_H1.prime_ge_eleven ho h3 hp hp5 hp7,
            OMA_oeis_a249541_R1_H1_R1_H1.mod_ne_one_of_dvd heq hp h7mem⟩
      · refine OMA_oeis_a249541_R1_H1_R1_H1.k_bound_of_list (by omega) heq
          (by rw [OMA_oeis_a249541_R1_H1_R1_H1.c00_len]; exact hle192) ?_
          OMA_oeis_a249541_R1_H1_R1_H1.c00_prod
        intro p hp
        simp only [OMA_oeis_a249541_R1_H1_R1_H1.f00, decide_eq_true_eq]
        have hp5 : p ≠ 5 := by rintro rfl; exact h5 (Nat.dvd_of_mem_primeFactors hp)
        have hp7 : p ≠ 7 := by rintro rfl; exact h7 (Nat.dvd_of_mem_primeFactors hp)
        exact OMA_oeis_a249541_R1_H1_R1_H1.prime_ge_eleven ho h3 hp hp5 hp7
  have hle3 : k.primeFactors.card ≤ 3 := by
    by_contra h4
    have h5005 := OMA_oeis_a249541_R1_H1_R1_H1.prod_ge_5005_of_four_primes hk0 ho h3 (by omega)
    omega
  have h8k : 8 * k ≤ 10 :=
    OMA_oeis_a249541_R1_H1_R1_H1.k_bound_of_list (by omega) heq
      (by rw [OMA_oeis_a249541_R1_H1_R1_H1.c3_len]; exact hle3)
      (fun p hp => by
        simp only [OMA_oeis_a249541_R1_H1_R1_H1.f3, decide_eq_true_eq]
        exact OMA_oeis_a249541_R1_H1_R1_H1.prime_ge_five ho h3 hp)
      OMA_oeis_a249541_R1_H1_R1_H1.c3_prod
  omega

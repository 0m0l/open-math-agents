import OMAStatements.S_mo_371011
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity

namespace Mathoverflow371011

/-- The finite set of prime numbers `p` satisfying `p ≤ y`. -/
noncomputable def primesUpTo (y : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime

/-- The outcome space `{0, 1}^{P(y) × {1, ..., κ}}` of prime congruence indicators
for primes `p ≤ y` and `κ` integer shifts. -/
abbrev SieveOutcome (y : ℝ) (κ : ℕ) : Type :=
  primesUpTo y → Fin κ → Bool

/-- The congruence-indicator profile `(X'_{p, i}(n))_{p ≤ y, i < κ}` of a natural number
`n`, taking value `true` when `n ≡ a i (mod p)` and `false` otherwise. -/
noncomputable def empiricalProfile (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) (n : ℕ) :
    SieveOutcome y κ :=
  fun p i => if (p.1 : ℤ) ∣ (n : ℤ) - a i then true else false

/-- The empirical probability mass function of `(X'_{p, i}(n))_{p ≤ y, i < κ}` when `n`
is drawn uniformly from `{1, ..., ⌊x⌋₊}`. -/
noncomputable def empiricalLaw (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => empiricalProfile y a n = σ)).card : ℝ) /
    (⌊x⌋₊ : ℝ)

/-- The local congruence-indicator profile `(1_{m ≡ a i (mod p)})_{i < κ}` of a residue
representative `m` modulo `p`. -/
def localProfile (p : ℕ) {κ : ℕ} (a : Fin κ → ℤ) (m : ℕ) : Fin κ → Bool :=
  fun i => if (p : ℤ) ∣ (m : ℤ) - a i then true else false

/-- The higher-dimensional Kubilius product model on `SieveOutcome y κ`: coordinates at
distinct primes `p ≤ y` are mutually independent, with marginal at `p` induced by a
uniformly random residue `m ∈ {0, ..., p - 1}` modulo `p`. -/
noncomputable def kubiliusLaw (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  ∏ p : primesUpTo y,
    (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
      (p.1 : ℝ)

/-- Total variation distance `(1 / 2) ∑_σ |P(σ) - Q(σ)|` between the empirical
congruence-indicator distribution and the higher-dimensional Kubilius model. -/
noncomputable def kubiliusTV (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : SieveOutcome y κ, |empiricalLaw x y a σ - kubiliusLaw y a σ|

/-- A general `κ`-dimensional local residue-partition model over primes `p ≤ y`: at each
prime `p`, a finite label type `Label p` with distinguished unsifted label `zero p` and
a `p`-periodic map `classify p : ℕ → Label p` having at most `κ` active residues in
`{0, ..., p - 1}`. This encompasses shift models, polynomial congruence tuples, and
arbitrary bounded-cardinality modular avoidance families including ramified or full
small primes `p ≤ κ`. -/
structure LocalSieveModel (y : ℝ) (κ : ℕ) where
  /-- Local label alphabet at modulus `p`. -/
  Label : ℕ → Type
  /-- Finiteness of each local label alphabet. -/
  instFintype : ∀ p, Fintype (Label p)
  /-- Decidable equality on each local label alphabet. -/
  instDecEq : ∀ p, DecidableEq (Label p)
  /-- Distinguished unsifted label at modulus `p`. -/
  zero : ∀ p, Label p
  /-- Local residue classification map at modulus `p`. -/
  classify : ∀ p, ℕ → Label p
  /-- Periodicity of `classify p` modulo `p` for every `p ∈ primesUpTo y`. -/
  periodic : ∀ p ∈ primesUpTo y, ∀ n : ℕ, classify p n = classify p (n % p)
  /-- Sieve-dimension condition: at most `κ` residues mod `p` are active. -/
  active_card_le : ∀ p ∈ primesUpTo y,
    ((Finset.range p).filter (fun m => classify p m ≠ zero p)).card ≤ κ

private instance {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (p : ℕ) :
    Fintype (M.Label p) := M.instFintype p

private instance {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (p : ℕ) :
    DecidableEq (M.Label p) := M.instDecEq p

/-- Outcome space of a general `LocalSieveModel y κ`. -/
abbrev LocalSieveModel.Outcome {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) : Type :=
  ∀ p : primesUpTo y, M.Label p.1

/-- Empirical residue-label profile of `n` under `M`. -/
def LocalSieveModel.profile {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (n : ℕ) :
    M.Outcome :=
  fun p => M.classify p.1 n

/-- Empirical law of `M.profile n` for `n` uniform on `{1, ..., ⌊x⌋₊}`. -/
noncomputable def LocalSieveModel.empLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (x : ℝ) (σ : M.Outcome) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => M.profile n = σ)).card : ℝ) / (⌊x⌋₊ : ℝ)

/-- Product Kubilius model law of `M` across `p ∈ primesUpTo y`. -/
noncomputable def LocalSieveModel.modLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (σ : M.Outcome) : ℝ :=
  ∏ p : primesUpTo y,
    (((Finset.range p.1).filter (fun m => M.classify p.1 m = σ p)).card : ℝ) /
      (p.1 : ℝ)

/-- Total variation distance between `M.empLaw x` and `M.modLaw`. -/
noncomputable def LocalSieveModel.sieveTV {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : M.Outcome, |M.empLaw x σ - M.modLaw σ|

/-! ### Section 0: Generic product helpers and shift-model specialization -/

private lemma finset_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      finset_prod_nonneg s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private lemma finset_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have hun := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hint : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
        Finset.sum_nonneg fun a ha =>
          hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
      linarith
    have h2 : ∑ a ∈ s.biUnion t, f a ≤ ∑ j ∈ s, ∑ a ∈ t j, f a :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    linarith

private lemma coprime_prod_right {ι : Type*} (s : Finset ι) (a : ℕ) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul_right
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma exp_one_ge : (27 / 10 : ℝ) ≤ Real.exp 1 := by
  have h1 := Real.add_one_le_exp (1 / 100 : ℝ)
  have hp : ((101 / 100 : ℝ)) ^ 100 ≤ (Real.exp (1 / 100 : ℝ)) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 100
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

private lemma exp_one_lt : Real.exp 1 < (11 / 4 : ℝ) := by
  have h1 := Real.add_one_le_exp (-(1 / 50 : ℝ))
  have hp : ((49 / 50 : ℝ)) ^ 50 ≤ (Real.exp (-(1 / 50 : ℝ))) ^ 50 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 50
  rw [← Real.exp_nat_mul] at hp
  have hmul : ((49 / 50 : ℝ)) ^ 50 * Real.exp 1 ≤ 1 := by
    calc ((49 / 50 : ℝ)) ^ 50 * Real.exp 1
        ≤ Real.exp (↑(50 : ℕ) * -(1 / 50 : ℝ)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hcmp : (1 : ℝ) < ((49 / 50 : ℝ)) ^ 50 * (11 / 4 : ℝ) := by norm_num
  have hpos : (0 : ℝ) < ((49 / 50 : ℝ)) ^ 50 := by norm_num
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hcmp) hpos.le

private lemma log_two_gt : (2 / 3 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 2 < (8 : ℝ) := by
    have he := exp_one_lt
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h2 : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num; exact h1
  by_contra hge
  have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3
  linarith

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (finset_prod_nonneg s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma mem_primesUpTo_iff {y : ℝ} {p : ℕ} :
    p ∈ primesUpTo y ↔ p ≤ ⌊y⌋₊ ∧ Nat.Prime p := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨h2, hp⟩, fun ⟨h2, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩⟩

private lemma prime_of_mem_primesUpTo {y : ℝ} {p : ℕ} (hp : p ∈ primesUpTo y) :
    Nat.Prime p :=
  (mem_primesUpTo_iff.mp hp).2

private lemma le_of_mem_primesUpTo {y : ℝ} (hy : 0 ≤ y) {p : ℕ} (hp : p ∈ primesUpTo y) :
    (p : ℝ) ≤ y :=
  (Nat.cast_le.mpr (mem_primesUpTo_iff.mp hp).1).trans (Nat.floor_le hy)

private lemma mem_primesUpTo_of_le {y : ℝ} {p : ℕ} (hp : Nat.Prime p) (hpy : (p : ℝ) ≤ y) :
    p ∈ primesUpTo y := by
  have hy0 : 0 ≤ y := le_trans (by positivity : (0 : ℝ) ≤ (p : ℝ)) hpy
  exact mem_primesUpTo_iff.mpr ⟨Nat.le_floor hpy, hp⟩

private lemma dvd_sub_iff_mod {p n : ℕ} {z : ℤ} :
    ((p : ℤ) ∣ (n : ℤ) - z) ↔ ((p : ℤ) ∣ ((n % p : ℕ) : ℤ) - z) := by
  have hdecomp : (n : ℤ) - z = (p : ℤ) * ((n / p : ℕ) : ℤ) + (((n % p : ℕ) : ℤ) - z) := by
    have h := Nat.div_add_mod n p
    have hz : (p : ℤ) * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast h
    linarith
  rw [hdecomp]
  exact dvd_add_right (dvd_mul_right (p : ℤ) ((n / p : ℕ) : ℤ))

private lemma unique_residue_mod_prime {p : ℕ} (hp : 0 < p) (z : ℤ) :
    ∃! m : ℕ, m ∈ Finset.range p ∧ (p : ℤ) ∣ (m : ℤ) - z := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hmod0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hpz
  have hmodlt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hp)
  refine ⟨(z % (p : ℤ)).toNat, ?_, ?_⟩
  · have hcast : (((z % (p : ℤ)).toNat : ℕ) : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hmod0
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · exact_mod_cast hcast.symm ▸ hmodlt
    · rw [hcast]
      refine ⟨-(z / (p : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod z (p : ℤ)
      linarith
  · rintro m ⟨hm, hdvd⟩
    have hcast : (((z % (p : ℤ)).toNat : ℕ) : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hmod0
    have hmlt : (m : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    rcases hdvd with ⟨k, hk⟩
    have heq : (m : ℤ) % (p : ℤ) = z % (p : ℤ) := by
      have : (m : ℤ) = z + k * (p : ℤ) := by linarith
      rw [this, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt hm0 hmlt] at heq
    exact_mod_cast heq.trans hcast.symm

private lemma localProfile_periodic (p : ℕ) {κ : ℕ} (a : Fin κ → ℤ) (n : ℕ) :
    localProfile p a n = localProfile p a (n % p) := by
  funext i
  simp only [localProfile]
  by_cases h : (p : ℤ) ∣ (n : ℤ) - a i
  · rw [if_pos h, if_pos (dvd_sub_iff_mod.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (dvd_sub_iff_mod.mpr h'))]

private lemma localProfile_active_card_le {p : ℕ} (hp : 0 < p) {κ : ℕ} (a : Fin κ → ℤ) :
    ((Finset.range p).filter (fun m => localProfile p a m ≠ fun _ => false)).card ≤ κ := by
  let rep : Fin κ → ℕ := fun i => (a i % (p : ℤ)).toNat
  have hsub : (Finset.range p).filter (fun m => localProfile p a m ≠ fun _ => false) ⊆
      Finset.univ.image rep := by
    intro m hm
    rw [Finset.mem_filter] at hm
    have hex : ∃ i : Fin κ, localProfile p a m i = true := by
      by_contra hno
      apply hm.2
      funext i
      cases hbi : localProfile p a m i with
      | false => rfl
      | true => exact False.elim (hno ⟨i, hbi⟩)
    rcases hex with ⟨i, hi⟩
    simp only [localProfile, ite_eq_left_iff, Bool.false_eq_true, imp_false,
      Classical.not_not] at hi
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have hmod0 : 0 ≤ a i % (p : ℤ) := Int.emod_nonneg (a i) hpz
    have hcast : ((rep i : ℕ) : ℤ) = a i % (p : ℤ) := Int.toNat_of_nonneg hmod0
    have hmlt : (m : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp hm.1
    rcases hi with ⟨k, hk⟩
    have heq : (m : ℤ) % (p : ℤ) = a i % (p : ℤ) := by
      have : (m : ℤ) = a i + k * (p : ℤ) := by linarith
      rw [this, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg m) hmlt] at heq
    exact_mod_cast (hcast.trans heq.symm)
  calc ((Finset.range p).filter (fun m => localProfile p a m ≠ fun _ => false)).card
      ≤ (Finset.univ.image rep).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin κ)).card := Finset.card_image_le
    _ = κ := by simp

/-- Helfgott's `κ`-shift congruence-indicator model realized as a `LocalSieveModel y κ`. -/
private noncomputable def shiftModel (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) :
    LocalSieveModel y κ where
  Label := fun _ => Fin κ → Bool
  instFintype := fun _ => inferInstance
  instDecEq := fun _ => inferInstance
  zero := fun _ _ => false
  classify := fun p m => localProfile p a m
  periodic := fun p _ n => localProfile_periodic p a n
  active_card_le := fun _ hp =>
    localProfile_active_card_le (prime_of_mem_primesUpTo hp).pos a

private lemma shiftModel_sieveTV (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) :
    (shiftModel y a).sieveTV x = kubiliusTV x y a := rfl

/-! ### Section 1: Elementary Legendre--Mertens and prime-power sum estimates -/

private def natPrimesLe (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter Nat.Prime

private lemma primesUpTo_eq_natPrimesLe (y : ℝ) :
    primesUpTo y = natPrimesLe ⌊y⌋₊ := rfl

private lemma prod_natPrimesLe_le_four_pow :
    ∀ n : ℕ, (∏ p ∈ natPrimesLe n, p) ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [natPrimesLe]
    · rcases n with _ | n
      · simp [natPrimesLe]
      · rcases eq_or_ne n 0 with rfl | hn0
        · have h2 : natPrimesLe 2 = {2} := by
            ext p; simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc,
              Finset.mem_singleton]
            exact ⟨fun h => by omega,
              fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩⟩
          simp [h2]
        · rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have heq : natPrimesLe (n + 2) = natPrimesLe (n + 1) := by
              ext p
              simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                refine ⟨⟨h1, ?_⟩, hp⟩
                by_contra hlt
                have hpn : p = n + 2 := by omega
                rcases hp.eq_two_or_odd' with rfl | hodd
                · omega
                · rcases hodd with ⟨k, hk⟩; omega
              · rintro ⟨⟨h1, h2⟩, hp⟩
                exact ⟨⟨h1, by omega⟩, hp⟩
            rw [heq]
            exact (ih (n + 1) (by omega)).trans
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          · have hm1 : 1 ≤ m := by omega
            have hsplit : natPrimesLe (2 * m + 1) =
                natPrimesLe (m + 1) ∪ ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
              ext p
              simp only [natPrimesLe, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                by_cases hpm : p ≤ m + 1
                · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
                · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
              · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
                · exact ⟨⟨h1, by omega⟩, hp⟩
                · exact ⟨⟨by omega, h2⟩, hp⟩
            have hdisj : Disjoint (natPrimesLe (m + 1))
                ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
              omega
            let S := (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime
            have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * m + 1) (m + 1) := by
              have hmem_dvd : ∀ p ∈ S, Nat.Prime p ∧ p ∣ Nat.choose (2 * m + 1) (m + 1) := by
                intro p hp
                simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
                refine ⟨hp.2, ?_⟩
                have hadd : (m + 1) + m = 2 * m + 1 := by omega
                rw [← hadd]
                exact hp.2.dvd_choose_add (by omega) (by omega) (by omega)
              exact (by
                generalize S = U at hmem_dvd
                induction U using Finset.induction_on with
              | empty => simp
              | @insert q T hq ihT =>
                rw [Finset.prod_insert hq]
                have hq' := hmem_dvd q (Finset.mem_insert_self q T)
                have hT' : ∀ p ∈ T, Nat.Prime p ∧ p ∣ Nat.choose (2 * m + 1) (m + 1) :=
                  fun p hp => hmem_dvd p (Finset.mem_insert_of_mem hp)
                have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
                  coprime_prod_right _ _ _ fun p hp =>
                    (Nat.coprime_primes hq'.1 (hT' p hp).1).mpr (fun he => hq (he ▸ hp))
                exact hcop.mul_dvd_of_dvd_of_dvd hq'.2 (ihT hT'))
            have hch_pos : 0 < Nat.choose (2 * m + 1) (m + 1) :=
              Nat.choose_pos (by omega)
            have hch_le : Nat.choose (2 * m + 1) (m + 1) ≤ 4 ^ m := by
              have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
                have hsub : 2 * m + 1 - m = m + 1 := by omega
                rw [← hsub, Nat.choose_symm (by omega)]
              rw [hsym]
              exact Nat.choose_middle_le_pow m
            have hS_le : (∏ p ∈ S, p) ≤ 4 ^ m :=
              (Nat.le_of_dvd hch_pos hdvd).trans hch_le
            have hnm : n + 2 = 2 * m + 1 := by omega
            rw [hnm, hsplit, Finset.prod_union hdisj]
            calc (∏ p ∈ natPrimesLe (m + 1), p) * (∏ p ∈ S, p)
                ≤ 4 ^ (m + 1) * 4 ^ m :=
                  Nat.mul_le_mul (ih (m + 1) (by omega)) hS_le
              _ = 4 ^ (2 * m + 1) := by
                  rw [← pow_add]
                  congr 1
                  omega
private lemma sum_natPrimesLe_log_le (n : ℕ) :
    ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hpos : ∀ p ∈ natPrimesLe n, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hprod_pos : (0 : ℝ) < ∏ p ∈ natPrimesLe n, (p : ℝ) :=
    finset_prod_pos _ _ hpos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  have hle : (∏ p ∈ natPrimesLe n, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    have hnat := prod_natPrimesLe_le_four_pow n
    have hcast : ((∏ p ∈ natPrimesLe n, p : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa using hcast
  calc Real.log (∏ p ∈ natPrimesLe n, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

private lemma factorization_factorial_bounds {n p : ℕ} (hp : Nat.Prime p) :
    ((n / p : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) ∧
      ((n.factorial.factorization p : ℕ) : ℝ) ≤
        (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hlt : Nat.log p n < n + 2 := by
    have : Nat.log p n ≤ n := Nat.log_le_self p n
    omega
  have hem : emultiplicity p n.factorial =
      ((∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i : ℕ) : ℕ∞) :=
    hp.emultiplicity_factorial hlt
  have hmul : multiplicity p n.factorial = ∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i :=
    multiplicity_eq_of_emultiplicity_eq_some hem
  have hfac : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i := by
    rw [← Nat.multiplicity_eq_factorization hp hne, hmul]
  rw [hfac]
  constructor
  · have hmem : 1 ∈ Finset.Ico 1 (n + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    rw [pow_one] at hle
    exact_mod_cast hle
  · push_cast
    have hsplit : Finset.Ico 1 (n + 2) = insert 1 (Finset.Ico 2 (n + 2)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Ico 2 (n + 2) := by simp
    rw [hsplit, Finset.sum_insert hnot, pow_one]
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hterm : ∀ i ∈ Finset.Ico 2 (n + 2),
        ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by
      intro i _
      have hd : ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ i : ℕ) : ℝ) := Nat.cast_div_le
      calc ((n / p ^ i : ℕ) : ℝ)
          ≤ (n : ℝ) / ((p : ℝ) ^ i) := by simpa using hd
        _ = (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hgeom : ∑ i ∈ Finset.Ico 2 (n + 2), ((1 / (p : ℝ)) ^ i) ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      let r : ℝ := 1 / (p : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        rw [div_lt_one hp0]
        linarith
      have hreindex : ∑ i ∈ Finset.Ico 2 (n + 2), r ^ i =
          r ^ 2 * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [← pow_add]
          congr 1
          omega
      rw [hreindex, geom_sum_eq hr1.ne]
      have hflip : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        have h1 : r - 1 ≠ 0 := by linarith
        have h2 : 1 - r ≠ 0 := by linarith
        field_simp
        ring
      rw [hflip]
      have hnum : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) := by
        have h1r : 0 < 1 - r := by linarith
        have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
        exact div_le_div_of_nonneg_right (by linarith) h1r.le
      calc r ^ 2 * ((1 - r ^ n) / (1 - r))
          ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hnum (sq_nonneg r)
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            simp only [r]
            field_simp
    have h2 : ∑ i ∈ Finset.Ico 2 (n + 2), ((n / p ^ i : ℕ) : ℝ) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      calc ∑ i ∈ Finset.Ico 2 (n + 2), ((n / p ^ i : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.Ico 2 (n + 2), (n : ℝ) * ((1 / (p : ℝ)) ^ i) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 2), ((1 / (p : ℝ)) ^ i) := by
            rw [← Finset.mul_sum]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith

private lemma log_factorial_eq_sum_natPrimesLe (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ natPrimesLe n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
    Nat.prod_factorization_pow_eq_self hne
  have hsupp : n.factorial.factorization.support ⊆ natPrimesLe n := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.1.two_le, (Nat.Prime.dvd_factorial hp.1).mp hp.2.1⟩, hp.1⟩
  have hprod' : (∏ p ∈ natPrimesLe n, p ^ (n.factorial.factorization p)) = n.factorial := by
    conv_rhs => rw [← hprod]
    rw [Finsupp.prod]
    symm
    refine Finset.prod_subset hsupp ?_
    intro p _ hnot
    have hz : n.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [hz, pow_zero]
  have hcast : (∏ p ∈ natPrimesLe n, ((p : ℝ) ^ (n.factorial.factorization p))) =
      ((n.factorial : ℕ) : ℝ) := by
    have hc : ((∏ p ∈ natPrimesLe n, p ^ (n.factorial.factorization p) : ℕ) : ℝ) =
        ((n.factorial : ℕ) : ℝ) := congr_arg Nat.cast hprod'
    simpa using hc
  rw [← hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact (pow_pos hp0 _).ne'

private lemma sum_log_div_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (5 / 2 : ℝ) := by
  have hsub : natPrimesLe n ⊆ Finset.Icc 2 (max n 9) := by
    intro p hp
    simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.trans (le_max_left n 9)⟩
  have hnn : ∀ k : ℕ, 2 ≤ k → 0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    exact div_nonneg hlog hden.le
  let M := max n 9
  have hM : 9 ≤ M := le_max_right n 9
  have hsplit : Finset.Icc 2 M = Finset.Icc 2 9 ∪ Finset.Ico 10 (M + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Icc 2 9) (Finset.Ico 10 (M + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2
    omega
  have hsmall : ∑ p ∈ (natPrimesLe n).filter (fun p => p ≤ 9),
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (1 : ℝ) := by
    have hs : (natPrimesLe n).filter (fun p => p ≤ 9) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hp ⊢
      have h2 := hp.1.1.1
      have h9 := hp.2
      have hpr := hp.1.2
      interval_cases p
      · left; rfl
      · right; left; rfl
      · exfalso; exact absurd (hpr.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
      · right; right; left; rfl
      · exfalso; exact absurd (hpr.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
      · right; right; right; rfl
      · exfalso; exact absurd (hpr.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
      · exfalso; exact absurd (hpr.eq_one_or_self_of_dvd 3 (by norm_num)) (by norm_num)
    have hle1 : ∑ p ∈ (natPrimesLe n).filter (fun p => p ≤ 9),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hs fun k hk _ => hnn k ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hl2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl3 : Real.log (3 : ℝ) ≤ (4 / 3 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.add_one_le_exp (1 / 3 : ℝ)
      have hpos : (0 : ℝ) ≤ 4 / 3 := by norm_num
      have hpow : ((4 / 3 : ℝ)) ^ 4 ≤ (Real.exp (1 / 3 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hpos (by linarith) 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hl5 : Real.log (5 : ℝ) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := exp_one_ge
      have heq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hl7 : Real.log (7 : ℝ) ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have heq : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    have hexp : ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
        Real.log 2 / 2 + Real.log 3 / 6 + Real.log 5 / 20 + Real.log 7 / 42 := by
      simp [add_assoc]
      ring
    linarith
  have htail : ∑ k ∈ Finset.Ico 10 (M + 1),
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (3 / 2 : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ico 10 (M + 1),
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          (9 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
      intro k hk
      have hk10 : 10 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkr : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
        have hl : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow]; ring
        have hsub1 := Real.log_le_sub_one_of_pos hsk
        linarith
      have hdiv1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
        have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
            ≤ (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hlog hden.le
          _ = 2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
              have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
              field_simp
              rw [hsq]
      have hdiff : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by linarith
        have h1 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        have h2 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) - 1) = (k : ℝ) - 1 :=
          Real.mul_self_sqrt (by linarith)
        field_simp
        nlinarith
      have hratio : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤
          (9 / 4 : ℝ) * Real.sqrt ((k : ℝ) - 1) := by
        have h1 : Real.sqrt (k : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt ((k : ℝ) - 1) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4),
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hdiv2 : 2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) ≤
          (9 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
        rw [hdiff]
        have h2 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) - 1) = (k : ℝ) - 1 :=
          Real.mul_self_sqrt (by linarith)
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by linarith
        have hd1 : 0 < Real.sqrt (k : ℝ) * ((k : ℝ) - 1) :=
          mul_pos hsk (by linarith)
        have hd2 : 0 < Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) :=
          mul_pos (mul_pos hsk1 hsk) hsum_pos
        rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
        have hmul1 : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) - 1) := mul_pos hsk hsk1
        nlinarith
      exact hdiv1.trans hdiv2
    have htel : ∀ K : ℕ, 9 ≤ K →
        ∑ k ∈ Finset.Ico 10 (K + 1),
          (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
          1 / Real.sqrt (9 : ℝ) - 1 / Real.sqrt (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih]
        push_cast
        have : (K : ℝ) + 1 - 1 = (K : ℝ) := by ring
        rw [this]
        ring
    calc ∑ k ∈ Finset.Ico 10 (M + 1),
          Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Ico 10 (M + 1),
            (9 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (9 / 2 : ℝ) * (1 / Real.sqrt (9 : ℝ) - 1 / Real.sqrt (M : ℝ)) := by
          rw [← Finset.mul_sum, htel M hM]
      _ ≤ (9 / 2 : ℝ) * (1 / Real.sqrt (9 : ℝ)) := by
          have : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
          linarith
      _ = (3 / 2 : ℝ) := by
          have hs9 : Real.sqrt (9 : ℝ) = 3 := by
            rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hs9]
          norm_num
  have hpart : ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      ∑ p ∈ (natPrimesLe n).filter (fun p => p ≤ 9),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
      ∑ p ∈ (natPrimesLe n).filter (fun p => ¬p ≤ 9),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsub2 : (natPrimesLe n).filter (fun p => ¬p ≤ 9) ⊆ Finset.Ico 10 (M + 1) := by
    intro p hp
    simp only [natPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
    exact ⟨by omega, by have : p ≤ M := hp.1.1.2.trans (le_max_left n 9); omega⟩
  have hle2 : ∑ p ∈ (natPrimesLe n).filter (fun p => ¬p ≤ 9),
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Ico 10 (M + 1),
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun k hk _ =>
      hnn k (by have := (Finset.mem_Ico.mp hk).1; omega)
  linarith

private lemma sum_natPrimesLe_log_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - (7 / 2 : ℝ) ≤
        ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogf := log_factorial_eq_sum_natPrimesLe n
  have hfac_le_pow : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hlogf_ub : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hf0 : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    calc Real.log ((n.factorial : ℕ) : ℝ)
        ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hf0 (by exact_mod_cast hfac_le_pow)
      _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]
  have hlogf_lb : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤
      Real.log ((n.factorial : ℕ) : ℝ) := by
    have hpow : (n : ℝ) ^ n / ((n.factorial : ℕ) : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.pow_div_factorial_le_exp (n : ℝ) hnr.le n
    have hf0 : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * ((n.factorial : ℕ) : ℝ) :=
      (div_le_iff₀ hf0).mp hpow
    have hl := Real.log_le_log (pow_pos hnr n) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf0.ne', Real.log_exp] at hl
    linarith
  constructor
  · have hub : Real.log ((n.factorial : ℕ) : ℝ) ≤
        (n : ℝ) * (∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ)) +
        (n : ℝ) * (∑ p ∈ natPrimesLe n,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [hlogf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hb := (factorization_factorial_bounds (n := n) hpr).2
      have := mul_le_mul_of_nonneg_right hb hlogp
      calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
              Real.log (p : ℝ) := this
        _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    have hrem := mul_le_mul_of_nonneg_left (sum_log_div_mul_sub_one_le n) hnr.le
    have hcomb : (n : ℝ) * (Real.log (n : ℝ) - (7 / 2 : ℝ)) ≤
        (n : ℝ) * (∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hcomb hnr
  · have hlb : (n : ℝ) * (∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) ≤
        Real.log ((n.factorial : ℕ) : ℝ) := by
      rw [hlogf, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hdm : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.div_add_mod n p
        have hlt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by
          exact_mod_cast Nat.mod_lt n hpr.pos
        rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
        linarith
      have hb := hdiv.trans (factorization_factorial_bounds (n := n) hpr).1
      have := mul_le_mul_of_nonneg_right hb hlogp
      linarith [show ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) by ring]
    have hprim := sum_natPrimesLe_log_le n
    have hl4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have heq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hprim2 : ∑ p ∈ natPrimesLe n, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by nlinarith
    have hcomb : (n : ℝ) * (∑ p ∈ natPrimesLe n, Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
    exact le_of_mul_le_mul_left hcomb hnr

/-- Elementary Mertens first theorem: for all `t ≥ 2`, `∑_{p ≤ t} (log p) / p` lies in
`[log t - 4, log t + 2]`. -/
private lemma sum_primesUpTo_log_div_bounds {t : ℝ} (ht : 2 ≤ t) :
    Real.log t - 4 ≤ ∑ p ∈ primesUpTo t, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ primesUpTo t, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log t + 2 := by
  rw [primesUpTo_eq_natPrimesLe]
  set n := ⌊t⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor (by norm_num; exact ht)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hb := sum_natPrimesLe_log_div_bounds (by omega : 1 ≤ n)
  have hle : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hlog_le : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log (by linarith) hle
  have hlog_gap : Real.log t - Real.log (n : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < t / (n : ℝ) by positivity)
    have h2 : t / (n : ℝ) - 1 ≤ (1 / 2 : ℝ) := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma log_diff_div_le_log_log {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / v ≤ Real.log v - Real.log u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have : 1 - u / v = (v - u) / v := by field_simp
  linarith

private lemma sum_nat_prime_inv_Ioc_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 6 / Real.log (a : ℝ) := by
  let M : ℕ → ℝ := fun k => ∑ p ∈ natPrimesLe k, Real.log (p : ℝ) / (p : ℝ)
  have hla : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  by_cases hlt : a < b
  · have hstep : ∀ k : ℕ, 2 ≤ k →
        (if Nat.Prime k then (1 / (k : ℝ)) else 0) =
          (M k - M (k - 1)) / Real.log (k : ℝ) := by
      intro k hk
      have hlk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
      have hdiff : M k - M (k - 1) =
          if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
        have hset : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
        simp only [M, natPrimesLe, hset, Finset.filter_insert]
        split_ifs with hpk
        · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
          ring
        · ring
      rw [hdiff]
      split_ifs
      · field_simp
      · simp
    have hsum_eq : ∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 / (p : ℝ)) =
        ∑ k ∈ Finset.Ico (a + 1) (b + 1), (M k - M (k - 1)) / Real.log (k : ℝ) := by
      rw [Finset.sum_filter]
      have hico : Finset.Icc (a + 1) b = Finset.Ico (a + 1) (b + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hico]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hstep k (by have := (Finset.mem_Ico.mp hk).1; omega)
    have habel : ∀ m : ℕ, a + 1 ≤ m →
        ∑ k ∈ Finset.Ico (a + 1) (m + 1), (M k - M (k - 1)) / Real.log (k : ℝ) =
          M m / Real.log (m : ℝ) - M a / Real.log ((a + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Ico (a + 1) m,
            M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : Finset.Ico (a + 1) (a + 1 + 1) = {a + 1} := Nat.Ico_succ_singleton _
        rw [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
          Nat.add_sub_cancel]
        ring
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm,
          Nat.add_sub_cancel]
        ring
    rw [hsum_eq, habel b (by omega)]
    have hlb : 0 < Real.log (b : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < b by omega))
    have hla1 : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < a + 1 by omega))
    have hMb : M b / Real.log (b : ℝ) ≤ 1 + 2 / Real.log (b : ℝ) := by
      have h := (sum_natPrimesLe_log_div_bounds (by omega : 1 ≤ b)).2
      rw [div_le_iff₀ hlb]
      have : (1 + 2 / Real.log (b : ℝ)) * Real.log (b : ℝ) = Real.log (b : ℝ) + 2 := by
        field_simp
      linarith
    have hMa : -(M a / Real.log ((a + 1 : ℕ) : ℝ)) ≤
        -(Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) +
          4 / Real.log ((a + 1 : ℕ) : ℝ) := by
      have h := (sum_natPrimesLe_log_div_bounds (by omega : 1 ≤ a)).1
      have h' : Real.log (a : ℝ) - 4 ≤ M a := by linarith
      have hd := div_le_div_of_nonneg_right h' hla1.le
      rw [sub_div] at hd
      linarith
    have hmid : ∑ k ∈ Finset.Ico (a + 1) b,
        M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
        2 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Ico (a + 1) b,
          M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        intro k hk
        have hka : a + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hlk : 0 < Real.log (k : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < k by omega))
        have hlk1 : Real.log (k : ℝ) < Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_lt_log (by exact_mod_cast (show 0 < k by omega))
            (by exact_mod_cast (show k < k + 1 by omega))
        have hdiff_pos : 0 < 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
          sub_pos.mpr (one_div_lt_one_div_of_lt hlk hlk1)
        have hMk : M k ≤ Real.log (k : ℝ) + 2 :=
          (sum_natPrimesLe_log_div_bounds (by omega : 1 ≤ k)).2
        have hmul := mul_le_mul_of_nonneg_right hMk hdiff_pos.le
        have hlog_id : Real.log (k : ℝ) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
              Real.log ((k + 1 : ℕ) : ℝ) := by
          have hk10 : (0 : ℝ) < Real.log ((k + 1 : ℕ) : ℝ) := lt_trans hlk hlk1
          field_simp
        have hll := log_diff_div_le_log_log hlk hlk1.le
        linarith
      have htel : ∀ m : ℕ, a + 1 ≤ m →
          ∑ k ∈ Finset.Ico (a + 1) m,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
          (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
          2 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ih]
          ring
      exact (Finset.sum_le_sum hterm).trans (le_of_eq (htel b (by omega)))
    have hfirst : 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)) := by
      have hle : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast (show a ≤ a + 1 by omega))
      have heq : 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) =
          (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) /
            Real.log ((a + 1 : ℕ) : ℝ) := by field_simp
      rw [heq]
      exact log_diff_div_le_log_log hla hle
    have h6 : 6 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 6 / Real.log (a : ℝ) := by
      have hle : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast (show a ≤ a + 1 by omega))
      exact div_le_div_of_nonneg_left (by norm_num) hla hle
    rw [Real.log_div hlb.ne' hla.ne']
    have h2dist : 2 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) =
        2 / Real.log ((a + 1 : ℕ) : ℝ) - 2 / Real.log (b : ℝ) := by ring
    rw [h2dist] at hmid
    have h42 : 4 / Real.log ((a + 1 : ℕ) : ℝ) + 2 / Real.log ((a + 1 : ℕ) : ℝ) =
        6 / Real.log ((a + 1 : ℕ) : ℝ) := by ring
    have hcomb1 : M b / Real.log (b : ℝ) - M a / Real.log ((a + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (a + 1) b,
          M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) +
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
        6 / Real.log ((a + 1 : ℕ) : ℝ) := by linarith
    linarith
  · have heq : a = b := by omega
    subst heq
    have hemp : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, div_self hla.ne', Real.log_one]
    positivity

/-- Elementary Mertens second upper bound: for all `2 ≤ w ≤ z`,
`∑_{w < p ≤ z} 1 / p ≤ log (log z / log w) + 11 / log w`. -/
private lemma sum_prime_inv_Ioc_le {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + 11 / Real.log w := by
  set a := ⌊w⌋₊
  set b := ⌊z⌋₊
  have ha2 : 2 ≤ a := Nat.le_floor (by norm_num; exact hw)
  have hab : a ≤ b := Nat.floor_mono hwz
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hla : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlb : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hsub : (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)) ⊆
      (Finset.Icc (a + 1) b).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, mem_primesUpTo_iff] at hp
    have hap : a < p := (Nat.floor_lt (show 0 ≤ w by linarith)).mpr hp.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp.1.1⟩, hp.1.2⟩
  have h1 : ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 := sum_nat_prime_inv_Ioc_le ha2 hab
  have hbz : Real.log (b : ℝ) ≤ Real.log z :=
    Real.log_le_log (by exact_mod_cast (show 0 < b by omega))
      (Nat.floor_le (by linarith))
  have haw1 : w < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one w
  have hwa_log : Real.log w - Real.log (a : ℝ) ≤ 1 / (a : ℝ) := by
    have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    rw [← Real.log_div (by linarith) har.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < w / (a : ℝ) by positivity)
    have h' : w / (a : ℝ) - 1 ≤ 1 / (a : ℝ) := by
      rw [div_sub_one har.ne', div_le_div_iff_of_pos_right har]
      push_cast at haw1
      linarith
    linarith
  have herr : Real.log (Real.log w / Real.log (a : ℝ)) + 6 / Real.log (a : ℝ) ≤
      11 / Real.log w := by
    have hll : Real.log (Real.log w / Real.log (a : ℝ)) ≤
        (Real.log w - Real.log (a : ℝ)) / Real.log (a : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hlw hla)
      have : Real.log w / Real.log (a : ℝ) - 1 =
          (Real.log w - Real.log (a : ℝ)) / Real.log (a : ℝ) := by field_simp
      linarith
    have har2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hinv2 : 1 / (a : ℝ) ≤ (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) har2
    have hstep1 : Real.log (Real.log w / Real.log (a : ℝ)) + 6 / Real.log (a : ℝ) ≤
        (13 / 2 : ℝ) / Real.log (a : ℝ) := by
      have hd : (Real.log w - Real.log (a : ℝ)) / Real.log (a : ℝ) ≤
          (1 / 2 : ℝ) / Real.log (a : ℝ) :=
        div_le_div_of_nonneg_right (hwa_log.trans hinv2) hla.le
      have hadd : (1 / 2 : ℝ) / Real.log (a : ℝ) + 6 / Real.log (a : ℝ) =
          (13 / 2 : ℝ) / Real.log (a : ℝ) := by ring
      linarith
    have hratio : Real.log w ≤ (22 / 13 : ℝ) * Real.log (a : ℝ) := by
      by_cases ha5 : 5 ≤ a
      · have har5 : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha5
        have hl5 : (1 : ℝ) ≤ Real.log (a : ℝ) := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          exact exp_one_lt.le.trans (by linarith)
        have hinv5 : 1 / (a : ℝ) ≤ (1 / 5 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) har5
        linarith
      · have hpow : ((a + 1 : ℕ) : ℝ) ^ 13 ≤ (a : ℝ) ^ 22 := by
          interval_cases a <;> norm_num
        have hwpow : w ^ 13 ≤ (a : ℝ) ^ 22 :=
          (pow_le_pow_left₀ (by linarith) haw1.le 13).trans hpow
        have hl := Real.log_le_log (pow_pos (by linarith) 13) hwpow
        rw [Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        linarith
    have hstep2 : (13 / 2 : ℝ) / Real.log (a : ℝ) ≤ 11 / Real.log w := by
      rw [div_le_div_iff₀ hla hlw]; linarith
    exact hstep1.trans hstep2
  have hlog_split : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + Real.log (Real.log w / Real.log (a : ℝ)) := by
    rw [Real.log_div hlb.ne' hla.ne', Real.log_div hlz.ne' hlw.ne',
      Real.log_div hlw.ne' hla.ne']
    have := Real.log_le_log hlb hbz
    linarith
  linarith

private lemma sum_prime_inv_Ioc_le_add {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + 17 := by
  have h1 := sum_prime_inv_Ioc_le hw hwz
  have hl2 : (2 / 3 : ℝ) ≤ Real.log 2 := log_two_gt.le
  have hlw : (2 / 3 : ℝ) ≤ Real.log w :=
    hl2.trans (Real.log_le_log (by norm_num) hw)
  have h11 : 11 / Real.log w ≤ 17 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

private lemma sum_primesUpTo_inv_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ primesUpTo z, (1 / (p : ℝ)) ≤ max 0 (Real.log (Real.log z)) + 18 := by
  have hpart : ∑ p ∈ primesUpTo z, (1 / (p : ℝ)) =
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => (2 : ℝ) < (p : ℝ)), (1 / (p : ℝ)) +
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => ¬(2 : ℝ) < (p : ℝ)), (1 / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => ¬(2 : ℝ) < (p : ℝ)), (1 / (p : ℝ)) ≤
      (1 / 2 : ℝ) := by
    have hsub : (primesUpTo z).filter (fun p : ℕ => ¬(2 : ℝ) < (p : ℝ)) ⊆ {2} := by
      intro p hp
      rw [Finset.mem_filter, mem_primesUpTo_iff] at hp
      have hp2 : p ≤ 2 := by exact_mod_cast not_lt.mp hp.2
      have hge := hp.1.2.two_le
      exact Finset.mem_singleton.mpr (by omega)
    calc ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => ¬(2 : ℝ) < (p : ℝ)), (1 / (p : ℝ))
        ≤ ∑ p ∈ ({2} : Finset ℕ), (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (1 / 2 : ℝ) := by norm_num
  have h1 := sum_prime_inv_Ioc_le_add le_rfl hz
  have hl2 : (2 / 3 : ℝ) < Real.log 2 := log_two_gt
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hll2 : Real.log (Real.log 2) ≥ -(1 / 2 : ℝ) := by
    have h : Real.log (2 / 3 : ℝ) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) hl2.le
    have h' : -(1 / 2 : ℝ) ≤ Real.log (2 / 3 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      have heq : Real.log (3 / 2 : ℝ) = -Real.log (2 / 3 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith
  rw [Real.log_div hlz.ne' (by linarith)] at h1
  have hm : Real.log (Real.log z) ≤ max 0 (Real.log (Real.log z)) := le_max_right _ _
  linarith

/-- Elementary prime reciprocal lower bound on `(w, z]`. -/
private lemma sum_prime_inv_Ioc_ge {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    1 - Real.log w / Real.log z - 6 / Real.log z ≤
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hsplit : ∑ p ∈ primesUpTo z, Real.log (p : ℝ) / (p : ℝ) =
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), Real.log (p : ℝ) / (p : ℝ) +
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => ¬w < (p : ℝ)), Real.log (p : ℝ) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfilt : (primesUpTo z).filter (fun p : ℕ => ¬w < (p : ℝ)) = primesUpTo w := by
    ext p
    simp only [Finset.mem_filter, mem_primesUpTo_iff, not_lt]
    constructor
    · rintro ⟨⟨_, hp⟩, hpw⟩
      exact ⟨Nat.le_floor hpw, hp⟩
    · rintro ⟨hpw, hp⟩
      have hpw' : (p : ℝ) ≤ w := (Nat.cast_le.mpr hpw).trans (Nat.floor_le (by linarith))
      exact ⟨⟨Nat.le_floor (hpw'.trans hwz), hp⟩, hpw'⟩
  rw [hfilt] at hsplit
  have hMz := (sum_primesUpTo_log_div_bounds (by linarith : 2 ≤ z)).1
  have hMw := (sum_primesUpTo_log_div_bounds hw).2
  have hdiff : Real.log z - Real.log w - 6 ≤
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), Real.log (p : ℝ) / (p : ℝ) := by
    linarith
  have hub : ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)),
      Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log z * ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpz := (Finset.mem_filter.mp hp).1
    have hpr := prime_of_mem_primesUpTo hpz
    have hle := le_of_mem_primesUpTo (by linarith) hpz
    have hlp : Real.log (p : ℝ) ≤ Real.log z :=
      Real.log_le_log (by exact_mod_cast hpr.pos) hle
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlp hp0.le
  have hdiv : (Real.log z - Real.log w - 6) / Real.log z ≤
      ∑ p ∈ (primesUpTo z).filter (fun p : ℕ => w < (p : ℝ)), (1 / (p : ℝ)) :=
    (div_le_iff₀ hlz).mpr (by linarith)
  have halg : (Real.log z - Real.log w - 6) / Real.log z =
      1 - Real.log w / Real.log z - 6 / Real.log z := by field_simp
  linarith

private lemma sum_exp_div_pred_le :
    ∀ L : ℕ, 2 ≤ L →
      ∑ m ∈ Finset.Icc 2 L, Real.exp (m : ℝ) / ((m : ℝ) - 1) ≤
        4 * Real.exp (L : ℝ) / (L : ℝ) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 2 2 = {2} := by ext m; simp
    rw [hset, Finset.sum_singleton]
    have : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    norm_num
    linarith
  | succ L hL ih =>
    have hset : Finset.Icc 2 (L + 1) = insert (L + 1) (Finset.Icc 2 L) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 2 L := by simp
    rw [hset, Finset.sum_insert hnot]
    push_cast
    have hsub : (L : ℝ) + 1 - 1 = (L : ℝ) := by ring
    rw [hsub]
    have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := exp_one_ge
    have hexp_succ : Real.exp ((L : ℝ) + 1) = Real.exp 1 * Real.exp (L : ℝ) := by
      rw [Real.exp_add, mul_comm]
    have hstep : 4 * Real.exp (L : ℝ) / (L : ℝ) + Real.exp ((L : ℝ) + 1) / (L : ℝ) ≤
        4 * Real.exp ((L : ℝ) + 1) / ((L : ℝ) + 1) := by
      rw [hexp_succ, ← add_div, div_le_div_iff₀ (by linarith) (by linarith)]
      have heL : 0 < Real.exp (L : ℝ) := Real.exp_pos (L : ℝ)
      have hlin : (4 + Real.exp 1) * ((L : ℝ) + 1) ≤ 4 * Real.exp 1 * (L : ℝ) := by
        nlinarith
      nlinarith
    linarith

private lemma sum_prime_rpow_tail_le {y lam : ℝ} (hy : 2 ≤ y) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (ht : 1 ≤ lam * Real.log y) :
    let L : ℕ := ⌊lam * Real.log y⌋₊ + 1
    let h : ℝ := Real.log y / (L : ℝ)
    ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)),
        (p : ℝ) ^ (lam - 1) ≤
      260 * y ^ lam / (lam * Real.log y) := by
  intro L h
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hL2 : 2 ≤ L := by
    have : 1 ≤ ⌊lam * Real.log y⌋₊ := Nat.le_floor (by norm_num; exact ht)
    omega
  have hLt1 : lam * Real.log y < (L : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
  have hLt2 : (L : ℝ) ≤ lam * Real.log y + 1 := by
    have : ((⌊lam * Real.log y⌋₊ : ℕ) : ℝ) ≤ lam * Real.log y :=
      Nat.floor_le (by linarith)
    push_cast [L]
    linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hhpos : 0 < h := div_pos hly hLpos
  have hlamh : lam * h ≤ 1 := by
    dsimp only [h]
    rw [← mul_div_assoc, div_le_one hLpos]
    exact hLt1.le
  let S := (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ))
  let B : ℕ → Finset ℕ := fun m =>
    (primesUpTo y).filter
      (fun p : ℕ => Real.exp (((m - 1 : ℕ) : ℝ) * h) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp ((m : ℝ) * h))
  have hcover : S ⊆ (Finset.Icc 2 L).biUnion B := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hpy : (p : ℝ) ≤ y := le_of_mem_primesUpTo hy0 hp.1
    have hpr : Nat.Prime p := prime_of_mem_primesUpTo hp.1
    have hlp_gt : h < Real.log (p : ℝ) := by
      rw [← Real.log_exp h]
      exact Real.log_lt_log (Real.exp_pos h) hp.2
    have hlp_le : Real.log (p : ℝ) ≤ (L : ℝ) * h := by
      have : (L : ℝ) * h = Real.log y := mul_div_cancel₀ _ hLpos.ne'
      rw [this]
      exact Real.log_le_log (by exact_mod_cast hpr.pos) hpy
    set q := Real.log (p : ℝ) / h
    have hq1 : 1 < q := (one_lt_div hhpos).mpr hlp_gt
    have hqL : q ≤ (L : ℝ) := (div_le_iff₀ hhpos).mpr hlp_le
    -- Choose m = if floor q = q then floor q else floor q + 1
    let m : ℕ := if ((⌊q⌋₊ : ℕ) : ℝ) = q then ⌊q⌋₊ else ⌊q⌋₊ + 1
    have hm_ge : 2 ≤ m := by
      by_cases heq : ((⌊q⌋₊ : ℕ) : ℝ) = q
      · simp only [m, if_pos heq]
        have hlt1 : (1 : ℝ) < ((⌊q⌋₊ : ℕ) : ℝ) := by linarith
        have : 1 < ⌊q⌋₊ := by exact_mod_cast hlt1
        omega
      · simp only [m, if_neg heq]
        have : 1 ≤ ⌊q⌋₊ := Nat.le_floor (by norm_num; exact hq1.le)
        omega
    have hm_le : m ≤ L := by
      by_cases heq : ((⌊q⌋₊ : ℕ) : ℝ) = q
      · simp only [m, if_pos heq]
        have hleL : ((⌊q⌋₊ : ℕ) : ℝ) ≤ (L : ℝ) := by linarith
        exact_mod_cast hleL
      · simp only [m, if_neg heq]
        have hfl : ((⌊q⌋₊ : ℕ) : ℝ) < q :=
          lt_of_le_of_ne (Nat.floor_le (by linarith)) heq
        have : ⌊q⌋₊ < L := by
          have : ((⌊q⌋₊ : ℕ) : ℝ) < (L : ℝ) := lt_of_lt_of_le hfl hqL
          exact_mod_cast this
        omega
    have hm_bounds : ((m - 1 : ℕ) : ℝ) < q ∧ q ≤ (m : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      by_cases heq : ((⌊q⌋₊ : ℕ) : ℝ) = q
      · simp only [m, if_pos heq, heq]
        exact ⟨by linarith, le_rfl⟩
      · simp only [m, if_neg heq]
        push_cast
        have hfl : ((⌊q⌋₊ : ℕ) : ℝ) < q :=
          lt_of_le_of_ne (Nat.floor_le (by linarith)) heq
        have hlt : q < ((⌊q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one q
        exact ⟨by linarith, hlt.le⟩
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, Finset.mem_filter.mpr ⟨hp.1, ?_, ?_⟩⟩
    · have hmul : ((m - 1 : ℕ) : ℝ) * h < Real.log (p : ℝ) :=
        (lt_div_iff₀ hhpos).mp hm_bounds.1
      rw [← Real.exp_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hpr.pos)]
      exact Real.exp_lt_exp.mpr hmul
    · have hmul : Real.log (p : ℝ) ≤ (m : ℝ) * h :=
        (div_le_iff₀ hhpos).mp hm_bounds.2
      rw [← Real.exp_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hpr.pos)]
      exact Real.exp_le_exp.mpr hmul
  have hbucket : ∀ m ∈ Finset.Icc 2 L,
      ∑ p ∈ B m, (p : ℝ) ^ (lam - 1) ≤
        23 * (Real.exp (m : ℝ) / ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmL : m ≤ L := (Finset.mem_Icc.mp hm).2
    have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hstep1 : ∑ p ∈ B m, (p : ℝ) ^ (lam - 1) ≤
        Real.exp (m : ℝ) * ∑ p ∈ B m, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hpr := prime_of_mem_primesUpTo hp'.1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hrp : (p : ℝ) ^ (lam - 1) = (p : ℝ) ^ lam * (1 / (p : ℝ)) := by
        rw [Real.rpow_sub hp0, Real.rpow_one, div_eq_mul_one_div]
      rw [hrp]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (p : ℝ) ^ lam
          ≤ (Real.exp ((m : ℝ) * h)) ^ lam :=
            Real.rpow_le_rpow hp0.le hp'.2.2 hlam0.le
        _ = Real.exp ((m : ℝ) * (lam * h)) := by
            rw [← Real.exp_mul]; ring_nf
        _ ≤ Real.exp (m : ℝ) :=
            Real.exp_le_exp.mpr (by nlinarith)
    have hinv : ∑ p ∈ B m, (1 / (p : ℝ)) ≤ 23 / ((m : ℝ) - 1) := by
      set wm1 := Real.exp (((m - 1 : ℕ) : ℝ) * h)
      set wm := Real.exp ((m : ℝ) * h)
      by_cases hwm1 : 2 ≤ wm1
      · have hwm1_le_wm : wm1 ≤ wm :=
          Real.exp_le_exp.mpr (by rw [hm1cast]; linarith)
        have hsubB : B m ⊆ (primesUpTo wm).filter (fun p : ℕ => wm1 < (p : ℝ)) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr
            ⟨mem_primesUpTo_of_le (prime_of_mem_primesUpTo hp'.1) hp'.2.2, hp'.2.1⟩
        have hs1 : ∑ p ∈ B m, (1 / (p : ℝ)) ≤
            ∑ p ∈ (primesUpTo wm).filter (fun p : ℕ => wm1 < (p : ℝ)), (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubB fun _ _ _ => by positivity
        have hs2 := sum_prime_inv_Ioc_le hwm1 hwm1_le_wm
        rw [Real.log_exp, Real.log_exp, hm1cast] at hs2
        have hdiv : (m : ℝ) * h / (((m : ℝ) - 1) * h) = (m : ℝ) / ((m : ℝ) - 1) :=
          mul_div_mul_right _ _ hhpos.ne'
        rw [hdiv] at hs2
        have hm1pos : 0 < (m : ℝ) - 1 := by linarith
        have hlogm : Real.log ((m : ℝ) / ((m : ℝ) - 1)) ≤ 1 / ((m : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < (m : ℝ) by linarith) hm1pos)
          have : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by
            field_simp; ring
          linarith
        have h8h : 11 / (((m : ℝ) - 1) * h) ≤ 22 / ((m : ℝ) - 1) := by
          have hinv_h : 1 / h ≤ 2 := by
            simp only [h, one_div, inv_div]
            rw [div_le_iff₀ hly]
            have : lam * Real.log y ≤ Real.log y := by nlinarith
            linarith
          have : 11 / (((m : ℝ) - 1) * h) = (11 / ((m : ℝ) - 1)) * (1 / h) := by field_simp
          rw [this]
          calc (11 / ((m : ℝ) - 1)) * (1 / h)
              ≤ (11 / ((m : ℝ) - 1)) * 2 :=
                mul_le_mul_of_nonneg_left hinv_h (div_nonneg (by norm_num) hm1pos.le)
            _ = 22 / ((m : ℝ) - 1) := by ring
        have h122 : 1 / ((m : ℝ) - 1) + 22 / ((m : ℝ) - 1) = 23 / ((m : ℝ) - 1) := by ring
        linarith
      · have hlt2 : wm1 < 2 := not_le.mp hwm1
        have hmh : ((m - 1 : ℕ) : ℝ) * h < Real.log 2 := by
          rw [← Real.log_exp (((m - 1 : ℕ) : ℝ) * h)]
          exact Real.log_lt_log (Real.exp_pos _) hlt2
        rw [hm1cast] at hmh
        have hh_lt : h < Real.log 2 := by nlinarith
        have hwm_lt : wm < 4 := by
          have hsum : (m : ℝ) * h < 2 * Real.log 2 := by
            have : (m : ℝ) * h = ((m : ℝ) - 1) * h + h := by ring
            linarith
          have hexp2 : Real.exp (2 * Real.log 2) = 4 := by
            rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
              Real.exp_add, Real.exp_log (by norm_num)]
            norm_num
          rw [← hexp2]
          exact Real.exp_lt_exp.mpr hsum
        have hsub23 : B m ⊆ ({2, 3} : Finset ℕ) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp2 := (prime_of_mem_primesUpTo hp'.1).two_le
          have hp4 : (p : ℝ) < 4 := lt_of_le_of_lt hp'.2.2 hwm_lt
          have hp3 : p < 4 := by exact_mod_cast hp4
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hle1 : ∑ p ∈ B m, (1 / (p : ℝ)) ≤ 1 := by
          calc ∑ p ∈ B m, (1 / (p : ℝ))
              ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (1 / (p : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub23 fun _ _ _ => by positivity
            _ = (5 / 6 : ℝ) := by norm_num
            _ ≤ 1 := by norm_num
        have h1_le : (1 : ℝ) ≤ 23 / ((m : ℝ) - 1) := by
          have hl2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hinv_h : 1 / h ≤ 2 := by
            simp only [h, one_div, inv_div]
            rw [div_le_iff₀ hly]
            linarith [show lam * Real.log y ≤ Real.log y by nlinarith]
          have hm1_le : (m : ℝ) - 1 ≤ 2 := by
            have : (m : ℝ) - 1 ≤ 1 / h := by
              rw [le_div_iff₀ hhpos]
              linarith
            linarith
          rw [le_div_iff₀ (by linarith)]
          linarith
        exact hle1.trans h1_le
    calc ∑ p ∈ B m, (p : ℝ) ^ (lam - 1)
        ≤ Real.exp (m : ℝ) * (23 / ((m : ℝ) - 1)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le)
      _ = 23 * (Real.exp (m : ℝ) / ((m : ℝ) - 1)) := by ring
  have he1 : Real.exp 1 ≤ (28 / 10 : ℝ) := exp_one_lt.le.trans (by norm_num)
  have heL : Real.exp (L : ℝ) / (L : ℝ) ≤
      Real.exp 1 * y ^ lam / (lam * Real.log y) := by
    have hexp : Real.exp (L : ℝ) ≤ Real.exp 1 * y ^ lam := by
      have h1 : Real.exp (L : ℝ) ≤ Real.exp (lam * Real.log y + 1) :=
        Real.exp_le_exp.mpr hLt2
      rw [Real.exp_add, mul_comm] at h1
      rwa [Real.rpow_def_of_pos (by linarith : 0 < y), mul_comm (Real.log y) lam]
    calc Real.exp (L : ℝ) / (L : ℝ)
        ≤ Real.exp (L : ℝ) / (lam * Real.log y) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hLt1.le
      _ ≤ (Real.exp 1 * y ^ lam) / (lam * Real.log y) :=
          div_le_div_of_nonneg_right hexp (by linarith)
  calc ∑ p ∈ S, (p : ℝ) ^ (lam - 1)
      ≤ ∑ p ∈ (Finset.Icc 2 L).biUnion B, (p : ℝ) ^ (lam - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Icc 2 L, ∑ p ∈ B m, (p : ℝ) ^ (lam - 1) :=
        finset_sum_biUnion_le _ _ _ fun _ _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Icc 2 L, 23 * (Real.exp (m : ℝ) / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum hbucket
    _ = 23 * ∑ m ∈ Finset.Icc 2 L, Real.exp (m : ℝ) / ((m : ℝ) - 1) := by
        rw [← Finset.mul_sum]
    _ ≤ 23 * (4 * Real.exp (L : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_exp_div_pred_le L hL2) (by norm_num)
    _ = 92 * (Real.exp (L : ℝ) / (L : ℝ)) := by ring
    _ ≤ 92 * (Real.exp 1 * y ^ lam / (lam * Real.log y)) :=
        mul_le_mul_of_nonneg_left heL (by norm_num)
    _ ≤ 260 * y ^ lam / (lam * Real.log y) := by
        have hq : 0 < y ^ lam / (lam * Real.log y) := by positivity
        have : 92 * (Real.exp 1 * y ^ lam / (lam * Real.log y)) =
            (92 * Real.exp 1) * (y ^ lam / (lam * Real.log y)) := by ring
        rw [this, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hq.le

/-- Elementary prime-power sum bound for the smooth-divisor Rankin remainder. -/
private lemma sum_prime_rpow_sub_one_le {y lam : ℝ} (hy : 2 ≤ y) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (ht : 1 ≤ lam * Real.log y) :
    ∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1) ≤
      3 * max 0 (Real.log (Real.log y)) + 54 + 260 * y ^ lam / (lam * Real.log y) := by
  let L : ℕ := ⌊lam * Real.log y⌋₊ + 1
  let h : ℝ := Real.log y / (L : ℝ)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hLt1 : lam * Real.log y < (L : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlamh : lam * h ≤ 1 := by
    dsimp only [h]; rw [← mul_div_assoc, div_le_one hLpos]; exact hLt1.le
  have hsplit : ∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1) =
      ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)), (p : ℝ) ^ (lam - 1) +
      ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
        (p : ℝ) ^ (lam - 1) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhead : ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
      (p : ℝ) ^ (lam - 1) ≤ 3 * max 0 (Real.log (Real.log y)) + 54 := by
    have he1 : Real.exp 1 ≤ 3 := exp_one_lt.le.trans (by norm_num)
    by_cases hw : 2 ≤ Real.exp h
    · have hstep : ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
          (p : ℝ) ^ (lam - 1) ≤ Real.exp 1 * ∑ p ∈ primesUpTo y, (1 / (p : ℝ)) := by
        calc ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
              (p : ℝ) ^ (lam - 1)
            ≤ ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
                Real.exp 1 * (1 / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' := Finset.mem_filter.mp hp
              have hp0 : (0 : ℝ) < (p : ℝ) := by
                exact_mod_cast (prime_of_mem_primesUpTo hp'.1).pos
              rw [Real.rpow_sub hp0, Real.rpow_one, div_eq_mul_one_div]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (p : ℝ) ^ lam
                  ≤ (Real.exp h) ^ lam :=
                    Real.rpow_le_rpow hp0.le (not_lt.mp hp'.2) hlam0.le
                _ = Real.exp (lam * h) := by rw [← Real.exp_mul, mul_comm]
                _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hlamh
          _ ≤ ∑ p ∈ primesUpTo y, Real.exp 1 * (1 / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ = Real.exp 1 * ∑ p ∈ primesUpTo y, (1 / (p : ℝ)) := by
              rw [← Finset.mul_sum]
      have hinv := sum_primesUpTo_inv_le hy
      have hinv_nn : 0 ≤ ∑ p ∈ primesUpTo y, (1 / (p : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hmul1 : Real.exp 1 * ∑ p ∈ primesUpTo y, (1 / (p : ℝ)) ≤
          3 * ∑ p ∈ primesUpTo y, (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right he1 hinv_nn
      linarith
    · have hemp : (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hnot
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (prime_of_mem_primesUpTo hp).two_le
        have := not_lt.mp hnot
        linarith
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ max 0 (Real.log (Real.log y)) := le_max_left _ _
      linarith
  have htail := sum_prime_rpow_tail_le hy hlam0 hlam1 ht
  linarith

/-- Log-free prime-power sum bound for the Rankin tail estimate: no `log (log y)` term
appears, yielding complete uniformity in `y ≥ 2`. -/
private lemma sum_prime_rpow_sub_one_div_le {y eta : ℝ} (hy : 2 ≤ y) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1) (ht : 1 ≤ eta * Real.log y) :
    ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤
      9 + 260 * y ^ eta / (eta * Real.log y) := by
  let L : ℕ := ⌊eta * Real.log y⌋₊ + 1
  let h : ℝ := Real.log y / (L : ℝ)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hLt1 : eta * Real.log y < (L : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hetah : eta * h ≤ 1 := by
    dsimp only [h]; rw [← mul_div_assoc, div_le_one hLpos]; exact hLt1.le
  have hsplit : ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ) =
      ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)),
        ((p : ℝ) ^ eta - 1) / (p : ℝ) +
      ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
        ((p : ℝ) ^ eta - 1) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have htail : ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)),
      ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤ 260 * y ^ eta / (eta * Real.log y) := by
    calc ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)),
          ((p : ℝ) ^ eta - 1) / (p : ℝ)
        ≤ ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => Real.exp h < (p : ℝ)),
            (p : ℝ) ^ (eta - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) < (p : ℝ) := by
            exact_mod_cast (prime_of_mem_primesUpTo (Finset.mem_filter.mp hp).1).pos
          rw [Real.rpow_sub hp0, Real.rpow_one]
          exact div_le_div_of_nonneg_right (by linarith) hp0.le
      _ ≤ 260 * y ^ eta / (eta * Real.log y) :=
          sum_prime_rpow_tail_le hy heta0 heta1 ht
  have hhead : ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
      ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤ 9 := by
    by_cases hw : 2 ≤ Real.exp h
    · have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp u - 1 ≤ 3 * u := by
        intro u hu0 hu1
        have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
          have := Real.add_one_le_exp (-(u / 2)); linarith
        have hpos : 0 < 1 - u / 2 := by linarith
        have hsq : (1 - u / 2) ^ 2 ≤ Real.exp (-u) := by
          have hm := mul_le_mul h1 h1 hpos.le (Real.exp_pos _).le
          rw [← Real.exp_add] at hm
          have heq1 : (1 - u / 2) * (1 - u / 2) = (1 - u / 2) ^ 2 := (sq _).symm
          have heq2 : -(u / 2) + -(u / 2) = -u := by ring
          rw [heq1, heq2] at hm
          exact hm
        have hmul : (1 - u / 2) ^ 2 * Real.exp u ≤ 1 := by
          calc (1 - u / 2) ^ 2 * Real.exp u
              ≤ Real.exp (-u) * Real.exp u :=
                mul_le_mul_of_nonneg_right hsq (Real.exp_pos u).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hprod : 1 ≤ (1 - u / 2) ^ 2 * (1 + 3 * u) := by
          have hid : (1 - u / 2) ^ 2 * (1 + 3 * u) - 1 =
              u * ((1 - u) * (2 - (3 / 4 : ℝ) * u)) := by ring
          have hfac_nn : 0 ≤ (1 - u) * (2 - (3 / 4 : ℝ) * u) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hsq_pos : 0 < (1 - u / 2) ^ 2 := sq_pos_of_pos hpos
        have : Real.exp u ≤ 1 + 3 * u :=
          le_of_mul_le_mul_left (hmul.trans hprod) hsq_pos
        linarith
      have hsub : (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)) ⊆
          primesUpTo (Real.exp h) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact mem_primesUpTo_of_le (prime_of_mem_primesUpTo hp'.1) (not_lt.mp hp'.2)
      have hstep : ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
          ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤
          3 * eta * ∑ p ∈ primesUpTo (Real.exp h), Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
              ((p : ℝ) ^ eta - 1) / (p : ℝ)
            ≤ ∑ p ∈ (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)),
                3 * eta * (Real.log (p : ℝ) / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' := Finset.mem_filter.mp hp
              have hpr := prime_of_mem_primesUpTo hp'.1
              have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
              have hlp0 : 0 ≤ Real.log (p : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
              have hlp_le : Real.log (p : ℝ) ≤ h := by
                rw [← Real.log_exp h]
                exact Real.log_le_log hp0 (not_lt.mp hp'.2)
              have hu1 : eta * Real.log (p : ℝ) ≤ 1 := by nlinarith
              have hstep_p : (p : ℝ) ^ eta - 1 ≤ 3 * eta * Real.log (p : ℝ) := by
                rw [Real.rpow_def_of_pos hp0, mul_comm (Real.log (p : ℝ)) eta, mul_assoc]
                exact hexp_lin (eta * Real.log (p : ℝ)) (mul_nonneg heta0.le hlp0) hu1
              rw [← mul_div_assoc]
              exact div_le_div_of_nonneg_right hstep_p hp0.le
          _ ≤ ∑ p ∈ primesUpTo (Real.exp h), 3 * eta * (Real.log (p : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                have hpr := prime_of_mem_primesUpTo hp
                have hlp : 0 ≤ Real.log (p : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
                positivity
      have hM := (sum_primesUpTo_log_div_bounds hw).2
      rw [Real.log_exp] at hM
      nlinarith
    · have hemp : (primesUpTo y).filter (fun p : ℕ => ¬Real.exp h < (p : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hnot
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (prime_of_mem_primesUpTo hp).two_le
        have := not_lt.mp hnot
        linarith
      rw [hemp, Finset.sum_empty]
      norm_num
  linarith

/-! ### Section 2: Total variation identities, CRT equidistribution, and Rankin tail -/

private lemma empLaw_nonneg {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (x : ℝ)
    (σ : M.Outcome) : 0 ≤ M.empLaw x σ := by
  simp only [LocalSieveModel.empLaw]
  positivity

private lemma modLaw_nonneg {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (σ : M.Outcome) : 0 ≤ M.modLaw σ :=
  finset_prod_nonneg _ _ fun _ _ => by positivity

private lemma sum_empLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ σ : M.Outcome, M.empLaw x σ = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hNr : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  simp only [LocalSieveModel.empLaw, ← finset_sum_div]
  rw [div_eq_one_iff_eq hNr.ne']
  norm_cast
  have hcard : ∑ σ : M.Outcome,
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => M.profile n = σ)).card =
      (Finset.Icc 1 ⌊x⌋₊).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      exact hne (hn1.2.symm.trans hn2.2)
  rw [hcard, Nat.card_Icc]
  omega

private lemma sum_local_fiber {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (p : primesUpTo y) :
    ∑ l : M.Label p.1,
      (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
        (p.1 : ℝ) = 1 := by
  have hp : 0 < p.1 := (prime_of_mem_primesUpTo p.2).pos
  have hpr : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp
  rw [← finset_sum_div, div_eq_one_iff_eq hpr.ne']
  norm_cast
  have hcard : ∑ l : M.Label p.1,
      ((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card =
      (Finset.range p.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext m; simp
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_filter] at hm1 hm2
      exact hne (hm1.2.symm.trans hm2.2)
  rw [hcard, Finset.card_range]

private lemma sum_modLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) :
    ∑ σ : M.Outcome, M.modLaw σ = 1 := by
  have h := Fintype.prod_sum (fun (p : primesUpTo y) (l : M.Label p.1) =>
    (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) / (p.1 : ℝ))
  exact h.symm.trans (Finset.prod_eq_one fun p _ => sum_local_fiber M p)

private lemma pmf_tv_eq_sum_pos {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hsum : ∑ a : α, P a = ∑ a : α, Q a) :
    (1 / 2 : ℝ) * ∑ a : α, |P a - Q a| = ∑ a : α, max (Q a - P a) 0 := by
  have hpt : ∀ a : α, |P a - Q a| = 2 * max (Q a - P a) 0 + (P a - Q a) := by
    intro a
    by_cases h : P a ≤ Q a
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum,
    sub_self, add_zero]
  ring

private lemma pmf_event_le_tv {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hsum : ∑ a : α, P a = ∑ a : α, Q a) (E : Finset α) :
    |∑ a ∈ E, P a - ∑ a ∈ E, Q a| ≤ (1 / 2 : ℝ) * ∑ a : α, |P a - Q a| := by
  rw [pmf_tv_eq_sum_pos hsum, abs_le]
  constructor
  · have h : ∑ a ∈ E, Q a - ∑ a ∈ E, P a ≤ ∑ a : α, max (Q a - P a) 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ a ∈ E, (Q a - P a)
          ≤ ∑ a ∈ E, max (Q a - P a) 0 := Finset.sum_le_sum fun a _ => le_max_left _ _
        _ ≤ ∑ a : α, max (Q a - P a) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
              fun _ _ _ => le_max_right _ _
    linarith
  · classical
    have hcompP : ∑ a ∈ E, P a + ∑ a ∈ Eᶜ, P a = ∑ a : α, P a :=
      Finset.sum_add_sum_compl E P
    have hcompQ : ∑ a ∈ E, Q a + ∑ a ∈ Eᶜ, Q a = ∑ a : α, Q a :=
      Finset.sum_add_sum_compl E Q
    have heq : ∑ a ∈ E, P a - ∑ a ∈ E, Q a = ∑ a ∈ Eᶜ, Q a - ∑ a ∈ Eᶜ, P a := by
      linarith
    rw [heq, ← Finset.sum_sub_distrib]
    calc ∑ a ∈ Eᶜ, (Q a - P a)
        ≤ ∑ a ∈ Eᶜ, max (Q a - P a) 0 := Finset.sum_le_sum fun a _ => le_max_left _ _
      _ ≤ ∑ a : α, max (Q a - P a) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Eᶜ)
            fun _ _ _ => le_max_right _ _

private lemma sieveTV_eq_sum_pos {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    {x : ℝ} (hx : 1 ≤ x) :
    M.sieveTV x = ∑ σ : M.Outcome, max (M.modLaw σ - M.empLaw x σ) 0 :=
  pmf_tv_eq_sum_pos ((sum_empLaw M hx).trans (sum_modLaw M).symm)

private lemma sieveTV_le_one {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    {x : ℝ} (hx : 1 ≤ x) : M.sieveTV x ≤ 1 := by
  rw [sieveTV_eq_sum_pos M hx, ← sum_modLaw M]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact max_le (by linarith [empLaw_nonneg M x σ]) (modLaw_nonneg M σ)

/-- Variational characterization of `kubiliusTV`: for all `x ≥ 1`, `kubiliusTV x y a`
bounds `|P(E) - Q(E)|` for every event `E ⊆ SieveOutcome y κ` and is attained by an
explicit event. -/
theorem kubiliusTV_eq_sup_event {x : ℝ} (hx : 1 ≤ x) (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) :
    (∀ E : Finset (SieveOutcome y κ),
      |∑ σ ∈ E, empiricalLaw x y a σ - ∑ σ ∈ E, kubiliusLaw y a σ| ≤
        kubiliusTV x y a) ∧
    (∃ E : Finset (SieveOutcome y κ),
      |∑ σ ∈ E, empiricalLaw x y a σ - ∑ σ ∈ E, kubiliusLaw y a σ| =
        kubiliusTV x y a) := by
  have hsum : ∑ σ : SieveOutcome y κ, empiricalLaw x y a σ =
      ∑ σ : SieveOutcome y κ, kubiliusLaw y a σ :=
    (sum_empLaw (shiftModel y a) hx).trans (sum_modLaw (shiftModel y a)).symm
  refine ⟨fun E => pmf_event_le_tv hsum E, ?_⟩
  let E : Finset (SieveOutcome y κ) :=
    Finset.univ.filter (fun σ => empiricalLaw x y a σ ≤ kubiliusLaw y a σ)
  refine ⟨E, ?_⟩
  have htv : kubiliusTV x y a =
      ∑ σ : SieveOutcome y κ, max (kubiliusLaw y a σ - empiricalLaw x y a σ) 0 :=
    pmf_tv_eq_sum_pos hsum
  have heq : ∑ σ ∈ E, kubiliusLaw y a σ - ∑ σ ∈ E, empiricalLaw x y a σ =
      ∑ σ : SieveOutcome y κ, max (kubiliusLaw y a σ - empiricalLaw x y a σ) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ => empiricalLaw x y a σ ≤ kubiliusLaw y a σ)]
    have h1 : ∑ σ ∈ E, max (kubiliusLaw y a σ - empiricalLaw x y a σ) 0 =
        ∑ σ ∈ E, (kubiliusLaw y a σ - empiricalLaw x y a σ) :=
      Finset.sum_congr rfl fun σ hσ =>
        max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hσ).2)
    have h2 : ∑ σ ∈ Finset.univ.filter
        (fun σ => ¬empiricalLaw x y a σ ≤ kubiliusLaw y a σ),
        max (kubiliusLaw y a σ - empiricalLaw x y a σ) 0 = 0 :=
      Finset.sum_eq_zero fun σ hσ =>
        max_eq_right (by have := (Finset.mem_filter.mp hσ).2; linarith)
    change ∑ σ ∈ E, (kubiliusLaw y a σ - empiricalLaw x y a σ) =
      ∑ σ ∈ E, max (kubiliusLaw y a σ - empiricalLaw x y a σ) 0 + _
    rw [h1, h2, add_zero]
  have hnn : 0 ≤ kubiliusTV x y a := by
    rw [htv]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hneg : ∑ σ ∈ E, empiricalLaw x y a σ - ∑ σ ∈ E, kubiliusLaw y a σ =
      -kubiliusTV x y a := by linarith
  rw [hneg, abs_neg, abs_of_nonneg hnn]

private lemma sum_modLaw_sub_prod {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (R : Finset (primesUpTo y)) (S : ∀ p : primesUpTo y, Finset (M.Label p.1))
    (hfull : ∀ p : primesUpTo y, p ∉ R → S p = Finset.univ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome => ∀ p ∈ R, σ p ∈ S p), M.modLaw σ =
      ∏ p ∈ R, ∑ l ∈ S p,
        (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
          (p.1 : ℝ) := by
  have hpi : Finset.univ.filter (fun σ : M.Outcome => ∀ p ∈ R, σ p ∈ S p) =
      Fintype.piFinset S := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h p => ?_, fun h p _ => h p⟩
    by_cases hp : p ∈ R
    · exact h p hp
    · rw [hfull p hp]; exact Finset.mem_univ _
  rw [hpi]
  simp only [LocalSieveModel.modLaw]
  symm
  calc ∏ p ∈ R, ∑ l ∈ S p,
        (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
          (p.1 : ℝ)
      = ∏ p : primesUpTo y, ∑ l ∈ S p,
          (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
            (p.1 : ℝ) := by
        refine Finset.prod_subset (Finset.subset_univ R) fun p _ hp => ?_
        rw [hfull p hp]
        exact sum_local_fiber M p
    _ = ∑ σ ∈ Fintype.piFinset S, ∏ p : primesUpTo y,
          (((Finset.range p.1).filter (fun m => M.classify p.1 m = σ p)).card : ℝ) /
            (p.1 : ℝ) :=
        Finset.prod_univ_sum S _

/-- Exact `Bernoulli(1 / p)` single-coordinate marginals of `kubiliusLaw y a`. -/
theorem kubiliusLaw_marginal (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (p : primesUpTo y) (i : Fin κ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ => σ p i = true),
      kubiliusLaw y a σ = 1 / (p.1 : ℝ) := by
  let S : ∀ q : primesUpTo y, Finset (Fin κ → Bool) := fun q =>
    if q = p then Finset.univ.filter (fun l : Fin κ → Bool => l i = true)
    else Finset.univ
  have hpi : Finset.univ.filter (fun σ : SieveOutcome y κ => σ p i = true) =
      Fintype.piFinset S := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    refine ⟨fun h q => ?_, fun h => ?_⟩
    · split_ifs with hqp
      · subst hqp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · exact Finset.mem_univ _
    · have hp := h p; rw [if_pos rfl] at hp; exact (Finset.mem_filter.mp hp).2
  have hps : ∑ σ ∈ Fintype.piFinset S, kubiliusLaw y a σ =
      ∏ q : primesUpTo y, ∑ l ∈ S q,
        (((Finset.range q.1).filter (fun m => localProfile q.1 a m = l)).card : ℝ) /
          (q.1 : ℝ) := by
    symm
    exact Finset.prod_univ_sum S fun (q : primesUpTo y) (l : Fin κ → Bool) =>
      (((Finset.range q.1).filter (fun m => localProfile q.1 a m = l)).card : ℝ) /
        (q.1 : ℝ)
  rw [hpi, hps]
  have hrest : ∀ q : primesUpTo y, q ≠ p →
      ∑ l ∈ S q, (((Finset.range q.1).filter (fun m => localProfile q.1 a m = l)).card : ℝ) /
        (q.1 : ℝ) = 1 := fun q hne => by
    simp only [S, if_neg hne]; exact sum_local_fiber (shiftModel y a) q
  rw [← Finset.prod_subset (Finset.subset_univ ({p} : Finset (primesUpTo y)))
    (fun q _ hq => hrest q (Finset.notMem_singleton.mp hq)), Finset.prod_singleton]
  simp only [S, if_pos rfl, ← finset_sum_div]
  have hp : 0 < p.1 := (prime_of_mem_primesUpTo p.2).pos
  congr 1
  norm_cast
  have hcard : ∑ l ∈ Finset.univ.filter (fun l : Fin κ → Bool => l i = true),
      ((Finset.range p.1).filter (fun m => localProfile p.1 a m = l)).card =
      ((Finset.range p.1).filter (fun m : ℕ => (p.1 : ℤ) ∣ (m : ℤ) - a i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext m
      simp [localProfile, and_comm]
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_filter] at hm1 hm2
      exact hne (hm1.2.symm.trans hm2.2)
  rw [hcard]
  rcases unique_residue_mod_prime hp (a i) with ⟨m₀, hm₀, huniq⟩
  have hsing : (Finset.range p.1).filter (fun m : ℕ => (p.1 : ℤ) ∣ (m : ℤ) - a i) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => huniq m h, fun h => h ▸ hm₀⟩
  rw [hsing, Finset.card_singleton]

/-- Single-residue equidistribution in `{1, ..., N}` modulo `q ≥ 1`. -/
private lemma card_Icc_mod_eq_approx (N : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (hr : r < q) :
    ((Finset.Icc 1 N).filter (fun n => n % q = r)).card = N / q ∨
      ((Finset.Icc 1 N).filter (fun n => n % q = r)).card = N / q + 1 := by
  have hblock : ∀ t : ℕ,
      ((Finset.Icc 1 (q * t)).filter (fun n => n % q = r)).card = t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Icc 1 (q * (t + 1)) =
          Finset.Icc 1 (q * t) ∪ Finset.Icc (q * t + 1) (q * t + q) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; rw [mul_add, mul_one]; omega
      have hdisj : Disjoint (Finset.Icc 1 (q * t))
          (Finset.Icc (q * t + 1) (q * t + q)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      let n₀ : ℕ := if r = 0 then q * t + q else q * t + r
      have hsing : (Finset.Icc (q * t + 1) (q * t + q)).filter (fun n => n % q = r) =
          {n₀} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hmod⟩
          by_cases hr0 : r = 0
          · simp only [n₀, if_pos hr0]
            have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero (hr0 ▸ hmod)
            rcases hdvd with ⟨k, rfl⟩
            have hk : k = t + 1 := by
              have hlt1 : t < k := by nlinarith
              have hle1 : k ≤ t + 1 := by nlinarith
              omega
            rw [hk, mul_add, mul_one]
          · simp only [n₀, if_neg hr0]
            have hdm := Nat.div_add_mod n q
            rw [hmod] at hdm
            have hdiv : n / q = t := by
              have h1' : q * t < q * (n / q) + q := by omega
              have h2' : q * (n / q) < q * (t + 1) := by rw [mul_add, mul_one]; omega
              have ha : t ≤ n / q := by nlinarith
              have hb : n / q ≤ t := by nlinarith
              omega
            rw [hdiv] at hdm
            omega
        · rintro rfl
          by_cases hr0 : r = 0
          · simp only [n₀, if_pos hr0, hr0]
            refine ⟨⟨by omega, le_rfl⟩, ?_⟩
            have : q * t + q = q * (t + 1) := by ring
            rw [this, Nat.mul_mod_right]
          · simp only [n₀, if_neg hr0]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [mul_comm q t, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      rw [hsing, Finset.card_singleton]
  set t := N / q
  set s := N % q
  have hN : N = q * t + s := (Nat.div_add_mod N q).symm
  have hs_lt : s < q := Nat.mod_lt N hq
  have hsplit : Finset.Icc 1 N =
      Finset.Icc 1 (q * t) ∪ Finset.Icc (q * t + 1) (q * t + s) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * t))
      (Finset.Icc (q * t + 1) (q * t + s)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hblock t]
  have hle1 : ((Finset.Icc (q * t + 1) (q * t + s)).filter (fun n => n % q = r)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro n₁ hn₁ n₂ hn₂
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have h1 := Nat.div_add_mod n₁ q
    have h2 := Nat.div_add_mod n₂ q
    have hd1 : n₁ / q = t := by
      have : n₁ < q * (t + 1) := by rw [mul_add, mul_one]; omega
      have : r < q := hr
      nlinarith
    have hd2 : n₂ / q = t := by
      have : n₂ < q * (t + 1) := by rw [mul_add, mul_one]; omega
      nlinarith
    rw [hd1, hn₁.2] at h1
    rw [hd2, hn₂.2] at h2
    omega
  omega

private lemma card_Icc_mod_abs_sub_le (N : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (hr : r < q) :
    |(((Finset.Icc 1 N).filter (fun n => n % q = r)).card : ℝ) - (N : ℝ) / (q : ℝ)| ≤ 1 := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdm : (q : ℝ) * ((N / q : ℕ) : ℝ) + ((N % q : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N q
  have hmod0 : (0 : ℝ) ≤ ((N % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmodlt : ((N % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt N hq
  have hlb : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqr]; linarith
  have hub : (N : ℝ) / (q : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hqr]; linarith
  rcases card_Icc_mod_eq_approx N hq r hr with h | h <;> rw [h]
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

/-- Chinese remainder theorem for finite sets of distinct primes: for every tuple of
local residue sets `Ω p ⊆ range p` (`p ∈ R`), there exists a combined residue set
`G ⊆ range (∏ p ∈ R, p)` of cardinality `∏ p ∈ R, (Ω p).card` defining the exact same
congruence condition on all `n : ℕ`. -/
private lemma crt_prime_finset (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (Ω : ℕ → Finset ℕ) (hΩ : ∀ p ∈ R, Ω p ⊆ Finset.range p) :
    ∃ G : Finset ℕ, G ⊆ Finset.range (∏ p ∈ R, p) ∧
      G.card = ∏ p ∈ R, (Ω p).card ∧
      (∀ n : ℕ, (∀ p ∈ R, n % p ∈ Ω p) ↔ n % (∏ p ∈ R, p) ∈ G) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ?_, by rw [Finset.card_singleton, Finset.prod_empty], fun n => ?_⟩
    · intro r hr
      rw [Finset.mem_singleton.mp hr, Finset.prod_empty]
      exact Finset.mem_range.mpr Nat.zero_lt_one
    · rw [Finset.prod_empty, Nat.mod_one]; simp
  | @insert p₀ R hp₀ ih =>
    have hp₀_pr : Nat.Prime p₀ := hR p₀ (Finset.mem_insert_self p₀ R)
    have hR_pr : ∀ p ∈ R, Nat.Prime p := fun p hp => hR p (Finset.mem_insert_of_mem hp)
    rcases ih hR_pr (fun p hp => hΩ p (Finset.mem_insert_of_mem hp)) with
      ⟨G', hG'sub, hG'card, hG'iff⟩
    set Q := ∏ p ∈ R, p
    have hQpos : 0 < Q := Finset.prod_pos fun p hp => (hR_pr p hp).pos
    have hcop : Nat.Coprime p₀ Q := by
      refine coprime_prod_right _ _ _ fun p hp => ?_
      exact (Nat.coprime_primes hp₀_pr (hR_pr p hp)).mpr (fun heq => hp₀ (heq ▸ hp))
    have hpQ : 0 < p₀ * Q := mul_pos hp₀_pr.pos hQpos
    let G : Finset ℕ := (Finset.range (p₀ * Q)).filter
      (fun r => r % p₀ ∈ Ω p₀ ∧ r % Q ∈ G')
    have hbij : G.card = ((Ω p₀) ×ˢ G').card := by
      refine Finset.card_bij (fun r _ => (r % p₀, r % Q)) ?_ ?_ ?_
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_product.mpr h
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Prod.mk.injEq] at heq
        have h1 : r₁ < p₀ * Q := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2 : r₂ < p₀ * Q := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hmod : r₁ ≡ r₂ [MOD p₀ * Q] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        exact hmod
      · rintro ⟨a, b⟩ hab
        rw [Finset.mem_product] at hab
        have ha : a < p₀ :=
          Finset.mem_range.mp (hΩ p₀ (Finset.mem_insert_self p₀ R) hab.1)
        have hb : b < Q := Finset.mem_range.mp (hG'sub hab.2)
        let cr := Nat.chineseRemainder hcop a b
        let r := cr.1 % (p₀ * Q)
        have hr_lt : r < p₀ * Q := Nat.mod_lt _ hpQ
        have hr_a : r % p₀ = a := by
          have h1 : r ≡ cr.1 [MOD p₀] :=
            Nat.ModEq.of_dvd (dvd_mul_right p₀ Q) (Nat.mod_modEq cr.1 (p₀ * Q))
          have h2 : r ≡ a [MOD p₀] := h1.trans cr.2.1
          rw [Nat.ModEq, Nat.mod_eq_of_lt ha] at h2
          exact h2
        have hr_b : r % Q = b := by
          have h1 : r ≡ cr.1 [MOD Q] :=
            Nat.ModEq.of_dvd (dvd_mul_left Q p₀) (Nat.mod_modEq cr.1 (p₀ * Q))
          have h2 : r ≡ b [MOD Q] := h1.trans cr.2.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hb] at h2
          exact h2
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_, ?_⟩, ?_⟩
        · rw [hr_a]; exact hab.1
        · rw [hr_b]; exact hab.2
        · simp [hr_a, hr_b]
    rw [Finset.prod_insert hp₀, Finset.prod_insert hp₀]
    refine ⟨G, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [hbij, Finset.card_product, hG'card]
    · intro n
      rw [Finset.forall_mem_insert, hG'iff n]
      simp only [G, Finset.mem_filter, Finset.mem_range]
      have h1 : (n % (p₀ * Q)) % p₀ = n % p₀ := Nat.mod_mul_right_mod n p₀ Q
      have h2 : (n % (p₀ * Q)) % Q = n % Q := Nat.mod_mul_left_mod n p₀ Q
      rw [h1, h2]
      exact ⟨fun h => ⟨Nat.mod_lt n hpQ, h⟩, fun h => h.2⟩

/-- General CRT equidistribution bound on `{1, ..., N}` for product congruence events
over any finite set `R` of distinct primes. -/
private lemma crt_emp_approx {N : ℕ} (hN : 1 ≤ N) (R : Finset ℕ)
    (hR : ∀ p ∈ R, Nat.Prime p) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ R, Ω p ⊆ Finset.range p) :
    |(((Finset.Icc 1 N).filter (fun n => ∀ p ∈ R, n % p ∈ Ω p)).card : ℝ) / (N : ℝ) -
      ∏ p ∈ R, ((Ω p).card : ℝ) / (p : ℝ)| ≤
      (∏ p ∈ R, ((Ω p).card : ℝ)) / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases crt_prime_finset R hR Ω hΩ with ⟨G, hGsub, hGcard, hGiff⟩
  set q := ∏ p ∈ R, p
  have hqpos : 0 < q := Finset.prod_pos fun p hp => (hR p hp).pos
  have hcount : ((Finset.Icc 1 N).filter (fun n => ∀ p ∈ R, n % p ∈ Ω p)).card =
      ∑ r ∈ G, ((Finset.Icc 1 N).filter (fun n => n % q = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, hGiff n]
      exact ⟨fun ⟨h1, h2⟩ => ⟨n % q, h2, h1, rfl⟩,
        fun ⟨r, hr, h1, heq⟩ => ⟨h1, heq ▸ hr⟩⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      exact hne (hn1.2.symm.trans hn2.2)
  have hprod_div : ∏ p ∈ R, ((Ω p).card : ℝ) / (p : ℝ) = (G.card : ℝ) / (q : ℝ) := by
    rw [Finset.prod_div_distrib, hGcard]
    simp [q]
  rw [hcount, hprod_div]
  push_cast
  have hdiff : (∑ r ∈ G, (((Finset.Icc 1 N).filter (fun n => n % q = r)).card : ℝ)) /
        (N : ℝ) - (G.card : ℝ) / (q : ℝ) =
      (∑ r ∈ G, ((((Finset.Icc 1 N).filter (fun n => n % q = r)).card : ℝ) -
        (N : ℝ) / (q : ℝ))) / (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hGcard_r : (G.card : ℝ) = ∏ p ∈ R, ((Ω p).card : ℝ) := by
    have hc : (G.card : ℝ) = ((∏ p ∈ R, (Ω p).card : ℕ) : ℝ) := congr_arg Nat.cast hGcard
    simpa using hc
  rw [hdiff, abs_div, abs_of_pos hNr, ← hGcard_r]
  refine div_le_div_of_nonneg_right ?_ hNr.le
  calc |∑ r ∈ G, ((((Finset.Icc 1 N).filter (fun n => n % q = r)).card : ℝ) -
          (N : ℝ) / (q : ℝ))|
      ≤ ∑ r ∈ G, |(((Finset.Icc 1 N).filter (fun n => n % q = r)).card : ℝ) -
          (N : ℝ) / (q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ G, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr =>
          card_Icc_mod_abs_sub_le N hqpos r (Finset.mem_range.mp (hGsub hr))
    _ = (G.card : ℝ) := by simp

/-- Exact small-`y` CRT upper bound: for all `2 ≤ y ≤ x`, `M.sieveTV x ≤ 2 * 4^y / x`
(in fact `≤ 2 * (∏_{p ≤ y} p) / x`). -/
private lemma sieveTV_le_primorial_div {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    {x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    M.sieveTV x ≤ (2 * (4 : ℝ) ^ y) / x := by
  have hx2 : 2 ≤ x := le_trans hy hyx
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; exact hx2)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx_lt : x < 2 * (N : ℝ) := by
    have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  rw [sieveTV_eq_sum_pos M (by linarith)]
  let F : ℕ → ∀ p, M.Label p → Finset ℕ := fun _ p l =>
    (Finset.range p).filter (fun m => M.classify p m = l)
  have hatom : ∀ σ : M.Outcome,
      max (M.modLaw σ - M.empLaw x σ) 0 ≤
        (∏ p ∈ primesUpTo y,
          (if hp : p ∈ primesUpTo y then
            (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
          else 1)) / (N : ℝ) := by
    intro σ
    let Ω : ℕ → Finset ℕ := fun p =>
      if hp : p ∈ primesUpTo y then
        (Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)
      else ∅
    have hfilt : (Finset.Icc 1 N).filter (fun n => M.profile n = σ) =
        (Finset.Icc 1 N).filter (fun n => ∀ p ∈ primesUpTo y, n % p ∈ Ω p) := by
      ext n
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [funext_iff]
      constructor
      · intro h p hp
        simp only [Ω, dif_pos hp, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt n (prime_of_mem_primesUpTo hp).pos, ?_⟩
        rw [← M.periodic p hp n]
        exact h ⟨p, hp⟩
      · intro h ⟨p, hp⟩
        have hm := h p hp
        simp only [Ω, dif_pos hp, Finset.mem_filter] at hm
        change M.classify p n = σ ⟨p, hp⟩
        rw [M.periodic p hp n]
        exact hm.2
    have hmod : M.modLaw σ = ∏ p ∈ primesUpTo y, ((Ω p).card : ℝ) / (p : ℝ) := by
      simp only [LocalSieveModel.modLaw]
      rw [← Finset.prod_attach (primesUpTo y)]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp [Ω, p.2]
    have hcrt := crt_emp_approx (by omega : 1 ≤ N) (primesUpTo y)
      (fun _ hp => prime_of_mem_primesUpTo hp) Ω
      (fun p hp => by simp only [Ω, dif_pos hp]; exact Finset.filter_subset _ _)
    have hemp : M.empLaw x σ =
        (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ primesUpTo y, n % p ∈ Ω p)).card : ℝ) /
          (N : ℝ) := by
      simp only [LocalSieveModel.empLaw, N, hfilt]
    rw [← hemp, ← hmod] at hcrt
    have hle : M.modLaw σ - M.empLaw x σ ≤ (∏ p ∈ primesUpTo y, ((Ω p).card : ℝ)) / (N : ℝ) := by
      have h1 : M.modLaw σ - M.empLaw x σ ≤ |M.modLaw σ - M.empLaw x σ| := le_abs_self _
      rw [abs_sub_comm] at h1
      exact h1.trans hcrt
    have hsame : (∏ p ∈ primesUpTo y, ((Ω p).card : ℝ)) =
        ∏ p ∈ primesUpTo y,
          (if hp : p ∈ primesUpTo y then
            (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
          else 1) :=
      Finset.prod_congr rfl fun p hp => by simp [Ω, hp]
    rw [← hsame]
    exact max_le hle (div_nonneg (finset_prod_nonneg _ _ fun _ _ => by positivity) hNr.le)
  have hsum_cards : ∑ σ : M.Outcome,
      (∏ p : primesUpTo y,
        (((Finset.range p.1).filter (fun m => M.classify p.1 m = σ p)).card : ℝ)) =
      ∏ p ∈ primesUpTo y, (p : ℝ) := by
    rw [← Fintype.prod_sum (fun (p : primesUpTo y) (l : M.Label p.1) =>
      (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ))]
    calc ∏ p : primesUpTo y, ∑ l : M.Label p.1,
          (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ)
        = ∏ p : primesUpTo y, (p.1 : ℝ) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          have h := sum_local_fiber M p
          have hpr : (0 : ℝ) < (p.1 : ℝ) := by
            exact_mod_cast (prime_of_mem_primesUpTo p.2).pos
          rw [← finset_sum_div, div_eq_one_iff_eq hpr.ne'] at h
          exact h
      _ = ∏ p ∈ primesUpTo y, (p : ℝ) := Finset.prod_attach (primesUpTo y) (fun p => (p : ℝ))
  have hprim : (∏ p ∈ primesUpTo y, (p : ℝ)) ≤ (4 : ℝ) ^ y := by
    have h1 : (∏ p ∈ primesUpTo y, (p : ℝ)) ≤ (4 : ℝ) ^ ⌊y⌋₊ := by
      rw [primesUpTo_eq_natPrimesLe]
      have hc : ((∏ p ∈ natPrimesLe ⌊y⌋₊, p : ℕ) : ℝ) ≤ ((4 ^ ⌊y⌋₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (prod_natPrimesLe_le_four_pow ⌊y⌋₊)
      simpa using hc
    have h2 : (4 : ℝ) ^ ⌊y⌋₊ ≤ (4 : ℝ) ^ y := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
    exact h1.trans h2
  calc ∑ σ : M.Outcome, max (M.modLaw σ - M.empLaw x σ) 0
      ≤ ∑ σ : M.Outcome,
          (∏ p : primesUpTo y,
            (((Finset.range p.1).filter (fun m => M.classify p.1 m = σ p)).card : ℝ)) /
            (N : ℝ) := by
        refine Finset.sum_le_sum fun σ _ => (hatom σ).trans (le_of_eq ?_)
        congr 1
        rw [← Finset.prod_attach (primesUpTo y)]
        exact Finset.prod_congr rfl fun p _ => by simp [p.2]
    _ = (∏ p ∈ primesUpTo y, (p : ℝ)) / (N : ℝ) := by
        rw [← finset_sum_div, hsum_cards]
    _ ≤ (4 : ℝ) ^ y / (N : ℝ) := div_le_div_of_nonneg_right hprim hNr.le
    _ ≤ (2 * (4 : ℝ) ^ y) / x := by
        rw [div_le_div_iff₀ hNr (by linarith)]
        have : (0 : ℝ) < (4 : ℝ) ^ y := by positivity
        nlinarith

/-- Active probability `g(p) = |{m < p : classify p m ≠ zero p}| / p` at prime `p`. -/
private noncomputable def activeCard {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun m => M.classify p m ≠ M.zero p)).card

private noncomputable def activeProb {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (p : ℕ) : ℝ :=
  (activeCard M p : ℝ) / (p : ℝ)

private lemma activeProb_bounds {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    {p : ℕ} (hp : p ∈ primesUpTo y) :
    0 ≤ activeProb M p ∧ activeProb M p ≤ 1 ∧ activeProb M p ≤ (κ : ℝ) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (prime_of_mem_primesUpTo hp).pos
  have hle_p : activeCard M p ≤ p :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hle_k : activeCard M p ≤ κ := M.active_card_le p hp
  refine ⟨by simp only [activeProb]; positivity, ?_, ?_⟩
  · simp only [activeProb]; rw [div_le_one hp0]; exact_mod_cast hle_p
  · simp only [activeProb]; exact div_le_div_of_nonneg_right (by exact_mod_cast hle_k) hp0.le

private lemma subset_weight_sum_mul (P : Finset ℕ) (g w : ℕ → ℝ) :
    ∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p)) * (∏ p ∈ S, w p)) =
      ∏ p ∈ P, (1 + g p * (w p - 1)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hpins : (insert q P).powerset =
        P.powerset ∪ P.powerset.image (insert q) := Finset.powerset_insert P q
    have hpdisj : Disjoint P.powerset (P.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hq (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self q T))
    have hpinj : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
        insert q S₁ = insert q S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp hS₁ h)
      have h2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp hS₂ h)
      have := congr_arg (fun U : Finset ℕ => U.erase q) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hpins, Finset.sum_union hpdisj, Finset.sum_image hpinj, Finset.prod_insert hq]
    have h1 : ∑ S ∈ P.powerset,
        ((∏ p ∈ S, g p) * (∏ p ∈ insert q P \ S, (1 - g p)) * (∏ p ∈ S, w p)) =
        (1 - g q) * ∑ S ∈ P.powerset,
          ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p)) * (∏ p ∈ S, w p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hq (Finset.mem_powerset.mp hS h)
      have hsdiff : insert q P \ S = insert q (P \ S) := Finset.insert_sdiff_of_notMem _ hqS
      rw [hsdiff, Finset.prod_insert (fun h => hq (Finset.sdiff_subset h))]
      ring
    have h2 : ∑ S ∈ P.powerset,
        ((∏ p ∈ insert q S, g p) * (∏ p ∈ insert q P \ insert q S, (1 - g p)) *
          (∏ p ∈ insert q S, w p)) =
        (g q * w q) * ∑ S ∈ P.powerset,
          ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p)) * (∏ p ∈ S, w p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hq (Finset.mem_powerset.mp hS h)
      have hsdiff2 : insert q P \ insert q S = P \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          refine ⟨?_, fun h => hx2 (Or.inr h)⟩
          rcases hx1 with rfl | h
          · exact False.elim (hx2 (Or.inl rfl))
          · exact h
        · rintro ⟨hx1, hx2⟩
          exact ⟨Or.inr hx1, fun h => h.elim (fun e => hq (e ▸ hx1)) hx2⟩
      rw [Finset.prod_insert hqS, Finset.prod_insert hqS, hsdiff2]
      ring
    rw [h1, h2, ih]
    ring

/-- All-`κ`-uniform, all-`y`-uniform Rankin tail bound for the active prime product
`∏_{p ∈ S} p` over any subset `P_L ⊆ primesUpTo y`. -/
private lemma rankin_tail_le {y x theta : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hκ : 1 ≤ κ) (hy : 2 ≤ y) (hyx : y ≤ x) (htheta : 0 < theta)
    (P_L : Finset ℕ) (hPL : P_L ⊆ primesUpTo y)
    (hu : (1500 : ℝ) ≤ theta * (Real.log x / ((κ : ℝ) * Real.log y))) :
    ∑ S ∈ P_L.powerset.filter (fun S : Finset ℕ => x ^ theta < (∏ p ∈ S, (p : ℝ))),
        ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p))) ≤
      (theta * (Real.log x / ((κ : ℝ) * Real.log y)) / 1500) ^
        (-theta * (Real.log x / Real.log y)) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hxpos : 0 < x := by linarith
  have hκr : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  set u : ℝ := Real.log x / Real.log y
  set uκ : ℝ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by
    simp only [u, uκ]; field_simp
  have hu_pos : 0 < u := by
    have : 0 < theta * uκ := by linarith
    have : 0 < uκ := (mul_pos_iff_of_pos_left htheta).mp this
    rw [hu_eq]; positivity
  set v : ℝ := theta * uκ / 520
  have hv : (11 / 4 : ℝ) ≤ v := by simp only [v]; linarith
  have he1 : Real.exp 1 < (11 / 4 : ℝ) := exp_one_lt
  have hlogv : 1 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  set eta : ℝ := Real.log v / Real.log y
  have heta0 : 0 < eta := div_pos (by linarith) hly
  have hy_eta : y ^ eta = v := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
    have : Real.log y * eta = Real.log v := mul_div_cancel₀ _ hly.ne'
    rw [this, Real.exp_log (by linarith)]
  have hmarkov : ∑ S ∈ P_L.powerset.filter (fun S : Finset ℕ => x ^ theta < (∏ p ∈ S, (p : ℝ))),
      ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p))) ≤
      x ^ (-theta * eta) *
        ∏ p ∈ P_L, (1 + activeProb M p * ((p : ℝ) ^ eta - 1)) := by
    have hxt : 0 < x ^ (theta * eta) := Real.rpow_pos_of_pos hxpos _
    have hinv : x ^ (-theta * eta) = (x ^ (theta * eta))⁻¹ := by
      rw [neg_mul, Real.rpow_neg hxpos.le]
    rw [hinv, inv_mul_eq_div, le_div_iff₀' hxt, Finset.mul_sum,
      ← subset_weight_sum_mul P_L (activeProb M) (fun p => (p : ℝ) ^ eta)]
    calc ∑ S ∈ P_L.powerset.filter (fun S : Finset ℕ => x ^ theta < (∏ p ∈ S, (p : ℝ))),
          x ^ (theta * eta) *
            ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)))
        ≤ ∑ S ∈ P_L.powerset.filter (fun S : Finset ℕ => x ^ theta < (∏ p ∈ S, (p : ℝ))),
            ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)) *
              (∏ p ∈ S, (p : ℝ) ^ eta)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hS' := Finset.mem_filter.mp hS
          have hSsub : S ⊆ primesUpTo y := (Finset.mem_powerset.mp hS'.1).trans hPL
          have hw_nn : 0 ≤ (∏ p ∈ S, activeProb M p) *
              (∏ p ∈ P_L \ S, (1 - activeProb M p)) :=
            mul_nonneg
              (finset_prod_nonneg _ _ fun p hp => (activeProb_bounds M (hSsub hp)).1)
              (finset_prod_nonneg _ _ fun p hp => by
                have := (activeProb_bounds M (hPL (Finset.sdiff_subset hp))).2.1
                linarith)
          have hrp : x ^ (theta * eta) ≤ ∏ p ∈ S, (p : ℝ) ^ eta := by
            rw [Real.rpow_mul hxpos.le,
              ← finset_prod_rpow S (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) eta]
            exact Real.rpow_le_rpow (by positivity) hS'.2.le heta0.le
          rw [mul_comm (x ^ (theta * eta))]
          exact mul_le_mul_of_nonneg_left hrp hw_nn
      _ ≤ ∑ S ∈ P_L.powerset,
            ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)) *
              (∏ p ∈ S, (p : ℝ) ^ eta)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S hS _ => ?_
          have hSsub : S ⊆ P_L := Finset.mem_powerset.mp hS
          refine mul_nonneg (mul_nonneg ?_ ?_) ?_
          · exact finset_prod_nonneg _ _ fun p hp =>
              (activeProb_bounds M (hPL (hSsub hp))).1
          · exact finset_prod_nonneg _ _ fun p hp => by
              have := (activeProb_bounds M (hPL (Finset.sdiff_subset hp))).2.1; linarith
          · exact finset_prod_nonneg _ _ fun _ _ => by positivity
  have hprod_exp : ∏ p ∈ P_L, (1 + activeProb M p * ((p : ℝ) ^ eta - 1)) ≤
      Real.exp ((κ : ℝ) * ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ)) := by
    calc ∏ p ∈ P_L, (1 + activeProb M p * ((p : ℝ) ^ eta - 1))
        ≤ ∏ p ∈ P_L, Real.exp ((κ : ℝ) * (((p : ℝ) ^ eta - 1) / (p : ℝ))) := by
          refine finset_prod_le P_L _ _ ?_ ?_
          · intro p hp
            have hpr := prime_of_mem_primesUpTo (hPL hp)
            have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ eta :=
              Real.one_le_rpow (by exact_mod_cast hpr.one_lt.le) heta0.le
            have hg0 := (activeProb_bounds M (hPL hp)).1
            nlinarith
          · intro p hp
            have hpr := prime_of_mem_primesUpTo (hPL hp)
            have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ eta :=
              Real.one_le_rpow (by exact_mod_cast hpr.one_lt.le) heta0.le
            have hgk := (activeProb_bounds M (hPL hp)).2.2
            have hmul : activeProb M p * ((p : ℝ) ^ eta - 1) ≤
                (κ : ℝ) * (((p : ℝ) ^ eta - 1) / (p : ℝ)) := by
              calc activeProb M p * ((p : ℝ) ^ eta - 1)
                  ≤ ((κ : ℝ) / (p : ℝ)) * ((p : ℝ) ^ eta - 1) :=
                    mul_le_mul_of_nonneg_right hgk (by linarith)
                _ = (κ : ℝ) * (((p : ℝ) ^ eta - 1) / (p : ℝ)) := by ring
            have hexp := Real.add_one_le_exp ((κ : ℝ) * (((p : ℝ) ^ eta - 1) / (p : ℝ)))
            linarith
      _ = Real.exp (∑ p ∈ P_L, (κ : ℝ) * (((p : ℝ) ^ eta - 1) / (p : ℝ))) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp ((κ : ℝ) * ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Real.exp_le_exp.mpr
            (Finset.sum_le_sum_of_subset_of_nonneg hPL fun p hp _ => ?_)
          have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ eta :=
            Real.one_le_rpow (by exact_mod_cast (prime_of_mem_primesUpTo hp).one_lt.le)
              heta0.le
          have hp0 : (0 : ℝ) < (p : ℝ) :=
            by exact_mod_cast (prime_of_mem_primesUpTo hp).pos
          exact mul_nonneg hκr.le (div_nonneg (by linarith) hp0.le)
  have hsum_bound : (κ : ℝ) * ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤
      theta * u := by
    by_cases heta1 : eta ≤ 1
    · have ht1 : 1 ≤ eta * Real.log y := by
        simp only [eta]; rw [div_mul_cancel₀ _ hly.ne']; exact hlogv
      have hs := sum_prime_rpow_sub_one_div_le hy heta0 heta1 ht1
      have hetaly : eta * Real.log y = Real.log v := div_mul_cancel₀ _ hly.ne'
      rw [hy_eta, hetaly] at hs
      have hv_div : 260 * v / Real.log v ≤ 260 * v :=
        div_le_self (by linarith) hlogv
      have h200 : (κ : ℝ) * (260 * v) = (1 / 2 : ℝ) * (theta * u) := by
        simp only [v]; rw [hu_eq]; ring
      have h6 : 9 * (κ : ℝ) ≤ (1 / 2 : ℝ) * (theta * u) := by
        rw [hu_eq]; nlinarith
      nlinarith
    · have heta_gt : 1 < eta := lt_of_not_ge heta1
      have htriv : ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ) ≤ y ^ eta := by
        calc ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ)
            ≤ ∑ p ∈ primesUpTo y, (p : ℝ) ^ (eta - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp0 : (0 : ℝ) < (p : ℝ) :=
                by exact_mod_cast (prime_of_mem_primesUpTo hp).pos
              rw [Real.rpow_sub hp0, Real.rpow_one]
              exact div_le_div_of_nonneg_right (by linarith) hp0.le
          _ ≤ ∑ _p ∈ primesUpTo y, y ^ (eta - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact Real.rpow_le_rpow (Nat.cast_nonneg p)
                (le_of_mem_primesUpTo (by linarith) hp) (by linarith)
          _ = ((primesUpTo y).card : ℝ) * y ^ (eta - 1) := by simp
          _ ≤ y * y ^ (eta - 1) := by
              have hcard : (primesUpTo y).card ≤ ⌊y⌋₊ := by
                calc (primesUpTo y).card
                    ≤ (Finset.Icc 2 ⌊y⌋₊).card := Finset.card_filter_le _ _
                  _ ≤ ⌊y⌋₊ := by rw [Nat.card_Icc]; omega
              have hcy : ((primesUpTo y).card : ℝ) ≤ y :=
                (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
              exact mul_le_mul_of_nonneg_right hcy (by positivity)
          _ = y ^ eta := by
              rw [Real.rpow_sub (by linarith : 0 < y), Real.rpow_one,
                mul_div_cancel₀ _ (by linarith)]
      rw [hy_eta] at htriv
      have : (κ : ℝ) * v = (1 / 520 : ℝ) * (theta * u) := by
        simp only [v]; rw [hu_eq]; ring
      nlinarith
  have hxpow : x ^ (-theta * eta) = Real.exp (-theta * u * Real.log v) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    simp only [eta, u]
    field_simp
  have hbase : (0 : ℝ) < theta * uκ / 1500 := by linarith
  have hrhs : Real.exp (-theta * u * (Real.log v - 1)) ≤
      (theta * uκ / 1500) ^ (-theta * u) := by
    rw [Real.rpow_def_of_pos hbase]
    refine Real.exp_le_exp.mpr ?_
    have hlog_cmp : Real.log (theta * uκ / 1500) ≤ Real.log v - 1 := by
      have : Real.log v - 1 = Real.log (v / Real.exp 1) := by
        rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp]
      rw [this]
      have hbase' : (0 : ℝ) < theta * uκ / 1500 := by linarith
      refine Real.log_le_log hbase' ?_
      simp only [v]
      have hpos_tu : 0 < theta * uκ := by linarith
      have : theta * uκ / 520 / Real.exp 1 = theta * uκ / (520 * Real.exp 1) := div_div _ _ _
      rw [this]
      exact div_le_div_of_nonneg_left hpos_tu.le (by positivity) (by nlinarith [he1.le])
    have hneg : -theta * u ≤ 0 := by nlinarith
    have hmul := mul_le_mul_of_nonpos_right hlog_cmp hneg
    linarith
  calc ∑ S ∈ P_L.powerset.filter (fun S : Finset ℕ => x ^ theta < (∏ p ∈ S, (p : ℝ))),
        ((∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)))
      ≤ x ^ (-theta * eta) *
          Real.exp ((κ : ℝ) * ∑ p ∈ primesUpTo y, ((p : ℝ) ^ eta - 1) / (p : ℝ)) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hprod_exp (by positivity))
    _ ≤ Real.exp (-theta * u * Real.log v) * Real.exp (theta * u) := by
        rw [hxpow]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_bound)
          (Real.exp_pos _).le
    _ = Real.exp (-theta * u * (Real.log v - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (theta * uκ / 1500) ^ (-theta * u) := hrhs

/-! ### Section 3: Adaptive Brun--Hooley lower-bound sieve and smooth remainder -/

/-- Alternating truncated binomial identity: for `r ≥ 1` and any `K`,
`∑_{k=0}^K (-1)^k C(r, k) = (-1)^K C(r - 1, K)`. -/
private lemma alternating_choose_sum {r : ℕ} (hr : 1 ≤ r) :
    ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) =
      (-1 : ℝ) ^ K * (Nat.choose (r - 1) K : ℝ) := by
  rcases r with _ | d
  · omega
  · intro K
    rw [Nat.add_sub_cancel]
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ d K]
      push_cast
      rw [pow_succ (-1 : ℝ) K]
      ring

/-- Upper-bound Bonferroni inequality on a single prime bucket `T`. -/
private lemma single_bucket_bonferroni (T : Finset ℕ) (m : ℕ) :
    let ind : ℝ := if T = ∅ then 1 else 0
    let a : ℝ := ∑ E ∈ T.powerset.filter (fun E => E.card ≤ 2 * m), (-1 : ℝ) ^ E.card
    let c : ℝ := ∑ _E ∈ T.powerset.filter (fun E => E.card = 2 * m + 1), (1 : ℝ)
    ind ≤ a ∧ a - ind ≤ c := by
  intro ind a c
  by_cases hT : T = ∅
  · subst hT
    have h1 : a = 1 := by
      change ∑ E ∈ (∅ : Finset ℕ).powerset.filter (fun E => E.card ≤ 2 * m),
        (-1 : ℝ) ^ E.card = 1
      have hs : (∅ : Finset ℕ).powerset.filter (fun E => E.card ≤ 2 * m) = {∅} := by
        ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
      rw [hs, Finset.sum_singleton, Finset.card_empty, pow_zero]
    have h2 : c = 0 := by
      change ∑ _E ∈ (∅ : Finset ℕ).powerset.filter (fun E => E.card = 2 * m + 1),
        (1 : ℝ) = 0
      refine Finset.sum_eq_zero fun E hE => ?_
      have h' := Finset.mem_filter.mp hE
      have he : E = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp h'.1)
      simp [he] at h'
    have h0 : ind = 1 := rfl
    rw [h0, h1, h2]; constructor <;> norm_num
  · have hr : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
    have hind : ind = 0 := if_neg hT
    have ha : a = ∑ k ∈ Finset.range (2 * m + 1),
        ((-1 : ℝ) ^ k * (Nat.choose T.card k : ℝ)) := by
      have hpart : T.powerset.filter (fun E => E.card ≤ 2 * m) =
          (Finset.range (2 * m + 1)).biUnion (fun k => T.powersetCard k) := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨E.card, h2, h1, rfl⟩,
          fun ⟨_, h2, h1, heq⟩ => ⟨h1, heq ▸ h2⟩⟩
      change ∑ E ∈ T.powerset.filter (fun E => E.card ≤ 2 * m), (-1 : ℝ) ^ E.card = _
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        calc ∑ E ∈ T.powersetCard k, (-1 : ℝ) ^ E.card
            = ∑ _E ∈ T.powersetCard k, (-1 : ℝ) ^ k :=
              Finset.sum_congr rfl fun E hE => by
                rw [(Finset.mem_powersetCard.mp hE).2]
          _ = (Nat.choose T.card k : ℝ) * (-1 : ℝ) ^ k := by
              simp [Finset.card_powersetCard]
          _ = (-1 : ℝ) ^ k * (Nat.choose T.card k : ℝ) := mul_comm _ _
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro E h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
          (Finset.mem_powersetCard.mp h2).2)
    rw [ha, alternating_choose_sum hr (2 * m)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul, hind, sub_zero]
    have hc : c = (Nat.choose T.card (2 * m + 1) : ℝ) := by
      have hpc : T.powerset.filter (fun E => E.card = 2 * m + 1) =
          T.powersetCard (2 * m + 1) := by
        ext E; simp [Finset.mem_powersetCard]
      simp [c, hpc, Finset.card_powersetCard]
    rw [hc]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (show Nat.choose (T.card - 1) (2 * m) ≤
        Nat.choose T.card (2 * m + 1) by
      rcases hTc : T.card with _ | d
      · omega
      · rw [Nat.add_sub_cancel, Nat.choose_succ_succ d (2 * m)]
        omega)

/-- Multi-bucket Bonferroni product inequality: if `0 ≤ a j ≤ b j`, `a j ≤ 1`, and
`b j - a j ≤ c j` for `j < J`, then
`∏_{j < J} b j - ∑_{l < J} c l * ∏_{j ≠ l} b j ≤ ∏_{j < J} a j`. -/
private lemma multi_bucket_prod_le :
    ∀ (J : ℕ) (a b c : ℕ → ℝ),
      (∀ j < J, 0 ≤ a j ∧ a j ≤ b j ∧ a j ≤ 1 ∧ b j - a j ≤ c j) →
      (∏ j ∈ Finset.range J, b j) -
        (∑ l ∈ Finset.range J,
          c l * ∏ j ∈ (Finset.range J).erase l, b j) ≤
      ∏ j ∈ Finset.range J, a j := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    intro a b c h
    have hJ := h J (by omega)
    have hprev : ∀ j < J, 0 ≤ a j ∧ a j ≤ b j ∧ a j ≤ 1 ∧ b j - a j ≤ c j :=
      fun j hj => h j (by omega)
    have hih := ih a b c hprev
    set PA := ∏ j ∈ Finset.range J, a j
    set PB := ∏ j ∈ Finset.range J, b j
    set S := ∑ l ∈ Finset.range J, c l * ∏ j ∈ (Finset.range J).erase l, b j
    have hPA0 : 0 ≤ PA := finset_prod_nonneg _ _ fun j hj =>
      (hprev j (Finset.mem_range.mp hj)).1
    have hPA1 : PA ≤ 1 := by
      calc PA ≤ ∏ _j ∈ Finset.range J, (1 : ℝ) :=
            finset_prod_le _ _ _ (fun j hj => (hprev j (Finset.mem_range.mp hj)).1)
              (fun j hj => (hprev j (Finset.mem_range.mp hj)).2.2.1)
        _ = 1 := by simp
    have hPB0 : 0 ≤ PB := finset_prod_nonneg _ _ fun j hj => by
      have hj' := hprev j (Finset.mem_range.mp hj); linarith
    have hPA_le_PB : PA ≤ PB :=
      finset_prod_le _ _ _ (fun j hj => (hprev j (Finset.mem_range.mp hj)).1)
        (fun j hj => (hprev j (Finset.mem_range.mp hj)).2.1)
    have hbJ0 : 0 ≤ b J := by linarith [hJ.1, hJ.2.1]
    have hcJ0 : 0 ≤ c J := by linarith [hJ.2.1, hJ.2.2.2]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have herJ : (Finset.range (J + 1)).erase J = Finset.range J := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
    have hsum_er : ∑ l ∈ Finset.range J,
        c l * ∏ j ∈ (Finset.range (J + 1)).erase l, b j = b J * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlJ : l < J := Finset.mem_range.mp hl
      have her : (Finset.range (J + 1)).erase l = insert J ((Finset.range J).erase l) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      have hnot : J ∉ (Finset.range J).erase l := by simp
      rw [her, Finset.prod_insert hnot]
      ring
    rw [herJ, hsum_er]
    -- Need: PB * b J - (b J * S + c J * PB) <= PA * a J
    -- From hih: PB - S <= PA, so b J * (PB - S) <= b J * PA (as b J >= 0).
    -- Also c J * PB >= (b J - a J) * PB >= (b J - a J) * PA (as b J - a J >= 0, PB >= PA).
    have h1 : b J * (PB - S) ≤ b J * PA := mul_le_mul_of_nonneg_left hih hbJ0
    have h2 : (b J - a J) * PA ≤ c J * PB :=
      mul_le_mul hJ.2.2.2 hPA_le_PB hPA0 hcJ0
    linarith

/-- Single-bucket Brun--Hooley weights on a subset `E` with truncation parameter `m`. -/
private def bhAlpha (m : ℕ) (E : Finset ℕ) : ℝ :=
  if E.card ≤ 2 * m then (-1 : ℝ) ^ E.card else 0

private def bhBeta (m : ℕ) (E : Finset ℕ) : ℝ :=
  if E.card = 2 * m + 1 then 1 else 0

/-- Multi-bucket Brun--Hooley lower-bound sieve weight on `E ⊆ ⊔_{j < J} B j`. -/
private def bhLambda (J : ℕ) (B : ℕ → Finset ℕ) (m : ℕ → ℕ) (E : Finset ℕ) : ℝ :=
  (∏ j ∈ Finset.range J, bhAlpha (m j) (E ∩ B j)) -
    ∑ l ∈ Finset.range J,
      bhBeta (m l) (E ∩ B l) *
        ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j)

private lemma bhLambda_abs_le_one (J : ℕ) (B : ℕ → Finset ℕ) (m : ℕ → ℕ)
    (E : Finset ℕ) : |bhLambda J B m E| ≤ 1 := by
  have halpha_abs : ∀ j : ℕ, |bhAlpha (m j) (E ∩ B j)| ≤ 1 := by
    intro j
    simp only [bhAlpha]
    split_ifs <;> simp
  by_cases hall : ∀ j ∈ Finset.range J, (E ∩ B j).card ≤ 2 * m j
  · have hsum0 : ∑ l ∈ Finset.range J,
        bhBeta (m l) (E ∩ B l) *
          ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hle := hall l hl
      have hne : (E ∩ B l).card ≠ 2 * m l + 1 := by omega
      simp [bhBeta, hne]
    simp only [bhLambda, hsum0, sub_zero, Finset.abs_prod]
    calc ∏ j ∈ Finset.range J, |bhAlpha (m j) (E ∩ B j)|
        ≤ ∏ _j ∈ Finset.range J, (1 : ℝ) :=
          finset_prod_le _ _ _ (fun _ _ => abs_nonneg _) (fun j _ => halpha_abs j)
      _ = 1 := by simp
  · have hex : ∃ l₀ ∈ Finset.range J, ¬(E ∩ B l₀).card ≤ 2 * m l₀ := by
      by_contra hno
      exact hall fun j hj => Classical.byContradiction fun hnj => hno ⟨j, hj, hnj⟩
    rcases hex with ⟨l₀, hl₀, hgt⟩
    have hprod0 : ∏ j ∈ Finset.range J, bhAlpha (m j) (E ∩ B j) = 0 :=
      Finset.prod_eq_zero hl₀ (by simp [bhAlpha, hgt])
    have hother : ∀ l ∈ Finset.range J, l ≠ l₀ →
        bhBeta (m l) (E ∩ B l) *
          ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j) = 0 := by
      intro l _ hne
      have hmem : l₀ ∈ (Finset.range J).erase l :=
        Finset.mem_erase.mpr ⟨hne.symm, hl₀⟩
      have hp0 : ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j) = 0 :=
        Finset.prod_eq_zero hmem (by simp [bhAlpha, hgt])
      rw [hp0, mul_zero]
    simp only [bhLambda, hprod0, zero_sub, abs_neg]
    rw [Finset.sum_eq_single l₀ (fun l hl hne => hother l hl hne)
      (fun h => False.elim (h hl₀)), abs_mul, Finset.abs_prod]
    have hb : |bhBeta (m l₀) (E ∩ B l₀)| ≤ 1 := by
      simp only [bhBeta]; split_ifs <;> norm_num
    have hp : ∏ j ∈ (Finset.range J).erase l₀, |bhAlpha (m j) (E ∩ B j)| ≤ 1 := by
      calc ∏ j ∈ (Finset.range J).erase l₀, |bhAlpha (m j) (E ∩ B j)|
          ≤ ∏ _j ∈ (Finset.range J).erase l₀, (1 : ℝ) :=
            finset_prod_le _ _ _ (fun _ _ => abs_nonneg _) (fun j _ => halpha_abs j)
        _ = 1 := by simp
    calc |bhBeta (m l₀) (E ∩ B l₀)| *
          ∏ j ∈ (Finset.range J).erase l₀, |bhAlpha (m j) (E ∩ B j)|
        ≤ 1 * 1 := mul_le_mul hb hp (finset_prod_nonneg _ _ fun _ _ => abs_nonneg _)
          (by norm_num)
      _ = 1 := mul_one 1

private lemma bhLambda_support_card {J : ℕ} {B : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {E : Finset ℕ} (hne : bhLambda J B m E ≠ 0) {j : ℕ} (hj : j < J) :
    (E ∩ B j).card ≤ 2 * m j + 1 := by
  by_contra hgt
  have hjr : j ∈ Finset.range J := Finset.mem_range.mpr hj
  have ha0 : bhAlpha (m j) (E ∩ B j) = 0 := if_neg (by omega)
  have hb0 : bhBeta (m j) (E ∩ B j) = 0 := if_neg (by omega)
  apply hne
  simp only [bhLambda]
  have hp0 : ∏ i ∈ Finset.range J, bhAlpha (m i) (E ∩ B i) = 0 :=
    Finset.prod_eq_zero hjr ha0
  have hs0 : ∑ l ∈ Finset.range J,
      bhBeta (m l) (E ∩ B l) *
        ∏ i ∈ (Finset.range J).erase l, bhAlpha (m i) (E ∩ B i) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    by_cases hlj : l = j
    · subst hlj; rw [hb0, zero_mul]
    · have hm : j ∈ (Finset.range J).erase l :=
        Finset.mem_erase.mpr ⟨Ne.symm hlj, hjr⟩
      rw [Finset.prod_eq_zero hm ha0, mul_zero]
  rw [hp0, hs0, sub_self]

/-- Multiplicative factorization of sums over `R.powerset` across pairwise disjoint
buckets `B 0, ..., B (J - 1)` covering `R`. -/
private lemma sum_powerset_prod_buckets (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (R : Finset ℕ) (hR : R ⊆ I.biUnion B) (F : ℕ → Finset ℕ → ℝ) :
    ∑ E ∈ R.powerset, ∏ j ∈ I, F j (E ∩ B j) =
      ∏ j ∈ I, ∑ D ∈ (R ∩ B j).powerset, F j D := by
  classical
  induction I using Finset.induction_on generalizing R with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hR
    subst hR; simp
  | @insert j₀ I hj₀ ih =>
    have hdisj' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j) :=
      fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij
    let R₁ := R ∩ B j₀
    let R₂ := R \ B j₀
    have hR₂ : R₂ ⊆ I.biUnion B := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hm := hR hp.1
      rw [Finset.biUnion_insert, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact False.elim (hp.2 h1)
      · exact h2
    have hR_eq : R = R₁ ∪ R₂ := by
      ext p; simp only [R₁, R₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : p ∈ B j₀ <;> simp [h]
    rw [Finset.prod_insert hj₀]
    have hR₂_inter : ∀ j ∈ I, R₂ ∩ B j = R ∩ B j := by
      intro j hj
      have hd : Disjoint (B j₀) (B j) :=
        hdisj j₀ (Finset.mem_insert_self j₀ I) j (Finset.mem_insert_of_mem hj)
          (fun heq => hj₀ (heq ▸ hj))
      ext p
      simp only [R₂, Finset.mem_inter, Finset.mem_sdiff]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ =>
        ⟨⟨h1, fun h2 => Finset.disjoint_left.mp hd h2 h3⟩, h3⟩⟩
    have hprod_eq : ∏ j ∈ I, ∑ D ∈ (R ∩ B j).powerset, F j D =
        ∏ j ∈ I, ∑ D ∈ (R₂ ∩ B j).powerset, F j D :=
      Finset.prod_congr rfl fun j hj => by rw [hR₂_inter j hj]
    rw [hprod_eq, ← ih hdisj' R₂ hR₂, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨D₁, D₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset, hR_eq]
      exact Finset.union_subset_union hp.1 hp.2
    · rintro ⟨D₁, D₂⟩ hp ⟨D₁', D₂'⟩ hp' heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp hp'
      have h1 : (D₁ ∪ D₂) ∩ B j₀ = D₁ := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hp.1.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      have h1' : (D₁' ∪ D₂') ∩ B j₀ = D₁' := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hp'.1.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp'.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      have h2 : (D₁ ∪ D₂) \ B j₀ = D₂ := by
        rw [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr (hp.1.trans Finset.inter_subset_right),
          Finset.empty_union,
          Finset.sdiff_eq_self_of_disjoint
            (Finset.disjoint_of_subset_left hp.2 Finset.sdiff_disjoint)]
      have h2' : (D₁' ∪ D₂') \ B j₀ = D₂' := by
        rw [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr (hp'.1.trans Finset.inter_subset_right),
          Finset.empty_union,
          Finset.sdiff_eq_self_of_disjoint
            (Finset.disjoint_of_subset_left hp'.2 Finset.sdiff_disjoint)]
      exact Prod.ext (by rw [← h1, heq, h1']) (by rw [← h2, heq, h2'])
    · intro E hE
      have hER : E ⊆ R := Finset.mem_powerset.mp hE
      refine ⟨(E ∩ B j₀, E \ B j₀), Finset.mem_product.mpr ⟨?_, ?_⟩, by
        ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : p ∈ B j₀ <;> simp [h]⟩
      · exact Finset.mem_powerset.mpr (Finset.inter_subset_inter_right hER)
      · exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hER (Finset.Subset.refl _))
    · rintro ⟨D₁, D₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.prod_insert hj₀]
      have h1 : (D₁ ∪ D₂) ∩ B j₀ = D₁ := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hp.1.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hd : Disjoint (B j₀) (B j) :=
        hdisj j₀ (Finset.mem_insert_self j₀ I) j (Finset.mem_insert_of_mem hj)
          (fun heq => hj₀ (heq ▸ hj))
      have hd1 : Disjoint D₁ (B j) :=
        Finset.disjoint_of_subset_left (hp.1.trans Finset.inter_subset_right) hd
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd1,
        Finset.empty_union]

/-- Fundamental pointwise lower-bound sieve property of `bhLambda`. -/
private lemma bhLambda_pointwise_le (J : ℕ) (B : ℕ → Finset ℕ)
    (hdisj : ∀ i < J, ∀ j < J, i ≠ j → Disjoint (B i) (B j))
    (m : ℕ → ℕ) (T : Finset ℕ) (hT : T ⊆ (Finset.range J).biUnion B) :
    ∑ E ∈ T.powerset, bhLambda J B m E ≤ if T = ∅ then 1 else 0 := by
  have hd : ∀ i ∈ Finset.range J, ∀ j ∈ Finset.range J, i ≠ j → Disjoint (B i) (B j) :=
    fun i hi j hj => hdisj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  simp only [bhLambda, Finset.sum_sub_distrib]
  rw [sum_powerset_prod_buckets (Finset.range J) B hd T hT (fun j D => bhAlpha (m j) D),
    Finset.sum_comm]
  have hsecond : ∑ l ∈ Finset.range J, ∑ E ∈ T.powerset,
      bhBeta (m l) (E ∩ B l) *
        ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j) =
      ∑ l ∈ Finset.range J,
        (∑ D ∈ (T ∩ B l).powerset, bhBeta (m l) D) *
        ∏ j ∈ (Finset.range J).erase l,
          (∑ D ∈ (T ∩ B j).powerset, bhAlpha (m j) D) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    let Fl : ℕ → Finset ℕ → ℝ := fun j D =>
      if j = l then bhBeta (m l) D else bhAlpha (m j) D
    have hrew : ∀ E : Finset ℕ,
        bhBeta (m l) (E ∩ B l) *
          ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j) =
        ∏ j ∈ Finset.range J, Fl j (E ∩ B j) := by
      intro E
      rw [← Finset.mul_prod_erase (Finset.range J) _ hl]
      simp only [Fl, if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (Finset.mem_erase.mp hj).1).symm
    simp_rw [hrew]
    rw [sum_powerset_prod_buckets (Finset.range J) B hd T hT Fl,
      ← Finset.mul_prod_erase (Finset.range J) _ hl]
    simp only [Fl, if_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj =>
      Finset.sum_congr rfl fun D _ => if_neg (Finset.mem_erase.mp hj).1
  rw [hsecond]
  let a : ℕ → ℝ := fun j => if T ∩ B j = ∅ then 1 else 0
  let b : ℕ → ℝ := fun j => ∑ D ∈ (T ∩ B j).powerset, bhAlpha (m j) D
  let c : ℕ → ℝ := fun j => ∑ D ∈ (T ∩ B j).powerset, bhBeta (m j) D
  have hind : (∏ j ∈ Finset.range J, a j) = if T = ∅ then 1 else 0 := by
    by_cases hTe : T = ∅
    · subst hTe; simp [a]
    · rw [if_neg hTe]
      rcases Finset.nonempty_iff_ne_empty.mpr hTe with ⟨p, hp⟩
      rcases Finset.mem_biUnion.mp (hT hp) with ⟨j, hj, hpj⟩
      refine Finset.prod_eq_zero hj ?_
      have hne : T ∩ B j ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨p, Finset.mem_inter.mpr ⟨hp, hpj⟩⟩
      simp [a, hne]
  rw [← hind]
  refine multi_bucket_prod_le J a b c fun j _ => ?_
  have hbon := single_bucket_bonferroni (T ∩ B j) (m j)
  have hbeq : b j = ∑ E ∈ (T ∩ B j).powerset.filter (fun E => E.card ≤ 2 * m j),
      (-1 : ℝ) ^ E.card := by
    simp only [b, bhAlpha, Finset.sum_filter]
  have hceq : c j = ∑ _E ∈ (T ∩ B j).powerset.filter (fun E => E.card = 2 * m j + 1),
      (1 : ℝ) := by
    simp only [c, bhBeta, Finset.sum_filter]
  have ha01 : 0 ≤ a j ∧ a j ≤ 1 := by simp only [a]; split_ifs <;> norm_num
  exact ⟨ha01.1, hbeq ▸ hbon.1, ha01.2, hbeq ▸ hceq ▸ hbon.2⟩

/-- Main-term expectation lower bound for the Brun--Hooley lower-bound sieve. -/
private lemma bhLambda_expectation_ge (J : ℕ) (B : ℕ → Finset ℕ)
    (hdisj : ∀ i < J, ∀ j < J, i ≠ j → Disjoint (B i) (B j))
    (m : ℕ → ℕ) (R : Finset ℕ) (hR : R ⊆ (Finset.range J).biUnion B)
    (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1)
    (hsmall : ∑ l ∈ Finset.range J,
      (∑ D ∈ (R ∩ B l).powersetCard (2 * m l + 1), ∏ p ∈ D, g p) /
        (∏ p ∈ R ∩ B l, (1 - g p)) ≤ 1) :
    (∏ p ∈ R, (1 - g p)) *
      (1 - ∑ l ∈ Finset.range J,
        (∑ D ∈ (R ∩ B l).powersetCard (2 * m l + 1), ∏ p ∈ D, g p) /
          (∏ p ∈ R ∩ B l, (1 - g p))) ≤
      ∑ E ∈ R.powerset, bhLambda J B m E * ∏ p ∈ E, g p := by
  have hd : ∀ i ∈ Finset.range J, ∀ j ∈ Finset.range J, i ≠ j → Disjoint (B i) (B j) :=
    fun i hi j hj => hdisj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hprod_split : ∀ E ∈ R.powerset,
      ∏ p ∈ E, g p = ∏ j ∈ Finset.range J, ∏ p ∈ E ∩ B j, g p := by
    intro E hE
    have hER : E ⊆ R := Finset.mem_powerset.mp hE
    have hcov : E = (Finset.range J).biUnion (fun j => E ∩ B j) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hp => ?_, fun ⟨_, _, hp, _⟩ => hp⟩
      rcases Finset.mem_biUnion.mp (hR (hER hp)) with ⟨j, hj, hpj⟩
      exact ⟨j, hj, hp, hpj⟩
    conv_lhs => rw [hcov]
    refine Finset.prod_biUnion fun i hi j hj hij => ?_
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hd i hi j hj hij))
  let W : ℕ → ℝ := fun j => ∏ p ∈ R ∩ B j, (1 - g p)
  let A : ℕ → ℝ := fun j =>
    ∑ D ∈ (R ∩ B j).powerset, bhAlpha (m j) D * ∏ p ∈ D, g p
  let C : ℕ → ℝ := fun j =>
    ∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, g p
  have hW_pos : ∀ j ∈ Finset.range J, 0 < W j := fun j _ =>
    finset_prod_pos _ _ fun p hp => by
      have := (hg p (Finset.inter_subset_left hp)).2; linarith
  have hW_le_A : ∀ j ∈ Finset.range J, W j ≤ A j := by
    intro j _
    set Rj := R ∩ B j
    have hWj : W j = ∑ T ∈ Rj.powerset,
        (if T = ∅ then (1 : ℝ) else 0) *
          ((∏ p ∈ T, g p) * (∏ p ∈ Rj \ T, (1 - g p))) := by
      rw [Finset.sum_eq_single ∅]
      · simp [W, Rj]
      · intro T _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.empty_mem_powerset Rj))
    have hAj : A j = ∑ T ∈ Rj.powerset,
        (∑ D ∈ T.powerset, bhAlpha (m j) D) *
          ((∏ p ∈ T, g p) * (∏ p ∈ Rj \ T, (1 - g p))) := by
      simp_rw [Finset.sum_mul]
      have hswap : ∑ T ∈ Rj.powerset, ∑ D ∈ T.powerset,
          bhAlpha (m j) D * ((∏ p ∈ T, g p) * (∏ p ∈ Rj \ T, (1 - g p))) =
          ∑ D ∈ Rj.powerset, bhAlpha (m j) D * ((∏ p ∈ D, g p) *
            ∑ U ∈ (Rj \ D).powerset,
              ((∏ p ∈ U, g p) * (∏ p ∈ (Rj \ D) \ U, (1 - g p)) * (∏ _p ∈ U, (1 : ℝ)))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 \ x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨T, D⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
          exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 (Finset.Subset.refl _)⟩
        · rintro ⟨T₁, D₁⟩ hx₁ ⟨T₂, D₂⟩ hx₂ heq
          simp only [Finset.mem_sigma, Finset.mem_powerset, Sigma.mk.injEq] at hx₁ hx₂ heq
          have hd : D₁ = D₂ := heq.1
          subst hd
          have hs : T₁ \ D₁ = T₂ \ D₁ := eq_of_heq heq.2
          have ht : T₁ = T₂ := by
            rw [← Finset.union_sdiff_of_subset hx₁.2, hs,
              Finset.union_sdiff_of_subset hx₂.2]
          simp [ht]
        · rintro ⟨D, U⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
          have hdisjDU : Disjoint D U :=
            Finset.disjoint_of_subset_right hx.2 Finset.disjoint_sdiff
          refine ⟨⟨D ∪ U, D⟩, ⟨Finset.union_subset hx.1 (hx.2.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩, ?_⟩
          have hs : (D ∪ U) \ D = U := Finset.union_sdiff_cancel_left hdisjDU
          simp [hs]
        · rintro ⟨T, D⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
          have hT : T = D ∪ (T \ D) := (Finset.union_sdiff_of_subset hx.2).symm
          have hdDU : Disjoint D (T \ D) := Finset.disjoint_sdiff
          have hprodT : ∏ p ∈ T, g p = (∏ p ∈ D, g p) * (∏ p ∈ T \ D, g p) := by
            conv_lhs => rw [hT]
            exact Finset.prod_union hdDU
          have hsdiff : (Rj \ D) \ (T \ D) = Rj \ T := by
            ext p
            simp only [Finset.mem_sdiff]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h4 => h3 ⟨h4, h2⟩⟩,
              fun ⟨h1, h2⟩ => ⟨⟨h1, fun h3 => h2 (hx.2 h3)⟩, fun h3 => h2 h3.1⟩⟩
          rw [hprodT, hsdiff, Finset.prod_const_one]
          ring
      rw [hswap]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [subset_weight_sum_mul (Rj \ D) g (fun _ => 1)]
      simp
    rw [hWj, hAj]
    refine Finset.sum_le_sum fun T hT => ?_
    have hTR : T ⊆ R := (Finset.mem_powerset.mp hT).trans Finset.inter_subset_left
    have hnn : 0 ≤ (∏ p ∈ T, g p) * (∏ p ∈ Rj \ T, (1 - g p)) :=
      mul_nonneg (finset_prod_nonneg _ _ fun p hp => (hg p (hTR hp)).1)
        (finset_prod_nonneg _ _ fun p hp => by
          have := (hg p (Finset.inter_subset_left (Finset.sdiff_subset hp))).2; linarith)
    have hbon := (single_bucket_bonferroni T (m j)).1
    have hbeq : ∑ D ∈ T.powerset, bhAlpha (m j) D =
        ∑ D ∈ T.powerset.filter (fun D => D.card ≤ 2 * m j), (-1 : ℝ) ^ D.card := by
      simp [bhAlpha, Finset.sum_filter]
    exact mul_le_mul_of_nonneg_right (hbeq ▸ hbon) hnn
  have hC_nn : ∀ j ∈ Finset.range J, 0 ≤ C j := fun j _ =>
    Finset.sum_nonneg fun D hD => finset_prod_nonneg _ _ fun p hp =>
      (hg p (Finset.inter_subset_left ((Finset.mem_powersetCard.mp hD).1 hp))).1
  have hA_pos : ∀ j ∈ Finset.range J, 0 < A j :=
    fun j hj => lt_of_lt_of_le (hW_pos j hj) (hW_le_A j hj)
  have hrhs : ∑ E ∈ R.powerset, bhLambda J B m E * ∏ p ∈ E, g p =
      (∏ j ∈ Finset.range J, A j) * (1 - ∑ l ∈ Finset.range J, C l / A l) := by
    have h1 : ∑ E ∈ R.powerset,
        (∏ j ∈ Finset.range J, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p =
        ∏ j ∈ Finset.range J, A j := by
      calc ∑ E ∈ R.powerset,
            (∏ j ∈ Finset.range J, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p
          = ∑ E ∈ R.powerset,
              ∏ j ∈ Finset.range J, (bhAlpha (m j) (E ∩ B j) * ∏ p ∈ E ∩ B j, g p) := by
            refine Finset.sum_congr rfl fun E hE => ?_
            rw [hprod_split E hE, Finset.prod_mul_distrib]
        _ = ∏ j ∈ Finset.range J, A j :=
            sum_powerset_prod_buckets (Finset.range J) B hd R hR
              (fun j D => bhAlpha (m j) D * ∏ p ∈ D, g p)
    have h2 : ∑ E ∈ R.powerset,
        (∑ l ∈ Finset.range J, bhBeta (m l) (E ∩ B l) *
          ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p =
        ∑ l ∈ Finset.range J, C l * ∏ j ∈ (Finset.range J).erase l, A j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      let Gl : ℕ → Finset ℕ → ℝ := fun j D =>
        (if j = l then bhBeta (m l) D else bhAlpha (m j) D) * ∏ p ∈ D, g p
      have hrew : ∀ E ∈ R.powerset,
          bhBeta (m l) (E ∩ B l) *
            (∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p =
          ∏ j ∈ Finset.range J, Gl j (E ∩ B j) := by
        intro E hE
        rw [hprod_split E hE,
          ← Finset.mul_prod_erase (Finset.range J) (fun j => Gl j (E ∩ B j)) hl,
          ← Finset.mul_prod_erase (Finset.range J) (fun j => ∏ p ∈ E ∩ B j, g p) hl]
        have hGl_l : Gl l (E ∩ B l) = bhBeta (m l) (E ∩ B l) * ∏ p ∈ E ∩ B l, g p := by
          dsimp only [Gl]; rw [if_pos rfl]
        have heq : ∏ j ∈ (Finset.range J).erase l, Gl j (E ∩ B j) =
            (∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j)) *
              (∏ j ∈ (Finset.range J).erase l, ∏ p ∈ E ∩ B j, g p) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          dsimp only [Gl]; rw [if_neg (Finset.mem_erase.mp hj).1]
        rw [hGl_l, heq]
        ring
      rw [Finset.sum_congr rfl hrew,
        sum_powerset_prod_buckets (Finset.range J) B hd R hR Gl,
        ← Finset.mul_prod_erase (Finset.range J) _ hl]
      congr 1
      · simp only [Gl, bhBeta, C]
        simp [Finset.sum_filter, Finset.powersetCard_eq_filter]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [Gl, if_neg (Finset.mem_erase.mp hj).1, A]
    have hsplit_lam : ∑ E ∈ R.powerset, bhLambda J B m E * ∏ p ∈ E, g p =
        (∑ E ∈ R.powerset,
          (∏ j ∈ Finset.range J, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p) -
        (∑ E ∈ R.powerset,
          (∑ l ∈ Finset.range J, bhBeta (m l) (E ∩ B l) *
            ∏ j ∈ (Finset.range J).erase l, bhAlpha (m j) (E ∩ B j)) * ∏ p ∈ E, g p) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun E _ => sub_mul _ _ _
    rw [hsplit_lam, h1, h2, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hAl : A l ≠ 0 := (hA_pos l hl).ne'
    set P_er := ∏ j ∈ (Finset.range J).erase l, A j
    have hfacA : ∏ j ∈ Finset.range J, A j = A l * P_er :=
      (Finset.mul_prod_erase (Finset.range J) A hl).symm
    rw [hfacA, mul_comm (A l) P_er, mul_assoc, mul_div_cancel₀ _ hAl, mul_comm]
  have hWprod : ∏ p ∈ R, (1 - g p) = ∏ j ∈ Finset.range J, W j := by
    have hcov : R = (Finset.range J).biUnion (fun j => R ∩ B j) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hp => ?_, fun ⟨_, _, hp, _⟩ => hp⟩
      rcases Finset.mem_biUnion.mp (hR hp) with ⟨j, hj, hpj⟩
      exact ⟨j, hj, hp, hpj⟩
    conv_lhs => rw [hcov]
    exact Finset.prod_biUnion fun i hi j hj hij =>
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hd i hi j hj hij))
  rw [hrhs, hWprod]
  have hsum_le : ∑ l ∈ Finset.range J, C l / A l ≤ ∑ l ∈ Finset.range J, C l / W l :=
    Finset.sum_le_sum fun l hl =>
      div_le_div_of_nonneg_left (hC_nn l hl) (hW_pos l hl) (hW_le_A l hl)
  have hprod_le : ∏ j ∈ Finset.range J, W j ≤ ∏ j ∈ Finset.range J, A j :=
    finset_prod_le _ _ _ (fun j hj => (hW_pos j hj).le) hW_le_A
  exact mul_le_mul hprod_le (by linarith) (by linarith)
    (finset_prod_nonneg _ _ fun j hj => (hA_pos j hj).le)

/-- Elementary symmetric polynomial upper bound `e_K(g) ≤ (e * (∑ g) / K)^K`. -/
private lemma esymm_le_pow (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ D ∈ P.powersetCard K, ∏ p ∈ D, g p ≤
      (Real.exp 1 * (∑ p ∈ P, g p) / (K : ℝ)) ^ K := by
  have hfac : ((K.factorial : ℕ) : ℝ) * (∑ D ∈ P.powersetCard K, ∏ p ∈ D, g p) ≤
      (∑ p ∈ P, g p) ^ K := by
    induction K with
    | zero =>
      simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [Finset.powersetCard_one]
      · have ih' := ih (by omega)
        have hstep : ((k + 1 : ℕ) : ℝ) *
            (∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, g p) ≤
            (∑ p ∈ P, g p) * (∑ E ∈ P.powersetCard k, ∏ p ∈ E, g p) := by
          have hlhs : ((k + 1 : ℕ) : ℝ) *
              (∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, g p) =
              ∑ D ∈ P.powersetCard (k + 1), ∑ q ∈ D, ∏ p ∈ D, g p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun D hD => ?_
            rw [Finset.sum_const, (Finset.mem_powersetCard.mp hD).2, nsmul_eq_mul]
          rw [hlhs, Finset.sum_mul_sum, Finset.sum_sigma', ← Finset.sum_product']
          -- Inject sigma (D, q in D) into P x powersetCard k via (q, D.erase q)
          have hinj : ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun D => D),
              ∏ p ∈ x.1, g p ≤
              ∑ y ∈ P ×ˢ P.powersetCard k, g y.1 * ∏ p ∈ y.2, g p := by
            let sub : Finset (ℕ × Finset ℕ) :=
              (P ×ˢ P.powersetCard k).filter (fun y => y.1 ∉ y.2)
            have hbij : ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun D => D),
                ∏ p ∈ x.1, g p =
                ∑ y ∈ sub, g y.1 * ∏ p ∈ y.2, g p := by
              refine Finset.sum_bij (fun x _ => (x.2, x.1.erase x.2)) ?_ ?_ ?_ ?_
              · rintro ⟨D, q⟩ hx
                simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1.1 hx.2,
                  Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset q D).trans hx.1.1, ?_⟩⟩,
                  Finset.notMem_erase q D⟩
                rw [Finset.card_erase_of_mem hx.2, hx.1.2, Nat.add_sub_cancel]
              · rintro ⟨D₁, q₁⟩ hx₁ ⟨D₂, q₂⟩ hx₂ heq
                simp only [Finset.mem_sigma, Prod.mk.injEq] at hx₁ hx₂ heq
                have hq : q₁ = q₂ := heq.1
                subst hq
                have hD : D₁ = D₂ := by
                  rw [← Finset.insert_erase hx₁.2, heq.2, Finset.insert_erase hx₂.2]
                simp [hD]
              · rintro ⟨q, E⟩ hy
                simp only [sub, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_powersetCard] at hy
                refine ⟨⟨insert q E, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.insert_subset_iff.mpr ⟨hy.1.1, hy.1.2.1⟩, by
                    rw [Finset.card_insert_of_notMem hy.2, hy.1.2.2]⟩,
                  Finset.mem_insert_self q E⟩, ?_⟩
                simp [Finset.erase_insert hy.2]
              · rintro ⟨D, q⟩ hx
                rw [← Finset.mul_prod_erase D g (Finset.mem_sigma.mp hx).2]
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun y hy _ => by
                rw [Finset.mem_product, Finset.mem_powersetCard] at hy
                exact mul_nonneg (hg y.1 hy.1)
                  (finset_prod_nonneg _ _ fun p hp => hg p (hy.2.1 hp))
          exact hinj
        rw [Nat.factorial_succ]
        push_cast
        have hfk : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := Nat.cast_nonneg _
        have hS0 : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hg
        have hk1c : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1c] at hstep
        calc ((k : ℝ) + 1) * ((k.factorial : ℕ) : ℝ) *
              (∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, g p)
            = ((k.factorial : ℕ) : ℝ) * (((k : ℝ) + 1) *
                (∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, g p)) := by ring
          _ ≤ ((k.factorial : ℕ) : ℝ) *
              ((∑ p ∈ P, g p) * (∑ E ∈ P.powersetCard k, ∏ p ∈ E, g p)) :=
              mul_le_mul_of_nonneg_left hstep hfk
          _ = (∑ p ∈ P, g p) *
              (((k.factorial : ℕ) : ℝ) * (∑ E ∈ P.powersetCard k, ∏ p ∈ E, g p)) := by
              ring
          _ ≤ (∑ p ∈ P, g p) * (∑ p ∈ P, g p) ^ k :=
              mul_le_mul_of_nonneg_left ih' hS0
          _ = (∑ p ∈ P, g p) ^ (k + 1) := by rw [pow_succ']
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfpos : (0 : ℝ) < ((K.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hstirling : (K : ℝ) ^ K / ((K.factorial : ℕ) : ℝ) ≤ (Real.exp 1) ^ K := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (K : ℝ) hKr.le K
  have hS0 : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hg
  calc ∑ D ∈ P.powersetCard K, ∏ p ∈ D, g p
      ≤ (∑ p ∈ P, g p) ^ K / ((K.factorial : ℕ) : ℝ) :=
        (le_div_iff₀' hfpos).mpr hfac
    _ = ((K : ℝ) ^ K / ((K.factorial : ℕ) : ℝ)) * ((∑ p ∈ P, g p) / (K : ℝ)) ^ K := by
        rw [div_pow]; field_simp
    _ ≤ (Real.exp 1) ^ K * ((∑ p ∈ P, g p) / (K : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right hstirling (pow_nonneg (div_nonneg hS0 hKr.le) K)
    _ = (Real.exp 1 * (∑ p ∈ P, g p) / (K : ℝ)) ^ K := by
        rw [← mul_pow, mul_div_assoc]

/-! ### Section 3b: Small-prime absorption, geometric-log buckets, and master sieve bound -/

private lemma one_sub_ge_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (1 / 2 : ℝ)) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by
    have := Real.add_one_le_exp (2 * t); linarith
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h3 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - t)
    linarith
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * t)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Geometric-log prime bucket partition of `P_L = {p ≤ y : 2κ < p}` for `γ ∈ (0, 1 / 4]`,
with log-free reciprocal sum `∑_{p ∈ B j} 1 / p ≤ log (1 / γ) + 17`. -/
private lemma geom_bucket_partition {y γ : ℝ} {κ : ℕ} (hκ : 1 ≤ κ) (hy : 2 ≤ y)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (1 / 4 : ℝ)) :
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let J : ℕ := ⌊2 * Real.log y⌋₊ + 1
    let B : ℕ → Finset ℕ := fun j =>
      P_L.filter (fun p : ℕ => y ^ (γ ^ (j + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ y ^ (γ ^ j))
    (∀ i < J, ∀ j < J, i ≠ j → Disjoint (B i) (B j)) ∧
    P_L ⊆ (Finset.range J).biUnion B ∧
    (∀ j < J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ γ ^ j * Real.log y) ∧
    (∀ j < J, ∑ p ∈ B j, (1 / (p : ℝ)) ≤ Real.log (1 / γ) + 17) := by
  intro P_L J B
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hy0 : 0 < y := by linarith
  have hpow_anti : ∀ a b : ℕ, a ≤ b → γ ^ b ≤ γ ^ a := fun _ _ hab =>
    pow_le_pow_of_le_one hγ0.le (by linarith) hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [B, Finset.mem_filter] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : y ^ (γ ^ j) ≤ y ^ (γ ^ (i + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (hpow_anti (i + 1) j (by omega))
      linarith [hpi.2.1, hpj.2.2]
    · have hle : y ^ (γ ^ i) ≤ y ^ (γ ^ (j + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (hpow_anti (j + 1) i (by omega))
      linarith [hpj.2.1, hpi.2.2]
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpy : (p : ℝ) ≤ y := le_of_mem_primesUpTo hy0.le hp'.1
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      have : 2 < p := by omega
      exact_mod_cast this
    have hp_top : (p : ℝ) ≤ y ^ (γ ^ 0) := by simpa using hpy
    have hp_bot : y ^ (γ ^ J) < (p : ℝ) := by
      have h4J : (J : ℝ) ≤ (4 : ℝ) ^ J := by
        have hnat : ∀ n : ℕ, n ≤ 4 ^ n := fun n => by
          induction n with
          | zero => simp
          | succ k ih =>
            have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
            rw [pow_succ]; omega
        exact_mod_cast hnat J
      have hγJ : γ ^ J ≤ 1 / (J : ℝ) := by
        have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
        calc γ ^ J ≤ (1 / 4 : ℝ) ^ J := pow_le_pow_left₀ hγ0.le hγ1 J
          _ = 1 / (4 : ℝ) ^ J := one_div_pow 4 J
          _ ≤ 1 / (J : ℝ) := one_div_le_one_div_of_le hJpos h4J
      have hJgt : 2 * Real.log y < (J : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
      have hexp_lt : γ ^ J * Real.log y < Real.log 2 := by
        have h1 : γ ^ J * Real.log y ≤ Real.log y / (J : ℝ) := by
          have := mul_le_mul_of_nonneg_right hγJ hly.le
          rwa [one_div_mul_eq_div] at this
        have h2 : Real.log y / (J : ℝ) ≤ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith [log_two_gt]
      calc y ^ (γ ^ J) = Real.exp (Real.log y * γ ^ J) := Real.rpow_def_of_pos hy0 _
        _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
        _ < (p : ℝ) := hp2
    have hex : ∀ k : ℕ, y ^ (γ ^ k) < (p : ℝ) → (p : ℝ) ≤ y ^ (γ ^ 0) →
        ∃ j < k, y ^ (γ ^ (j + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ y ^ (γ ^ j) := by
      intro k
      induction k with
      | zero => intro h1 h2; exfalso; linarith
      | succ k ih =>
        intro h1 h2
        by_cases hmid : y ^ (γ ^ k) < (p : ℝ)
        · rcases ih hmid h2 with ⟨j, hjk, hj⟩
          exact ⟨j, by omega, hj⟩
        · exact ⟨k, by omega, h1, not_lt.mp hmid⟩
    rcases hex J hp_bot hp_top with ⟨j, hjJ, hj1, hj2⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ,
      Finset.mem_filter.mpr ⟨hp, hj1, hj2⟩⟩
  · intro j _ p hp
    have hp' := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < (p : ℝ) :=
      by exact_mod_cast (prime_of_mem_primesUpTo (Finset.mem_filter.mp hp'.1).1).pos
    calc Real.log (p : ℝ) ≤ Real.log (y ^ (γ ^ j)) := Real.log_le_log hp0 hp'.2.2
      _ = γ ^ j * Real.log y := Real.log_rpow hy0 _
  · intro j _
    set w0 : ℝ := y ^ (γ ^ j)
    set w1 : ℝ := max 2 (y ^ (γ ^ (j + 1)))
    have hnn : 0 ≤ Real.log (1 / γ) + 17 := by
      have : 1 ≤ 1 / γ := (one_le_div hγ0).mpr (by linarith)
      have := Real.log_nonneg this; linarith
    by_cases hw0 : 2 ≤ w0
    · have hw1_ge : 2 ≤ w1 := le_max_left _ _
      have hw1_le : w1 ≤ w0 := max_le hw0
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (hpow_anti j (j + 1) (by omega)))
      have hsub : B j ⊆ (primesUpTo w0).filter (fun p : ℕ => w1 < (p : ℝ)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpL := Finset.mem_filter.mp hp'.1
        have hp2 : (2 : ℝ) < (p : ℝ) := by
          have : 2 < p := by omega
          exact_mod_cast this
        exact Finset.mem_filter.mpr
          ⟨mem_primesUpTo_of_le (prime_of_mem_primesUpTo hpL.1) hp'.2.2,
            max_lt hp2 hp'.2.1⟩
      have hs1 : ∑ p ∈ B j, (1 / (p : ℝ)) ≤
          ∑ p ∈ (primesUpTo w0).filter (fun p : ℕ => w1 < (p : ℝ)), (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hs2 := sum_prime_inv_Ioc_le_add hw1_ge hw1_le
      have hlw0 : Real.log w0 = γ ^ j * Real.log y := Real.log_rpow hy0 _
      have hlw1 : γ ^ (j + 1) * Real.log y ≤ Real.log w1 := by
        calc γ ^ (j + 1) * Real.log y = Real.log (y ^ (γ ^ (j + 1))) :=
              (Real.log_rpow hy0 _).symm
          _ ≤ Real.log w1 := Real.log_le_log (Real.rpow_pos_of_pos hy0 _) (le_max_right _ _)
      have hratio : Real.log w0 / Real.log w1 ≤ 1 / γ := by
        have hpos1 : 0 < γ ^ (j + 1) * Real.log y := mul_pos (pow_pos hγ0 _) hly
        calc Real.log w0 / Real.log w1
            ≤ (γ ^ j * Real.log y) / (γ ^ (j + 1) * Real.log y) := by
              rw [hlw0]
              exact div_le_div_of_nonneg_left (mul_pos (pow_pos hγ0 _) hly).le hpos1 hlw1
          _ = 1 / γ := by
              rw [pow_succ]
              have h1 : γ ^ j ≠ 0 := (pow_pos hγ0 j).ne'
              field_simp
      have hlog_le : Real.log (Real.log w0 / Real.log w1) ≤ Real.log (1 / γ) :=
        Real.log_le_log (div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith)))
          hratio
      linarith
    · have hemp : B j = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hcond
        have hp2 : (2 : ℝ) < (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2
          have : 2 < p := by omega
          exact_mod_cast this
        linarith [hcond.2]
      rw [hemp, Finset.sum_empty]
      exact hnn

/-- Single-slice one-sided Brun--Hooley sieve estimate with exact small-prime absorption. -/
private lemma slice_atom_sieve_le {y x γ s : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hκ : 1 ≤ κ) (hy : 2 ≤ y) (hyx : y ≤ x) (hγ0 : 0 < γ) (hγ1 : γ ≤ (1 / 4 : ℝ))
    (m : ℕ → ℕ) (S : Finset ℕ)
    (hS : S ⊆ (primesUpTo y).filter (fun p : ℕ => 2 * κ < p))
    (hsupp : ∑ j ∈ Finset.range (⌊2 * Real.log y⌋₊ + 1),
      ((2 * m j + 1 : ℕ) : ℝ) * γ ^ j ≤ s) :
    let P_S : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let J : ℕ := ⌊2 * Real.log y⌋₊ + 1
    let Bg : ℝ := Real.log (1 / γ) + 17
    let qS : ℝ := (∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p))
    let err : ℝ := ∑ j ∈ Finset.range J,
      Real.exp (2 * Bg * (κ : ℝ)) *
        (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1)
    let rem : ℝ := ((∏ p ∈ P_S, (p : ℝ)) / (⌊x⌋₊ : ℝ)) *
      ∑ E ∈ (P_L \ S).powerset.filter (fun E : Finset ℕ => (∏ p ∈ E, (p : ℝ)) ≤ y ^ s),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ))
    ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
        P_L.filter (fun p : ℕ =>
          ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
      max (M.modLaw σ - M.empLaw x σ) 0 ≤ qS * err + rem := by
  intro P_S P_L J Bg qS err rem
  have hx2 : 2 ≤ x := le_trans hy hyx
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  let B : ℕ → Finset ℕ := fun j =>
    P_L.filter (fun p : ℕ => y ^ (γ ^ (j + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ y ^ (γ ^ j))
  obtain ⟨hBdisj, hBcov, hBlog, hBinv⟩ := geom_bucket_partition hκ hy hγ0 hγ1
  set R := P_L \ S
  have hRsub : R ⊆ (Finset.range J).biUnion B := Finset.sdiff_subset.trans hBcov
  have hPL_sub : P_L ⊆ primesUpTo y := Finset.filter_subset _ _
  have hPS_sub : P_S ⊆ primesUpTo y := Finset.filter_subset _ _
  have hPS_PL_disj : Disjoint P_S P_L := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hPS_PL_union : P_S ∪ P_L = primesUpTo y := by
    ext p; simp only [P_S, P_L, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
      fun h => if hle : p ≤ 2 * κ then Or.inl ⟨h, hle⟩ else Or.inr ⟨h, by omega⟩⟩
  have hgR : ∀ p ∈ R, 0 ≤ activeProb M p ∧ activeProb M p < 1 := by
    intro p hp
    have hpL := Finset.sdiff_subset hp
    have hp2k : 2 * κ < p := (Finset.mem_filter.mp hpL).2
    have hb := activeProb_bounds M (hPL_sub hpL)
    have hp0 : (0 : ℝ) < (p : ℝ) :=
      by exact_mod_cast (prime_of_mem_primesUpTo (hPL_sub hpL)).pos
    have hkp : (κ : ℝ) / (p : ℝ) < (1 / 2 : ℝ) := by
      rw [div_lt_div_iff₀ hp0 (by norm_num)]
      have : 2 * (κ : ℝ) < (p : ℝ) := by exact_mod_cast hp2k
      linarith
    exact ⟨hb.1, by linarith [hb.2.2]⟩
  have hbucket_ratio : ∀ j ∈ Finset.range J,
      (∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p) /
        (∏ p ∈ R ∩ B j, (1 - activeProb M p)) ≤
      Real.exp (2 * Bg * (κ : ℝ)) *
        (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp hj
    have hsig : ∑ p ∈ R ∩ B j, activeProb M p ≤ Bg * (κ : ℝ) := by
      calc ∑ p ∈ R ∩ B j, activeProb M p
          ≤ ∑ p ∈ B j, activeProb M p :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p hp _ =>
              (activeProb_bounds M (hPL_sub (Finset.filter_subset _ _ hp))).1
        _ ≤ ∑ p ∈ B j, (κ : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have h := (activeProb_bounds M (hPL_sub (Finset.filter_subset _ _ hp))).2.2
            rwa [mul_one_div]
        _ = (κ : ℝ) * ∑ p ∈ B j, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (κ : ℝ) * Bg := mul_le_mul_of_nonneg_left (hBinv j hjJ) (Nat.cast_nonneg κ)
        _ = Bg * (κ : ℝ) := mul_comm _ _
    have hC : ∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p ≤
        (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) := by
      have h1 := esymm_le_pow (R ∩ B j) (activeProb M)
        (fun p hp => (hgR p (Finset.inter_subset_left hp)).1) (by omega : 1 ≤ 2 * m j + 1)
      have hs0 : 0 ≤ ∑ p ∈ R ∩ B j, activeProb M p :=
        Finset.sum_nonneg fun p hp => (hgR p (Finset.inter_subset_left hp)).1
      have hbase_le : Real.exp 1 * (∑ p ∈ R ∩ B j, activeProb M p) /
          ((2 * m j + 1 : ℕ) : ℝ) ≤
          Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ) := by
        rw [mul_assoc (Real.exp 1) Bg (κ : ℝ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsig (Real.exp_pos 1).le) (by positivity)
      exact h1.trans (pow_le_pow_left₀ (by positivity) hbase_le _)
    have hW_ge : Real.exp (-(2 * Bg * (κ : ℝ))) ≤
        ∏ p ∈ R ∩ B j, (1 - activeProb M p) := by
      calc Real.exp (-(2 * Bg * (κ : ℝ)))
          ≤ Real.exp (∑ p ∈ R ∩ B j, (-2 * activeProb M p)) := by
            refine Real.exp_le_exp.mpr ?_; rw [← Finset.mul_sum]; linarith
        _ = ∏ p ∈ R ∩ B j, Real.exp (-2 * activeProb M p) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ R ∩ B j, (1 - activeProb M p) :=
            finset_prod_le _ _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp => by
              have hpL := Finset.sdiff_subset (Finset.inter_subset_left hp)
              have hp2k : 2 * κ < p := (Finset.mem_filter.mp hpL).2
              have hb := activeProb_bounds M (hPL_sub hpL)
              have hp0 : (0 : ℝ) < (p : ℝ) :=
                by exact_mod_cast (prime_of_mem_primesUpTo (hPL_sub hpL)).pos
              have : 2 * (κ : ℝ) < (p : ℝ) := by exact_mod_cast hp2k
              have hk : (κ : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) := by
                rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
              exact one_sub_ge_exp_neg_two hb.1 (hb.2.2.trans hk)
    have hC_nn : 0 ≤ ∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1),
        ∏ p ∈ D, activeProb M p :=
      Finset.sum_nonneg fun _ hD => finset_prod_nonneg _ _ fun p hp =>
        (hgR p (Finset.inter_subset_left ((Finset.mem_powersetCard.mp hD).1 hp))).1
    calc (∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p) /
          (∏ p ∈ R ∩ B j, (1 - activeProb M p))
        ≤ (∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p) /
          Real.exp (-(2 * Bg * (κ : ℝ))) :=
          div_le_div_of_nonneg_left hC_nn (Real.exp_pos _) hW_ge
      _ = Real.exp (2 * Bg * (κ : ℝ)) *
          (∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
      _ ≤ Real.exp (2 * Bg * (κ : ℝ)) *
          (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) :=
          mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
  have hrem_nn : 0 ≤ rem :=
    mul_nonneg (div_nonneg (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _) hNr.le)
      (Finset.sum_nonneg fun _ _ => finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
  let slice : Finset M.Outcome := Finset.univ.filter (fun σ : M.Outcome =>
    P_L.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S)
  have hsum_slice : ∑ σ ∈ slice, M.modLaw σ = qS := by
    let Sp : ∀ p : primesUpTo y, Finset (M.Label p.1) := fun p =>
      if p.1 ∈ P_L then
        if p.1 ∈ S then Finset.univ.erase (M.zero p.1) else {M.zero p.1}
      else Finset.univ
    let RL : Finset (primesUpTo y) := Finset.univ.filter (fun p => p.1 ∈ P_L)
    have hslice_eq : slice =
        Finset.univ.filter (fun σ : M.Outcome => ∀ p ∈ RL, σ p ∈ Sp p) := by
      ext σ
      simp only [slice, RL, Sp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h p hpL
        rw [if_pos hpL]
        by_cases hpS : p.1 ∈ S
        · rw [if_pos hpS]
          rcases (Finset.mem_filter.mp (h ▸ hpS)).2 with ⟨_, hne⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        · rw [if_neg hpS, Finset.mem_singleton]
          by_contra hne
          exact hpS (h ▸ Finset.mem_filter.mpr ⟨hpL, p.2, hne⟩)
      · intro h
        ext q; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hqL, hqy, hne⟩
          have hm := h ⟨q, hqy⟩ hqL; rw [if_pos hqL] at hm
          by_cases hqS : q ∈ S
          · exact hqS
          · rw [if_neg hqS, Finset.mem_singleton] at hm; exact False.elim (hne hm)
        · intro hqS
          have hqL : q ∈ P_L := hS hqS
          have hqy : q ∈ primesUpTo y := hPL_sub hqL
          have hm := h ⟨q, hqy⟩ hqL; rw [if_pos hqL, if_pos hqS] at hm
          exact ⟨hqL, hqy, (Finset.mem_erase.mp hm).1⟩
    rw [hslice_eq, sum_modLaw_sub_prod M RL Sp (fun p hp => by
      have : p.1 ∉ P_L := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [Sp, this])]
    have hbij : ∏ p ∈ RL, ∑ l ∈ Sp p,
        (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
          (p.1 : ℝ) =
        ∏ q ∈ P_L, (if q ∈ S then activeProb M q else 1 - activeProb M q) := by
      refine Finset.prod_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, hPL_sub hq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) fun p hp => ?_
      have hpL : p.1 ∈ P_L := (Finset.mem_filter.mp hp).2
      have htot := sum_local_fiber M p
      have hp0 : (0 : ℝ) < (p.1 : ℝ) :=
        by exact_mod_cast (prime_of_mem_primesUpTo p.2).pos
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range p.1)
        (fun m => M.classify p.1 m = M.zero p.1)
      rw [Finset.card_range] at hadd
      have hadd_r : (((Finset.range p.1).filter
          (fun m => M.classify p.1 m = M.zero p.1)).card : ℝ) +
          (activeCard M p.1 : ℝ) = (p.1 : ℝ) := by exact_mod_cast hadd
      have hz : (((Finset.range p.1).filter
          (fun m => M.classify p.1 m = M.zero p.1)).card : ℝ) / (p.1 : ℝ) =
          1 - activeProb M p.1 := by simp only [activeProb]; field_simp; linarith
      dsimp only [Sp]; rw [if_pos hpL]
      by_cases hpS : p.1 ∈ S
      · rw [if_pos hpS, if_pos hpS]
        have her := Finset.add_sum_erase Finset.univ
          (fun l : M.Label p.1 => (((Finset.range p.1).filter
            (fun m => M.classify p.1 m = l)).card : ℝ) / (p.1 : ℝ))
          (Finset.mem_univ (M.zero p.1))
        linarith
      · rw [if_neg hpS, if_neg hpS, Finset.sum_singleton, hz]
    have hSPL : P_L = S ∪ (P_L \ S) := (Finset.union_sdiff_of_subset hS).symm
    rw [hbij]; conv_lhs => arg 1; rw [hSPL]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    exact congr_arg₂ _ (Finset.prod_congr rfl fun _ hq => if_pos hq)
      (Finset.prod_congr rfl fun _ hq => if_neg (Finset.mem_sdiff.mp hq).2)
  let rsum : ℝ := ∑ j ∈ Finset.range J,
    (∑ D ∈ (R ∩ B j).powersetCard (2 * m j + 1), ∏ p ∈ D, activeProb M p) /
      (∏ p ∈ R ∩ B j, (1 - activeProb M p))
  have hrsum_le : rsum ≤ err := Finset.sum_le_sum hbucket_ratio
  by_cases hsmall : rsum ≤ 1
  · have hsupp_prod : ∀ E ∈ R.powerset, bhLambda J B m E ≠ 0 →
        (∏ p ∈ E, (p : ℝ)) ≤ y ^ s := by
      intro E hE hne
      have hER : E ⊆ R := Finset.mem_powerset.mp hE
      have hpos : ∀ p ∈ E, (0 : ℝ) < (p : ℝ) := fun p hp =>
        by exact_mod_cast (prime_of_mem_primesUpTo
          (hPL_sub (Finset.sdiff_subset (hER hp)))).pos
      have hcovE : E = (Finset.range J).biUnion (fun j => E ∩ B j) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_inter]
        refine ⟨fun hp => ?_, fun ⟨_, _, hp, _⟩ => hp⟩
        rcases Finset.mem_biUnion.mp (hRsub (hER hp)) with ⟨j, hj, hpj⟩
        exact ⟨j, hj, hp, hpj⟩
      have hlogE : Real.log (∏ p ∈ E, (p : ℝ)) ≤ s * Real.log y := by
        rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
        calc ∑ p ∈ E, Real.log (p : ℝ)
            ≤ ∑ j ∈ Finset.range J, ∑ p ∈ E ∩ B j, Real.log (p : ℝ) := by
              conv_lhs => rw [hcovE]
              exact finset_sum_biUnion_le _ _ _ fun _ _ p hp =>
                Real.log_nonneg (by
                  exact_mod_cast (prime_of_mem_primesUpTo (hPL_sub
                    (Finset.sdiff_subset (hER (Finset.mem_inter.mp hp).1)))).one_lt.le)
          _ ≤ ∑ j ∈ Finset.range J,
                ((2 * m j + 1 : ℕ) : ℝ) * (γ ^ j * Real.log y) :=
              Finset.sum_le_sum fun j hj => by
                have hjJ : j < J := Finset.mem_range.mp hj
                calc ∑ p ∈ E ∩ B j, Real.log (p : ℝ)
                    ≤ ∑ _p ∈ E ∩ B j, (γ ^ j * Real.log y) :=
                      Finset.sum_le_sum fun p hp =>
                        hBlog j hjJ p (Finset.mem_inter.mp hp).2
                  _ = ((E ∩ B j).card : ℝ) * (γ ^ j * Real.log y) := by simp
                  _ ≤ ((2 * m j + 1 : ℕ) : ℝ) * (γ ^ j * Real.log y) :=
                      mul_le_mul_of_nonneg_right
                        (Nat.cast_le.mpr (bhLambda_support_card hne hjJ))
                        (mul_nonneg (pow_nonneg hγ0.le j) hly.le)
          _ = (∑ j ∈ Finset.range J, ((2 * m j + 1 : ℕ) : ℝ) * γ ^ j) * Real.log y := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
          _ ≤ s * Real.log y := mul_le_mul_of_nonneg_right hsupp hly.le
      rw [← Real.exp_log (finset_prod_pos E _ hpos),
        Real.rpow_def_of_pos (by linarith : 0 < y), mul_comm (Real.log y) s]
      exact Real.exp_le_exp.mpr hlogE
    let suppE : Finset (Finset ℕ) :=
      R.powerset.filter (fun E : Finset ℕ => (∏ p ∈ E, (p : ℝ)) ≤ y ^ s)
    have hatom : ∀ σ ∈ slice,
        max (M.modLaw σ - M.empLaw x σ) 0 ≤
          M.modLaw σ * rsum +
          ∑ E ∈ suppE,
            ((∏ p ∈ P_S ∪ S,
              (if hp : p ∈ primesUpTo y then
                (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
              else 1)) *
            (∏ p ∈ E, (activeCard M p : ℝ))) / (N : ℝ) := by
      intro σ hσ
      have hσS : P_L.filter
          (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S :=
        (Finset.mem_filter.mp hσ).2
      have hσR : ∀ p ∈ R, ∀ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ = M.zero p := by
        intro p hpR hpy
        by_contra hne
        exact (Finset.mem_sdiff.mp hpR).2
          (hσS ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpR).1, hpy, hne⟩)
      let baseSet : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
        ∀ p ∈ P_S ∪ S, ∀ hp : p ∈ primesUpTo y, M.classify p n = σ ⟨p, hp⟩)
      have hemp_ge : (∑ E ∈ R.powerset, bhLambda J B m E *
          (((baseSet.filter (fun n =>
            ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ))) ≤
          M.empLaw x σ := by
        have hcount_eq : (Finset.Icc 1 N).filter (fun n => M.profile n = σ) =
            baseSet.filter (fun n => ∀ p ∈ R, M.classify p n = M.zero p) := by
          ext n
          simp only [baseSet, Finset.mem_filter, and_assoc]
          refine and_congr_right fun _ => ?_
          rw [funext_iff]
          constructor
          · intro h
            refine ⟨fun p _ hp => h ⟨p, hp⟩, fun p hpR => ?_⟩
            have hpy := hPL_sub (Finset.sdiff_subset hpR)
            rw [← hσR p hpR hpy]; exact h ⟨p, hpy⟩
          · rintro ⟨h1, h2⟩ ⟨p, hpy⟩
            rcases Finset.mem_union.mp (hPS_PL_union.symm ▸ hpy) with hpS | hpL
            · exact h1 p (Finset.mem_union_left S hpS) hpy
            · by_cases hmemS : p ∈ S
              · exact h1 p (Finset.mem_union_right P_S hmemS) hpy
              · have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨hpL, hmemS⟩
                rw [hσR p hpR hpy]; exact h2 p hpR
        simp only [LocalSieveModel.empLaw, N, hcount_eq]
        simp_rw [← mul_div_assoc, ← finset_sum_div]
        refine div_le_div_of_nonneg_right ?_ hNr.le
        have hpt : ∑ E ∈ R.powerset, bhLambda J B m E *
            ((baseSet.filter (fun n =>
              ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) =
            ∑ n ∈ baseSet, ∑ E ∈ (R.filter (fun p =>
              M.classify p n ≠ M.zero p)).powerset, bhLambda J B m E := by
          have h1 : ∀ E ∈ R.powerset,
              bhLambda J B m E * ((baseSet.filter (fun n =>
                ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) =
              ∑ n ∈ baseSet, (if ∀ p ∈ E, M.classify p n ≠ M.zero p
                then bhLambda J B m E else 0) := fun _ _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_filter]; congr 1; ext E
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
          exact ⟨fun ⟨h1, h2⟩ p hp => ⟨h1 hp, h2 p hp⟩,
            fun h => ⟨fun p hp => (h hp).1, fun p hp => (h hp).2⟩⟩
        rw [hpt]
        have hrhs_card : ((baseSet.filter (fun n =>
            ∀ p ∈ R, M.classify p n = M.zero p)).card : ℝ) =
            ∑ n ∈ baseSet, (if R.filter (fun p => M.classify p n ≠ M.zero p) = ∅
              then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
          congr 1; ext n
          simp only [Finset.mem_filter, Finset.filter_eq_empty_iff, Classical.not_not]
        rw [hrhs_card]
        exact Finset.sum_le_sum fun _ _ =>
          bhLambda_pointwise_le J B hBdisj m _ ((Finset.filter_subset _ R).trans hRsub)
      let qBase : ℝ := ∏ p ∈ P_S ∪ S,
        (if hp : p ∈ primesUpTo y then
          (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ) /
            (p : ℝ)
        else 1)
      let cBase : ℝ := ∏ p ∈ P_S ∪ S,
        (if hp : p ∈ primesUpTo y then
          (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
        else 1)
      have hdisj_base_R : Disjoint (P_S ∪ S) R := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_union.mp hp1 with h1 | h2
        · exact Finset.disjoint_left.mp hPS_PL_disj h1 (Finset.sdiff_subset hp2)
        · exact (Finset.mem_sdiff.mp hp2).2 h2
      have hmod_factor : M.modLaw σ = qBase * ∏ p ∈ R, (1 - activeProb M p) := by
        have hun : (P_S ∪ S) ∪ R = primesUpTo y := by
          rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS, hPS_PL_union]
        have hrew : M.modLaw σ = ∏ p ∈ primesUpTo y,
            (if hp : p ∈ primesUpTo y then
              (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ) /
                (p : ℝ)
            else 1) :=
          Finset.prod_bij (fun (p : primesUpTo y) _ => p.1) (fun p _ => p.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by rw [dif_pos p.2])
        rw [hrew]
        conv_lhs => arg 1; rw [← hun]
        rw [Finset.prod_union hdisj_base_R]
        congr 1
        refine Finset.prod_congr rfl fun p hpR => ?_
        have hpy : p ∈ primesUpTo y := hPL_sub (Finset.sdiff_subset hpR)
        rw [dif_pos hpy, hσR p hpR hpy]
        have hp0 : (0 : ℝ) < (p : ℝ) :=
          by exact_mod_cast (prime_of_mem_primesUpTo hpy).pos
        have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range p)
          (fun m => M.classify p m = M.zero p)
        rw [Finset.card_range] at hadd
        have hadd_r : (((Finset.range p).filter
            (fun m => M.classify p m = M.zero p)).card : ℝ) +
            (activeCard M p : ℝ) = (p : ℝ) := by exact_mod_cast hadd
        simp only [activeProb]; field_simp; linarith
      have hcrtE : ∀ E ∈ R.powerset,
          |(((baseSet.filter (fun n =>
              ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ)) -
            qBase * (∏ p ∈ E, activeProb M p)| ≤
          (cBase * ∏ p ∈ E, (activeCard M p : ℝ)) / (N : ℝ) := by
        intro E hE
        have hER : E ⊆ R := Finset.mem_powerset.mp hE
        have hdE : Disjoint (P_S ∪ S) E := Finset.disjoint_of_subset_right hER hdisj_base_R
        let U := (P_S ∪ S) ∪ E
        have hUsub : U ⊆ primesUpTo y :=
          Finset.union_subset (Finset.union_subset hPS_sub (hS.trans hPL_sub))
            (hER.trans (Finset.sdiff_subset.trans hPL_sub))
        let Ω : ℕ → Finset ℕ := fun p =>
          if p ∈ E then (Finset.range p).filter (fun m => M.classify p m ≠ M.zero p)
          else if hp : p ∈ primesUpTo y then
            (Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)
          else ∅
        have hset_eq : baseSet.filter (fun n => ∀ p ∈ E, M.classify p n ≠ M.zero p) =
            (Finset.Icc 1 N).filter (fun n => ∀ p ∈ U, n % p ∈ Ω p) := by
          ext n; simp only [baseSet, U, Finset.mem_filter, and_assoc]
          refine and_congr_right fun _ => ?_
          constructor
          · rintro ⟨h1, h2⟩ p hpU
            have hpy := hUsub hpU
            have hlt : n % p < p := Nat.mod_lt n (prime_of_mem_primesUpTo hpy).pos
            rcases Finset.mem_union.mp hpU with hb | he
            · have hnE : p ∉ E := Finset.disjoint_left.mp hdE hb
              simp only [Ω, if_neg hnE, dif_pos hpy, Finset.mem_filter, Finset.mem_range]
              rw [← M.periodic p hpy n]; exact ⟨hlt, h1 p hb hpy⟩
            · simp only [Ω, if_pos he, Finset.mem_filter, Finset.mem_range]
              rw [← M.periodic p hpy n]; exact ⟨hlt, h2 p he⟩
          · intro h
            refine ⟨fun p hb hpy => ?_, fun p he => ?_⟩
            · have hm := h p (Finset.mem_union_left E hb)
              have hnE : p ∉ E := Finset.disjoint_left.mp hdE hb
              simp only [Ω, if_neg hnE, dif_pos hpy, Finset.mem_filter] at hm
              rw [M.periodic p hpy n]; exact hm.2
            · have hpy := hUsub (Finset.mem_union_right _ he)
              have hm := h p (Finset.mem_union_right _ he)
              simp only [Ω, if_pos he, Finset.mem_filter] at hm
              rw [M.periodic p hpy n]; exact hm.2
        have hqU : ∏ p ∈ U, ((Ω p).card : ℝ) / (p : ℝ) =
            qBase * ∏ p ∈ E, activeProb M p := by
          rw [Finset.prod_union hdE]
          refine congr_arg₂ _ (Finset.prod_congr rfl fun p hb => ?_)
            (Finset.prod_congr rfl fun p he => by simp [Ω, he, activeProb, activeCard])
          have hnE : p ∉ E := Finset.disjoint_left.mp hdE hb
          have hpy : p ∈ primesUpTo y := hUsub (Finset.mem_union_left E hb)
          simp [Ω, hnE, hpy]
        have hcU : ∏ p ∈ U, ((Ω p).card : ℝ) =
            cBase * ∏ p ∈ E, (activeCard M p : ℝ) := by
          rw [Finset.prod_union hdE]
          refine congr_arg₂ _ (Finset.prod_congr rfl fun p hb => ?_)
            (Finset.prod_congr rfl fun p he => by simp [Ω, he, activeCard])
          have hnE : p ∉ E := Finset.disjoint_left.mp hdE hb
          have hpy : p ∈ primesUpTo y := hUsub (Finset.mem_union_left E hb)
          simp [Ω, hnE, hpy]
        rw [hset_eq, ← hqU, ← hcU]
        exact crt_emp_approx hN1 U (fun p hp => prime_of_mem_primesUpTo (hUsub hp)) Ω
          (fun p _ => by dsimp only [Ω]; split_ifs <;> simp [Finset.filter_subset])
      have hsieve_main : qBase * (∑ E ∈ R.powerset, bhLambda J B m E *
            ∏ p ∈ E, activeProb M p) -
          ∑ E ∈ suppE, (cBase * ∏ p ∈ E, (activeCard M p : ℝ)) / (N : ℝ) ≤
          M.empLaw x σ := by
        rw [Finset.mul_sum]
        have hdiff : ∑ E ∈ R.powerset,
              qBase * (bhLambda J B m E * ∏ p ∈ E, activeProb M p) -
            ∑ E ∈ R.powerset, bhLambda J B m E *
              (((baseSet.filter (fun n =>
                ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ)) ≤
            ∑ E ∈ suppE, (cBase * ∏ p ∈ E, (activeCard M p : ℝ)) / (N : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ E ∈ R.powerset,
                (qBase * (bhLambda J B m E * ∏ p ∈ E, activeProb M p) -
                  bhLambda J B m E * (((baseSet.filter (fun n =>
                    ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ)))
              = ∑ E ∈ suppE,
                bhLambda J B m E * (qBase * (∏ p ∈ E, activeProb M p) -
                  (((baseSet.filter (fun n =>
                    ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ))) := by
                have hbody : ∀ E ∈ R.powerset,
                    qBase * (bhLambda J B m E * ∏ p ∈ E, activeProb M p) -
                      bhLambda J B m E * (((baseSet.filter (fun n =>
                        ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ)) =
                    bhLambda J B m E * (qBase * (∏ p ∈ E, activeProb M p) -
                      (((baseSet.filter (fun n =>
                        ∀ p ∈ E, M.classify p n ≠ M.zero p)).card : ℝ) / (N : ℝ))) :=
                  fun _ _ => by ring
                rw [Finset.sum_congr rfl hbody]
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun E hE hnot => ?_
                have h0 : bhLambda J B m E = 0 := by
                  by_contra hne
                  exact hnot (Finset.mem_filter.mpr ⟨hE, hsupp_prod E hE hne⟩)
                simp [h0]
            _ ≤ ∑ E ∈ suppE, (cBase * ∏ p ∈ E, (activeCard M p : ℝ)) / (N : ℝ) :=
                Finset.sum_le_sum fun E hE => by
                  have hER := (Finset.mem_filter.mp hE).1
                  refine (le_abs_self _).trans ?_
                  rw [abs_mul, abs_sub_comm]
                  exact (mul_le_mul (bhLambda_abs_le_one J B m E) (hcrtE E hER)
                    (abs_nonneg _) (by norm_num)).trans (one_mul _).le
        linarith
      have hbh := bhLambda_expectation_ge J B hBdisj m R hRsub (activeProb M) hgR hsmall
      have hqBase_nn : 0 ≤ qBase := finset_prod_nonneg _ _ fun _ _ => by
        split_ifs <;> positivity
      have hmain_ge : M.modLaw σ * (1 - rsum) ≤
          qBase * (∑ E ∈ R.powerset, bhLambda J B m E * ∏ p ∈ E, activeProb M p) := by
        rw [hmod_factor, mul_assoc]; exact mul_le_mul_of_nonneg_left hbh hqBase_nn
      have hrsum_nn : 0 ≤ rsum := Finset.sum_nonneg fun _ _ =>
        div_nonneg (Finset.sum_nonneg fun _ hD => finset_prod_nonneg _ _ fun p hp =>
          (hgR p (Finset.inter_subset_left ((Finset.mem_powersetCard.mp hD).1 hp))).1)
          (finset_prod_nonneg _ _ fun p hp => by
            have := (hgR p (Finset.inter_subset_left hp)).2; linarith)
      have hrem_atom_nn : 0 ≤ ∑ E ∈ suppE,
          (cBase * ∏ p ∈ E, (activeCard M p : ℝ)) / (N : ℝ) :=
        Finset.sum_nonneg fun _ _ => div_nonneg
          (mul_nonneg (finset_prod_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
            (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)) hNr.le
      exact max_le (by linarith)
        (add_nonneg (mul_nonneg (modLaw_nonneg M σ) hrsum_nn) hrem_atom_nn)
    have hsum_cBase : ∑ σ ∈ slice,
        (∏ p ∈ P_S ∪ S,
          (if hp : p ∈ primesUpTo y then
            (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
          else 1)) =
        (∏ p ∈ P_S, (p : ℝ)) * (∏ p ∈ S, (activeCard M p : ℝ)) := by
      let T0 : ∀ p : primesUpTo y, Finset (M.Label p.1) := fun p =>
        if p.1 ∈ P_S then Finset.univ
        else if p.1 ∈ S then Finset.univ.erase (M.zero p.1)
        else {M.zero p.1}
      have hslice_pi : slice = Fintype.piFinset T0 := by
        ext σ
        simp only [slice, T0, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset]
        constructor
        · intro h p
          by_cases hpPS : p.1 ∈ P_S
          · rw [if_pos hpPS]; exact Finset.mem_univ _
          · rw [if_neg hpPS]
            have hpPL : p.1 ∈ P_L :=
              (Finset.mem_union.mp (hPS_PL_union.symm ▸ p.2)).resolve_left hpPS
            by_cases hpS : p.1 ∈ S
            · rw [if_pos hpS]
              rcases (Finset.mem_filter.mp (h ▸ hpS)).2 with ⟨_, hne⟩
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            · rw [if_neg hpS, Finset.mem_singleton]
              by_contra hne; exact hpS (h ▸ Finset.mem_filter.mpr ⟨hpPL, p.2, hne⟩)
        · intro h
          ext q; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqL, hqy, hne⟩
            have hqPS : q ∉ P_S := fun h1 => Finset.disjoint_left.mp hPS_PL_disj h1 hqL
            have hm := h ⟨q, hqy⟩; rw [if_neg hqPS] at hm
            by_cases hqS : q ∈ S
            · exact hqS
            · rw [if_neg hqS, Finset.mem_singleton] at hm; exact False.elim (hne hm)
          · intro hqS
            have hqL : q ∈ P_L := hS hqS
            have hqy : q ∈ primesUpTo y := hPL_sub hqL
            have hqPS : q ∉ P_S := fun h1 => Finset.disjoint_left.mp hPS_PL_disj h1 hqL
            have hm := h ⟨q, hqy⟩; rw [if_neg hqPS, if_pos hqS] at hm
            exact ⟨hqL, hqy, (Finset.mem_erase.mp hm).1⟩
      let locF : ∀ p : primesUpTo y, M.Label p.1 → ℝ := fun p l =>
        if p.1 ∈ P_S ∪ S then
          (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ)
        else 1
      have hterm_eq : ∀ σ ∈ slice,
          (∏ p ∈ P_S ∪ S,
            (if hp : p ∈ primesUpTo y then
              (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
            else 1)) =
          ∏ p : primesUpTo y, locF p (σ p) := fun _ _ => by
        simp only [locF, ← Finset.prod_filter]
        symm
        exact Finset.prod_bij (fun p _ => p.1)
          (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, Finset.union_subset hPS_sub (hS.trans hPL_sub) hq⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          (fun p _ => by simp [p.2])
      rw [Finset.sum_congr rfl hterm_eq, hslice_pi, ← Finset.prod_univ_sum]
      have hdisj_PS_S : Disjoint P_S S := Finset.disjoint_of_subset_right hS hPS_PL_disj
      have hrhs_un : (∏ p ∈ P_S, (p : ℝ)) * (∏ p ∈ S, (activeCard M p : ℝ)) =
          ∏ p ∈ P_S ∪ S,
            (if p ∈ P_S then (p : ℝ) else (activeCard M p : ℝ)) := by
        rw [Finset.prod_union hdisj_PS_S]
        exact congr_arg₂ _ (Finset.prod_congr rfl fun p hp => (if_pos hp).symm)
          (Finset.prod_congr rfl fun p hp =>
            (if_neg (fun h => Finset.disjoint_left.mp hdisj_PS_S h hp)).symm)
      rw [hrhs_un]
      have hfactor : ∀ p : primesUpTo y,
          ∑ l ∈ T0 p, locF p l =
            if p.1 ∈ P_S then (p.1 : ℝ)
            else if p.1 ∈ S then (activeCard M p.1 : ℝ)
            else 1 := fun p => by
        have hp0 : (0 : ℝ) < (p.1 : ℝ) :=
          by exact_mod_cast (prime_of_mem_primesUpTo p.2).pos
        by_cases hpPS : p.1 ∈ P_S
        · have hun : p.1 ∈ P_S ∪ S := Finset.mem_union_left S hpPS
          simp only [T0, locF, if_pos hpPS, if_pos hun]
          have h := sum_local_fiber M p
          rwa [← finset_sum_div, div_eq_one_iff_eq hp0.ne'] at h
        · by_cases hpS : p.1 ∈ S
          · have hun : p.1 ∈ P_S ∪ S := Finset.mem_union_right P_S hpS
            simp only [T0, locF, if_neg hpPS, if_pos hpS, if_pos hun]
            have h := sum_local_fiber M p
            rw [← finset_sum_div, div_eq_one_iff_eq hp0.ne'] at h
            have her := Finset.add_sum_erase Finset.univ
              (fun l : M.Label p.1 => (((Finset.range p.1).filter
                (fun m => M.classify p.1 m = l)).card : ℝ))
              (Finset.mem_univ (M.zero p.1))
            have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range p.1)
              (fun m => M.classify p.1 m = M.zero p.1)
            rw [Finset.card_range] at hadd
            have hadd_r : (((Finset.range p.1).filter
                (fun m => M.classify p.1 m = M.zero p.1)).card : ℝ) +
                (activeCard M p.1 : ℝ) = (p.1 : ℝ) := by exact_mod_cast hadd
            linarith
          · have hnun : p.1 ∉ P_S ∪ S := fun h => (Finset.mem_union.mp h).elim hpPS hpS
            simp [T0, locF, hpPS, hpS]
      rw [Finset.prod_congr rfl fun p _ => hfactor p]
      have hpr_sub : ∏ p : primesUpTo y,
          (if p.1 ∈ P_S then (p.1 : ℝ)
           else if p.1 ∈ S then (activeCard M p.1 : ℝ) else 1) =
          ∏ p ∈ Finset.univ.filter (fun p : primesUpTo y => p.1 ∈ P_S ∪ S),
            (if p.1 ∈ P_S then (p.1 : ℝ) else (activeCard M p.1 : ℝ)) := by
        symm
        refine (Finset.prod_congr rfl fun p hp => ?_).trans
          (Finset.prod_subset (Finset.filter_subset _ Finset.univ) fun p _ hnot => ?_)
        · have hun := (Finset.mem_filter.mp hp).2
          by_cases h1 : p.1 ∈ P_S
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1, if_pos ((Finset.mem_union.mp hun).resolve_left h1)]
        · have hnun : p.1 ∉ P_S ∪ S := fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_neg (fun h => hnun (Finset.mem_union_left S h)),
            if_neg (fun h => hnun (Finset.mem_union_right P_S h))]
      -- Simplify the inner if on filter:
      have hpr_sub' : ∏ p : primesUpTo y,
          (if p.1 ∈ P_S then (p.1 : ℝ)
           else if p.1 ∈ S then (activeCard M p.1 : ℝ) else 1) =
          ∏ p ∈ Finset.univ.filter (fun p : primesUpTo y => p.1 ∈ P_S ∪ S),
            (if p.1 ∈ P_S then (p.1 : ℝ)
             else if p.1 ∈ S then (activeCard M p.1 : ℝ) else 1) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ Finset.univ) fun p _ hnot => ?_
        have hnun : p.1 ∉ P_S ∪ S := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [show p.1 ∉ P_S from fun h => hnun (Finset.mem_union_left S h),
          show p.1 ∉ S from fun h => hnun (Finset.mem_union_right P_S h)]
      clear hpr_sub
      rw [hpr_sub']
      refine Finset.prod_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, Finset.union_subset hPS_sub (hS.trans hPL_sub) hq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) fun p hp => ?_
      have hun := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.1 ∈ P_S
      · rw [if_pos h1, if_pos h1]
      · have h2 : p.1 ∈ S := (Finset.mem_union.mp hun).resolve_left h1
        rw [if_neg h1, if_neg h1, if_pos h2]
    have hsum_rem : ∑ σ ∈ slice, ∑ E ∈ suppE,
        ((∏ p ∈ P_S ∪ S,
          (if hp : p ∈ primesUpTo y then
            (((Finset.range p).filter (fun m => M.classify p m = σ ⟨p, hp⟩)).card : ℝ)
          else 1)) * (∏ p ∈ E, (activeCard M p : ℝ))) / (N : ℝ) = rem := by
      rw [Finset.sum_comm]
      simp only [rem, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hER : E ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hdSE : Disjoint S E := Finset.disjoint_of_subset_right hER Finset.disjoint_sdiff
      rw [← finset_sum_div, ← Finset.sum_mul, hsum_cBase, Finset.prod_union hdSE]
      ring
    have hqS_nn : 0 ≤ qS := by
      rw [← hsum_slice]; exact Finset.sum_nonneg fun σ _ => modLaw_nonneg M σ
    calc ∑ σ ∈ slice, max (M.modLaw σ - M.empLaw x σ) 0
        ≤ qS * rsum + rem := by
          refine (Finset.sum_le_sum hatom).trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_slice, hsum_rem]
      _ ≤ qS * err + rem :=
          add_le_add (mul_le_mul_of_nonneg_left hrsum_le hqS_nn) le_rfl
  · have herr1 : 1 ≤ err := (le_of_not_ge hsmall).trans hrsum_le
    have hqS_nn : 0 ≤ qS := by
      rw [← hsum_slice]; exact Finset.sum_nonneg fun σ _ => modLaw_nonneg M σ
    calc ∑ σ ∈ slice, max (M.modLaw σ - M.empLaw x σ) 0
        ≤ ∑ σ ∈ slice, M.modLaw σ := Finset.sum_le_sum fun σ _ =>
            max_le (by linarith [empLaw_nonneg M x σ]) (modLaw_nonneg M σ)
      _ = qS * 1 := by rw [hsum_slice, mul_one]
      _ ≤ qS * err + rem :=
          (mul_le_mul_of_nonneg_left herr1 hqS_nn).trans (le_add_of_nonneg_right hrem_nn)

/-- Combinatorial grouping by `F = S ∪ E` in the smooth-divisor sieve remainder. -/
private lemma smooth_remainder_group {y DS D : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) :
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    ∑ S ∈ P_L.powerset,
      ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) ≤
      ∑ F ∈ P_L.powerset.filter (fun F : Finset ℕ => DS * (∏ p ∈ F, (p : ℝ)) ≤ D),
        ((2 * (κ : ℝ)) ^ F.card) := by
  intro P_L
  let smoothF : Finset (Finset ℕ) :=
    P_L.powerset.filter (fun F : Finset ℕ => DS * (∏ p ∈ F, (p : ℝ)) ≤ D)
  have heq : ∑ S ∈ P_L.powerset,
      ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) =
      ∑ F ∈ smoothF, ∑ _S ∈ F.powerset, (∏ p ∈ F, (activeCard M p : ℝ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, E⟩ hx
      simp only [smoothF, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_powerset] at hx ⊢
      exact ⟨⟨Finset.union_subset hx.1 (hx.2.1.trans Finset.sdiff_subset), hx.2.2⟩,
        Finset.subset_union_left⟩
    · rintro ⟨S₁, E₁⟩ hx₁ ⟨S₂, E₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
        Sigma.mk.injEq] at hx₁ hx₂ heq
      have hS : S₁ = S₂ := eq_of_heq heq.2
      subst hS
      have hd1 : Disjoint S₁ E₁ :=
        Finset.disjoint_of_subset_right hx₁.2.1 Finset.disjoint_sdiff
      have hd2 : Disjoint S₁ E₂ :=
        Finset.disjoint_of_subset_right hx₂.2.1 Finset.disjoint_sdiff
      have hE : E₁ = E₂ := by
        have := congr_arg (fun U : Finset ℕ => U \ S₁) heq.1
        simpa [Finset.union_sdiff_cancel_left hd1,
          Finset.union_sdiff_cancel_left hd2] using this
      simp [hE]
    · rintro ⟨F, S⟩ hy
      simp only [smoothF, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_powerset] at hy ⊢
      have hun : S ∪ (F \ S) = F := Finset.union_sdiff_of_subset hy.2
      exact ⟨⟨S, F \ S⟩, ⟨hy.2.trans hy.1.1,
        ⟨Finset.sdiff_subset_sdiff hy.1.1 (Finset.Subset.refl _),
          by rw [hun]; exact hy.1.2⟩⟩, by simp [hun]⟩
    · rintro ⟨_, _⟩ _; rfl
  rw [heq]
  refine Finset.sum_le_sum fun F hF => ?_
  have hFL : F ⊆ primesUpTo y :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1).trans (Finset.filter_subset _ _)
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast; rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∏ p ∈ F, (activeCard M p : ℝ)
      ≤ ∏ _p ∈ F, (κ : ℝ) := finset_prod_le _ _ _ (fun _ _ => Nat.cast_nonneg _)
          fun p hp => Nat.cast_le.mpr (M.active_card_le p (hFL hp))
    _ = (κ : ℝ) ^ F.card := by simp

private lemma powerset_prod_one_add (P : Finset ℕ) (f : ℕ → ℝ) :
    ∑ F ∈ P.powerset, ∏ p ∈ F, f p = ∏ p ∈ P, (1 + f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hpins := Finset.powerset_insert P q
    have hpd : Disjoint P.powerset (P.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩
      exact hq (Finset.mem_powerset.mp h1 (Finset.mem_insert_self q T))
    have hpi : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
        insert q S₁ = insert q S₂ → S₁ = S₂ := by
      intro S₁ h1 S₂ h2 heq
      have a1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp h1 h)
      have a2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp h2 h)
      have := congr_arg (fun U : Finset ℕ => U.erase q) heq
      simpa [Finset.erase_insert a1, Finset.erase_insert a2] using this
    rw [hpins, Finset.sum_union hpd, Finset.sum_image hpi, Finset.prod_insert hq]
    have him : ∑ S ∈ P.powerset, ∏ p ∈ insert q S, f p =
        f q * ∑ S ∈ P.powerset, ∏ p ∈ S, f p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS =>
        Finset.prod_insert (fun h => hq (Finset.mem_powerset.mp hS h))
    rw [him, ih]; ring

/-- Smooth-divisor Rankin remainder upper bound. -/
private lemma smooth_remainder_le {y x D lam : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hy : 2 ≤ y) (hyx : y ≤ x) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (ht : 1 ≤ lam * Real.log y) (hD : 1 ≤ D) :
    let P_S : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let DS : ℝ := ∏ p ∈ P_S, (p : ℝ)
    (DS / (⌊x⌋₊ : ℝ)) *
      (∑ S ∈ P_L.powerset,
        ∑ E ∈ (P_L \ S).powerset.filter
            (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
          (∏ p ∈ S ∪ E, (activeCard M p : ℝ))) ≤
    (2 / x) * D ^ (1 - lam) *
      Real.exp ((111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
        520 * (κ : ℝ) * y ^ lam / (lam * Real.log y)) := by
  intro P_S P_L DS
  have hx2 : 2 ≤ x := le_trans hy hyx
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; exact hx2)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hinvN : 1 / (N : ℝ) ≤ 2 / x := by
    rw [div_le_div_iff₀ hNr (by linarith)]
    have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hDS_pos : 0 < DS := finset_prod_pos _ _ fun p hp =>
    by exact_mod_cast (prime_of_mem_primesUpTo (Finset.mem_filter.mp hp).1).pos
  have hDS_ge1 : 1 ≤ DS := by
    calc (1 : ℝ) = ∏ _p ∈ P_S, (1 : ℝ) := by simp
      _ ≤ DS := finset_prod_le _ _ _ (fun _ _ => by norm_num) fun p hp =>
          by exact_mod_cast (prime_of_mem_primesUpTo (Finset.mem_filter.mp hp).1).one_lt.le
  have hDS_exp : DS ≤ Real.exp (3 * (κ : ℝ)) := by
    have hsub : P_S ⊆ natPrimesLe (2 * κ) := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hpr := prime_of_mem_primesUpTo hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp'.2⟩, hpr⟩
    have h1 : (∏ p ∈ P_S, p) ≤ 4 ^ (2 * κ) :=
      (Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)).trans
        (prod_natPrimesLe_le_four_pow (2 * κ))
    have h3 : DS ≤ (16 : ℝ) ^ κ := by
      have hc : ((∏ p ∈ P_S, p : ℕ) : ℝ) ≤ ((4 ^ (2 * κ) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h16 : (4 : ℝ) ^ (2 * κ) = (16 : ℝ) ^ κ := by rw [pow_mul]; norm_num
      exact (by simpa [DS] using hc : DS ≤ (4 : ℝ) ^ (2 * κ)).trans h16.le
    have he3 : (16 : ℝ) ≤ Real.exp 3 := by
      have he := exp_one_ge
      have h3e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    calc DS ≤ (Real.exp 3) ^ κ := h3.trans (pow_le_pow_left₀ (by norm_num) he3 κ)
      _ = Real.exp (3 * (κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  let smoothF : Finset (Finset ℕ) :=
    P_L.powerset.filter (fun F : Finset ℕ => DS * (∏ p ∈ F, (p : ℝ)) ≤ D)
  have hgroup := smooth_remainder_group (DS := DS) (D := D) M
  have hrankin : DS * (∑ F ∈ smoothF, (2 * (κ : ℝ)) ^ F.card) ≤
      D ^ (1 - lam) * Real.exp (3 * (κ : ℝ)) *
        ∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) := by
    have hDpos : 0 < D := by linarith
    calc DS * (∑ F ∈ smoothF, (2 * (κ : ℝ)) ^ F.card)
        = DS ^ lam * ∑ F ∈ smoothF, (DS ^ (1 - lam) * (2 * (κ : ℝ)) ^ F.card) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← Real.rpow_add hDS_pos]; simp
      _ ≤ DS ^ lam * ∑ F ∈ smoothF,
            (D ^ (1 - lam) * ∏ p ∈ F, (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F hF => ?_)
            (by positivity)
          have hF' := Finset.mem_filter.mp hF
          have hFL : F ⊆ primesUpTo y :=
            (Finset.mem_powerset.mp hF'.1).trans (Finset.filter_subset _ _)
          have hprodF_pos : 0 < ∏ p ∈ F, (p : ℝ) := finset_prod_pos _ _ fun p hp =>
            by exact_mod_cast (prime_of_mem_primesUpTo (hFL hp)).pos
          have hrp : (DS * ∏ p ∈ F, (p : ℝ)) ^ (1 - lam) ≤ D ^ (1 - lam) :=
            Real.rpow_le_rpow (by positivity) hF'.2 (by linarith)
          rw [Real.mul_rpow hDS_pos.le hprodF_pos.le] at hrp
          have hmul : DS ^ (1 - lam) ≤ D ^ (1 - lam) * (∏ p ∈ F, (p : ℝ)) ^ (lam - 1) := by
            have := mul_le_mul_of_nonneg_right hrp
              (Real.rpow_pos_of_pos hprodF_pos (lam - 1)).le
            rwa [mul_assoc, ← Real.rpow_add hprodF_pos,
              show (1 - lam) + (lam - 1) = 0 by ring, Real.rpow_zero, mul_one] at this
          have hrewrite : ∏ p ∈ F, (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) =
              (2 * (κ : ℝ)) ^ F.card * (∏ p ∈ F, (p : ℝ)) ^ (lam - 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const,
              finset_prod_rpow F (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p)]
          rw [hrewrite]
          have := mul_le_mul_of_nonneg_right hmul
            (show 0 ≤ (2 * (κ : ℝ)) ^ F.card by positivity)
          linarith
      _ = D ^ (1 - lam) * DS ^ lam *
            ∑ F ∈ smoothF, ∏ p ∈ F, (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ D ^ (1 - lam) * Real.exp (3 * (κ : ℝ)) *
            ∑ F ∈ P_L.powerset, ∏ p ∈ F, (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_self_of_one_le hDS_ge1 hlam1).trans hDS_exp) (by positivity))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => finset_prod_nonneg _ _ fun _ _ => by positivity)
            (Finset.sum_nonneg fun _ _ =>
              finset_prod_nonneg _ _ fun _ _ => by positivity)
            (by positivity)
      _ = D ^ (1 - lam) * Real.exp (3 * (κ : ℝ)) *
            ∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) := by rw [powerset_prod_one_add]
  have hprod_le : Real.exp (3 * (κ : ℝ)) *
      (∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1))) ≤
      Real.exp ((111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
        520 * (κ : ℝ) * y ^ lam / (lam * Real.log y)) := by
    have h1 : ∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) ≤
        Real.exp (2 * (κ : ℝ) * ∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1)) := by
      have hterm_nn : ∀ p : ℕ, 0 ≤ 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1) := fun p =>
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg κ))
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      calc ∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1))
          ≤ ∏ p ∈ P_L, Real.exp (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) :=
            finset_prod_le _ _ _ (fun p _ => add_nonneg zero_le_one (hterm_nn p)) fun p _ => by
              have := Real.add_one_le_exp (2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)); linarith
        _ = Real.exp (∑ p ∈ P_L, 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (2 * (κ : ℝ) * ∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1)) := by
            rw [Finset.mul_sum]
            exact Real.exp_le_exp.mpr
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun p _ _ => hterm_nn p)
    have h2 := mul_le_mul_of_nonneg_left (sum_prime_rpow_sub_one_le hy hlam0 hlam1 ht)
      (show 0 ≤ 2 * (κ : ℝ) by positivity)
    have hstep1 : Real.exp (3 * (κ : ℝ)) *
          (∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1))) ≤
        Real.exp (3 * (κ : ℝ) +
          2 * (κ : ℝ) * ∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1)) := by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hstep2 : 3 * (κ : ℝ) +
          2 * (κ : ℝ) * (∑ p ∈ primesUpTo y, (p : ℝ) ^ (lam - 1)) ≤
        (111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
          520 * (κ : ℝ) * y ^ lam / (lam * Real.log y) := by
      exact (add_le_add le_rfl h2).trans (le_of_eq (by ring))
    exact hstep1.trans (Real.exp_le_exp.mpr hstep2)
  have h2x_nn : 0 ≤ 2 / x := div_nonneg (by norm_num) (by linarith)
  have hD_nn : 0 ≤ D ^ (1 - lam) := Real.rpow_nonneg (by linarith) _
  have hstepA : (DS / (N : ℝ)) * (∑ S ∈ P_L.powerset,
        ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
          (∏ p ∈ S ∪ E, (activeCard M p : ℝ))) ≤
      (2 / x) * (DS * ∑ F ∈ smoothF, (2 * (κ : ℝ)) ^ F.card) := by
    rw [div_eq_mul_one_div, mul_comm DS, mul_assoc]
    refine mul_le_mul hinvN (mul_le_mul_of_nonneg_left hgroup hDS_pos.le)
      (mul_nonneg hDS_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)) h2x_nn
  have hstepB : (2 / x) * (DS * ∑ F ∈ smoothF, (2 * (κ : ℝ)) ^ F.card) ≤
      (2 / x) * D ^ (1 - lam) * (Real.exp (3 * (κ : ℝ)) *
        ∏ p ∈ P_L, (1 + 2 * (κ : ℝ) * (p : ℝ) ^ (lam - 1))) :=
    (mul_le_mul_of_nonneg_left hrankin h2x_nn).trans (le_of_eq (by ring))
  exact hstepA.trans (hstepB.trans
    (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg h2x_nn hD_nn)))

/-- Two-regime evaluation of the smooth-remainder Rankin bound at `D = x^(1 - beta)`. -/
private lemma smooth_remainder_split {y x beta rho : ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (hy : 2 ≤ y) (hyx : y ≤ x) (hbeta0 : 0 < beta) (hbeta1 : beta ≤ (2 / 5 : ℝ))
    (hrho0 : 0 < rho) (hrho1 : rho ≤ (1 / 2 : ℝ)) (hly_ge : 3 ≤ Real.log y)
    (huκ_ge : (12000 : ℝ) ≤ Real.log x / ((κ : ℝ) * Real.log y))
    (huκ_beta : 6 / beta ≤ Real.log x / ((κ : ℝ) * Real.log y))
    (hr2_cond : 1 / (Real.log x / ((κ : ℝ) * Real.log y) * Real.log y) +
      43 / (Real.log x / ((κ : ℝ) * Real.log y)) + 2 / (Real.log y) ^ 2 ≤ rho) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ lam * Real.log y ∧
      (2 / x) * (x ^ (1 - beta)) ^ (1 - lam) *
        Real.exp ((111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
          520 * (κ : ℝ) * y ^ lam / (lam * Real.log y)) ≤
      2 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
          (-(1 - beta) * (Real.log x / Real.log y)) +
        x ^ (-1 + 2 * rho) := by
  have hly : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hκr : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hκ_ge1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  have hlx_eq : Real.log x = u * Real.log y := by simp only [u]; field_simp
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hlly : max 0 (Real.log (Real.log y)) ≤ Real.log y :=
    max_le hly.le ((Real.log_le_sub_one_of_pos hly).trans (by linarith))
  set v := uκ / 520
  have hv_ge : (23 : ℝ) ≤ v := by simp only [v]; linarith
  have hlogv : 1 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_one_lt.le.trans (by linarith)
  set lam0 := Real.log v / Real.log y
  by_cases hcase : lam0 ≤ 1 - rho
  · refine ⟨lam0, div_pos (by linarith) hly, by linarith, ?_, ?_⟩
    · simp only [lam0]; rw [div_mul_cancel₀ _ hly.ne']; exact hlogv
    · have hylam : y ^ lam0 = v := by
        rw [Real.rpow_def_of_pos hy0,
          show Real.log y * lam0 = Real.log v from mul_div_cancel₀ _ hly.ne',
          Real.exp_log (by linarith)]
      have hlamly : lam0 * Real.log y = Real.log v := div_mul_cancel₀ _ hly.ne'
      have hlhs_eq : (2 / x) * (x ^ (1 - beta)) ^ (1 - lam0) *
          Real.exp ((111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
            520 * (κ : ℝ) * y ^ lam0 / (lam0 * Real.log y)) =
          2 * Real.exp (-(1 - beta) * u * Real.log v - beta * u * Real.log y +
            (111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
            520 * (κ : ℝ) * v / Real.log v) := by
        rw [hylam, hlamly, ← Real.rpow_mul hx0.le, div_eq_mul_inv,
          show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
          mul_assoc (2 : ℝ), ← Real.rpow_add hx0, mul_assoc (2 : ℝ),
          Real.rpow_def_of_pos hx0, ← Real.exp_add]
        congr 2; rw [hlx_eq]; simp only [lam0]; field_simp; ring
      rw [hlhs_eq]
      have h1 : 6 * max 0 (Real.log (Real.log y)) * (κ : ℝ) ≤ beta * u * Real.log y := by
        have hbu : 6 ≤ beta * uκ := (div_le_iff₀' hbeta0).mp huκ_beta
        calc 6 * max 0 (Real.log (Real.log y)) * (κ : ℝ)
            ≤ 6 * Real.log y * (κ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlly (by norm_num)) hκr.le
          _ ≤ (beta * uκ) * Real.log y * (κ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbu hly.le) hκr.le
          _ = beta * u * Real.log y := by rw [hu_eq]; ring
      have h2 : 520 * (κ : ℝ) * v / Real.log v ≤ u := by
        have h520 : 520 * (κ : ℝ) * v = u := by simp only [v]; rw [hu_eq]; ring
        rw [h520]; exact div_le_self hu_pos.le hlogv
      have h3 : 111 * (κ : ℝ) + u ≤ 3 * (1 - beta) * u := by
        have : 111 * (κ : ℝ) ≤ (1 / 5 : ℝ) * u := by rw [hu_eq]; nlinarith
        nlinarith
      have hlog_cmp : Real.log (uκ / 11000) ≤ Real.log v - 3 := by
        rw [show Real.log v - 3 = Real.log (v / Real.exp 3) by
          rw [Real.log_div (by linarith) (Real.exp_pos 3).ne', Real.log_exp]]
        have he3 : Real.exp 3 ≤ (11 / 4 : ℝ) ^ 3 := by
          rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt.le 3
        refine Real.log_le_log (by positivity) ?_
        simp only [v, div_div]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
      have hexp_le : Real.exp (-(1 - beta) * u * Real.log v - beta * u * Real.log y +
          (111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
          520 * (κ : ℝ) * v / Real.log v) ≤
          (uκ / 11000) ^ (-(1 - beta) * u) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.mpr ?_
        have hm := mul_le_mul_of_nonpos_right hlog_cmp (show -(1 - beta) * u ≤ 0 by nlinarith)
        linarith
      have hterm1 : uκ / 11000 = Real.log x / ((κ : ℝ) * Real.log y * 11000) := by
        simp only [uκ, div_div]
      rw [← hterm1]
      linarith [show (0 : ℝ) ≤ x ^ (-1 + 2 * rho) by positivity]
  · set lam := 1 - rho
    have hlam0 : (1 / 2 : ℝ) ≤ lam := by linarith
    refine ⟨lam, by linarith, by linarith, by nlinarith, ?_⟩
    have hylam_lt : 520 * y ^ lam ≤ uκ := by
      have hmul : lam * Real.log y < Real.log v := (lt_div_iff₀ hly).mp (lt_of_not_ge hcase)
      have : y ^ lam ≤ v := by
        rw [Real.rpow_def_of_pos hy0, mul_comm (Real.log y) lam,
          ← Real.exp_log (show 0 < v by linarith)]
        exact Real.exp_le_exp.mpr hmul.le
      simp only [v] at this; linarith
    have hl2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlhs_le : (2 / x) * (x ^ (1 - beta)) ^ (1 - lam) *
        Real.exp ((111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) +
          520 * (κ : ℝ) * y ^ lam / (lam * Real.log y)) ≤
        x ^ (-1 + 2 * rho) := by
      have h2exp : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      rw [← Real.rpow_mul hx0.le, div_eq_mul_inv,
        show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        mul_assoc (2 : ℝ), ← Real.rpow_add hx0, mul_assoc (2 : ℝ),
        Real.rpow_def_of_pos hx0, ← Real.exp_add, h2exp, ← Real.exp_add,
        Real.rpow_def_of_pos hx0]
      refine Real.exp_le_exp.mpr ?_
      rw [show 1 - lam = rho by simp only [lam]; ring, hlx_eq]
      have ha1 : (111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ) ≤
          (43 / uκ) * (u * Real.log y) := by
        calc (111 + 6 * max 0 (Real.log (Real.log y))) * (κ : ℝ)
            ≤ (43 * Real.log y) * (κ : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hκr.le
          _ = (43 / uκ) * (u * Real.log y) := by
              have hne : uκ ≠ 0 := by linarith
              rw [hu_eq, div_mul_eq_mul_div, eq_div_iff hne]; ring
      have ha2 : 520 * (κ : ℝ) * y ^ lam / (lam * Real.log y) ≤
          (2 / (Real.log y) ^ 2) * (u * Real.log y) := by
        calc 520 * (κ : ℝ) * y ^ lam / (lam * Real.log y)
            ≤ ((κ : ℝ) * uκ) / ((1 / 2 : ℝ) * Real.log y) :=
              div_le_div₀ (by positivity)
                (by have := mul_le_mul_of_nonneg_left hylam_lt hκr.le; linarith)
                (by positivity) (mul_le_mul_of_nonneg_right hlam0 hly.le)
          _ = (2 / (Real.log y) ^ 2) * (u * Real.log y) := by rw [hu_eq]; field_simp
      have ha0 : Real.log 2 ≤ (1 / (uκ * Real.log y)) * (u * Real.log y) := by
        calc Real.log 2 ≤ (κ : ℝ) := hl2.trans hκ_ge1
          _ = (1 / (uκ * Real.log y)) * (u * Real.log y) := by
              have hne : uκ ≠ 0 := by linarith
              rw [hu_eq, one_div_mul_eq_div, eq_div_iff (mul_ne_zero hne hly.ne')]; ring
      have hbr : (-1 + (1 - beta) * rho) * (u * Real.log y) ≤
          (-1 + rho) * (u * Real.log y) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_pos hu_pos hly).le
      have hcond_mul := mul_le_mul_of_nonneg_right hr2_cond (mul_pos hu_pos hly).le
      rw [Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hnn1 : 0 ≤ 2 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
        (-(1 - beta) * u) := by
      have : 0 < Real.log x / ((κ : ℝ) * Real.log y * 11000) := by
        rw [← div_div]; change 0 < uκ / 11000; linarith
      positivity
    linarith

private lemma sieveTV_partition_large {y x : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hx : 1 ≤ x) :
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    M.sieveTV x = ∑ S ∈ P_L.powerset,
      ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
        max (M.modLaw σ - M.empLaw x σ) 0 := by
  intro P_L
  rw [sieveTV_eq_sum_pos M hx, ← Finset.sum_biUnion]
  · congr 1; ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powerset,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨_, Finset.filter_subset _ P_L, rfl⟩
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro σ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma nat_add_one_le_two_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := fun j => by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

private lemma geom_series_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have a1 : r - 1 ≠ 0 := by linarith
    have a2 : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [h1]
  have hrn : 0 ≤ r ^ N := pow_nonneg hr0 N
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma bonferroni_sum_le {Bg u uκ c0 A0 : ℝ} {κ J : ℕ} (hκ : 1 ≤ κ)
    (hBg : 1 ≤ Bg) (hc0 : 0 < c0) (hu_eq : u = (κ : ℝ) * uκ)
    (hA0_pos : 0 < A0) (hA0 : Real.exp 2 * Bg / c0 ≤ A0)
    (huκ_A0 : 3 * A0 ≤ uκ) (hcu_ge2 : 2 ≤ c0 * u) (hcu_Bg : 2 * Bg * (κ : ℝ) ≤ c0 * u)
    (m : ℕ → ℕ)
    (hm : ∀ j < J, c0 * u * ((j + 1 : ℕ) : ℝ) ≤ ((2 * m j + 1 : ℕ) : ℝ)) :
    ∑ j ∈ Finset.range J,
      Real.exp (2 * Bg * (κ : ℝ)) *
        (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) ≤
    2 * (uκ / A0) ^ (-c0 * u) := by
  have hκr : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hratio_ge3 : (3 : ℝ) ≤ uκ / A0 := (le_div_iff₀ hA0_pos).mpr (by linarith)
  have hlog3 : (1 : ℝ) ≤ Real.log (uκ / A0) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_one_lt.le.trans (by linarith)
  have hterm : ∀ j ∈ Finset.range J,
      Real.exp (2 * Bg * (κ : ℝ)) *
        (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) ≤
      (uκ / A0) ^ (-c0 * u) * ((1 / 2 : ℝ) ^ j) := by
    intro j hj
    set K : ℕ := 2 * m j + 1
    have hK_ge : c0 * u * ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := hm j (Finset.mem_range.mp hj)
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
    have hK_c0u : c0 * u ≤ (K : ℝ) := (le_mul_of_one_le_right (by linarith) hj1).trans hK_ge
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hK_Bg : 2 * Bg * (κ : ℝ) ≤ (K : ℝ) := hcu_Bg.trans hK_c0u
    have huκ_pos : 0 < uκ := by linarith
    have hquot : Real.exp 1 * Bg * (κ : ℝ) / (K : ℝ) ≤ Real.exp (-1) * (A0 / uκ) := by
      have h1 : c0 * (κ : ℝ) * uκ ≤ (K : ℝ) := by
        have : c0 * (κ : ℝ) * uκ = c0 * u := by rw [hu_eq]; ring
        linarith
      have h2 : Real.exp 1 * Bg * (κ : ℝ) / (K : ℝ) ≤ (Real.exp 1 * Bg / c0) / uκ := by
        calc Real.exp 1 * Bg * (κ : ℝ) / (K : ℝ)
            ≤ Real.exp 1 * Bg * (κ : ℝ) / (c0 * (κ : ℝ) * uκ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
          _ = (Real.exp 1 * Bg / c0) / uκ := by field_simp
      have h3 : Real.exp 1 * Bg / c0 ≤ Real.exp (-1) * A0 := by
        have := mul_le_mul_of_nonneg_left hA0 (Real.exp_pos (-1)).le
        have hexp : Real.exp (-1) * (Real.exp 2 * Bg / c0) = Real.exp 1 * Bg / c0 := by
          rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]; norm_num
        linarith
      exact h2.trans ((div_le_div_of_nonneg_right h3 huκ_pos.le).trans
        (le_of_eq (mul_div_assoc _ _ _)))
    have hstep1 : Real.exp (2 * Bg * (κ : ℝ)) *
        (Real.exp 1 * Bg * (κ : ℝ) / (K : ℝ)) ^ K ≤ (uκ / A0) ^ (-(K : ℝ)) := by
      calc Real.exp (2 * Bg * (κ : ℝ)) * (Real.exp 1 * Bg * (κ : ℝ) / (K : ℝ)) ^ K
          ≤ Real.exp (K : ℝ) * (Real.exp (-1) * (A0 / uκ)) ^ K :=
            mul_le_mul (Real.exp_le_exp.mpr hK_Bg)
              (pow_le_pow_left₀ (by positivity) hquot K)
              (by positivity) (Real.exp_pos _).le
        _ = (A0 / uκ) ^ K := by
            rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add,
              show (K : ℝ) + (K : ℝ) * (-1) = 0 by ring, Real.exp_zero, one_mul]
        _ = (uκ / A0) ^ (-(K : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
    have hstep2 : (uκ / A0) ^ (-(K : ℝ)) ≤
        (uκ / A0) ^ (-c0 * u) * ((uκ / A0) ^ (-c0 * u)) ^ j := by
      rw [← Real.rpow_natCast ((uκ / A0) ^ (-c0 * u)) j,
        ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : -c0 * u + -c0 * u * (j : ℝ) = -(c0 * u * ((j + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      linarith
    have hhalf : (uκ / A0) ^ (-c0 * u) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have h1 : Real.log (uκ / A0) * (-c0 * u) ≤ -2 := by
        have := mul_le_mul_of_nonpos_right hlog3 (by linarith : -c0 * u ≤ 0); linarith
      calc Real.exp (Real.log (uκ / A0) * (-c0 * u))
          ≤ Real.exp (-2) := Real.exp_le_exp.mpr h1
        _ ≤ (1 / 2 : ℝ) := by
            have he := exp_one_ge
            have h2e : (2 : ℝ) ≤ Real.exp 2 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              nlinarith
            rw [Real.exp_neg]
            rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2e
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hhalf j) (by positivity)))
  calc ∑ j ∈ Finset.range J, _
      ≤ ∑ j ∈ Finset.range J, (uκ / A0) ^ (-c0 * u) * ((1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum hterm
    _ = (uκ / A0) ^ (-c0 * u) * ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) := by
        rw [← Finset.mul_sum]
    _ ≤ (uκ / A0) ^ (-c0 * u) * (1 / (1 - (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (geom_series_le (by norm_num) (by norm_num) J)
          (by positivity)
    _ = 2 * (uκ / A0) ^ (-c0 * u) := by ring

private lemma slice_sum_le_qF {y x : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (S : Finset ℕ) (hS : S ∈ ((primesUpTo y).filter (fun p : ℕ => 2 * κ < p)).powerset) :
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
        P_L.filter (fun p : ℕ =>
          ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
      max (M.modLaw σ - M.empLaw x σ) 0 ≤
    (∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)) := by
  intro P_L
  have hSL : S ⊆ P_L := Finset.mem_powerset.mp hS
  let Sp : ∀ p : primesUpTo y, Finset (M.Label p.1) := fun p =>
    if p.1 ∈ P_L then
      if p.1 ∈ S then Finset.univ.erase (M.zero p.1) else {M.zero p.1}
    else Finset.univ
  let RL : Finset (primesUpTo y) := Finset.univ.filter (fun p => p.1 ∈ P_L)
  have hsub : Finset.univ.filter (fun σ : M.Outcome =>
      P_L.filter (fun p : ℕ =>
        ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S) ⊆
      Finset.univ.filter (fun σ : M.Outcome => ∀ p ∈ RL, σ p ∈ Sp p) := by
    intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
    have hpL := (Finset.mem_filter.mp hp).2
    dsimp only [Sp]; rw [if_pos hpL]
    by_cases hpS : p.1 ∈ S
    · rw [if_pos hpS]
      rcases (Finset.mem_filter.mp (h ▸ hpS)).2 with ⟨_, hne⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · rw [if_neg hpS, Finset.mem_singleton]
      by_contra hne; exact hpS (h ▸ Finset.mem_filter.mpr ⟨hpL, p.2, hne⟩)
  calc ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
        P_L.filter (fun p : ℕ =>
          ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
        max (M.modLaw σ - M.empLaw x σ) 0
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome => ∀ p ∈ RL, σ p ∈ Sp p),
          M.modLaw σ :=
        (Finset.sum_le_sum fun σ _ =>
          max_le (by linarith [empLaw_nonneg M x σ]) (modLaw_nonneg M σ)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => modLaw_nonneg M σ)
    _ = (∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p)) := by
        rw [sum_modLaw_sub_prod M RL Sp (fun p hp => by
          have : p.1 ∉ P_L := fun h =>
            hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [Sp, this])]
        have hbij : ∏ p ∈ RL, ∑ l ∈ Sp p,
            (((Finset.range p.1).filter (fun m => M.classify p.1 m = l)).card : ℝ) /
              (p.1 : ℝ) =
            ∏ q ∈ P_L, (if q ∈ S then activeProb M q else 1 - activeProb M q) := by
          refine Finset.prod_bij (fun p _ => p.1)
            (fun p hp => (Finset.mem_filter.mp hp).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, Finset.filter_subset _ _ hq⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) fun p hp => ?_
          have hpL := (Finset.mem_filter.mp hp).2
          have htot := sum_local_fiber M p
          have hp0 : (0 : ℝ) < (p.1 : ℝ) :=
            by exact_mod_cast (prime_of_mem_primesUpTo p.2).pos
          have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range p.1)
            (fun m => M.classify p.1 m = M.zero p.1)
          rw [Finset.card_range] at hadd
          have hadd_r : (((Finset.range p.1).filter
              (fun m => M.classify p.1 m = M.zero p.1)).card : ℝ) +
              (activeCard M p.1 : ℝ) = (p.1 : ℝ) := by exact_mod_cast hadd
          have hz : (((Finset.range p.1).filter
              (fun m => M.classify p.1 m = M.zero p.1)).card : ℝ) / (p.1 : ℝ) =
              1 - activeProb M p.1 := by simp only [activeProb]; field_simp; linarith
          dsimp only [Sp]; rw [if_pos hpL]
          by_cases hpS : p.1 ∈ S
          · rw [if_pos hpS, if_pos hpS]
            have her := Finset.add_sum_erase Finset.univ
              (fun l : M.Label p.1 => (((Finset.range p.1).filter
                (fun m => M.classify p.1 m = l)).card : ℝ) / (p.1 : ℝ))
              (Finset.mem_univ (M.zero p.1))
            linarith
          · rw [if_neg hpS, if_neg hpS, Finset.sum_singleton, hz]
        rw [hbij]
        have hsplitU := (Finset.union_sdiff_of_subset hSL).symm
        conv_lhs => rw [hsplitU]
        rw [Finset.prod_union Finset.disjoint_sdiff]
        exact congr_arg₂ _ (Finset.prod_congr rfl fun _ hq => if_pos hq)
          (Finset.prod_congr rfl fun _ hq => if_neg (Finset.mem_sdiff.mp hq).2)

private lemma small_primes_prod_le_exp (y : ℝ) (κ : ℕ) :
    (∏ p ∈ (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ), (p : ℝ)) ≤
      Real.exp (3 * (κ : ℝ)) := by
  let P_S := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
  have hsub : P_S ⊆ natPrimesLe (2 * κ) := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(prime_of_mem_primesUpTo hp'.1).two_le, hp'.2⟩,
        prime_of_mem_primesUpTo hp'.1⟩
  have h1 : (∏ p ∈ P_S, p) ≤ 4 ^ (2 * κ) :=
    (Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos)
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)).trans
      (prod_natPrimesLe_le_four_pow (2 * κ))
  have h2 : (∏ p ∈ P_S, (p : ℝ)) ≤ (16 : ℝ) ^ κ := by
    have hc : ((∏ p ∈ P_S, p : ℕ) : ℝ) ≤ ((4 ^ (2 * κ) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h16 : (4 : ℝ) ^ (2 * κ) = (16 : ℝ) ^ κ := by rw [pow_mul]; norm_num
    exact (by simpa using hc : (∏ p ∈ P_S, (p : ℝ)) ≤ (4 : ℝ) ^ (2 * κ)).trans h16.le
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by
    have he := exp_one_ge
    have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith
  calc (∏ p ∈ P_S, (p : ℝ)) ≤ (Real.exp 3) ^ κ :=
        h2.trans (pow_le_pow_left₀ (by norm_num) he3 κ)
    _ = Real.exp (3 * (κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ### Section 4: Dimension-uniform upper bounds and affirmative Helfgott theorems -/

/-- Completely explicit dimension-uniform total variation upper bound for any general
`κ`-dimensional `LocalSieveModel y κ` over all primes `p ≤ y`. -/
theorem LocalSieveModel.sieveTV_le_explicit {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hκ : 1 ≤ κ) {x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hu : (12000 : ℝ) ≤ Real.log x / ((κ : ℝ) * Real.log y)) :
    M.sieveTV x ≤
      5 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
        (-(Real.log x / Real.log y) / 10) +
      x ^ (-(1 / 4 : ℝ)) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hx2 : 2 ≤ x := le_trans hy hyx
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  have hlx_eq : Real.log x = u * Real.log y := by simp only [u]; field_simp
  have hu_ge : (12000 : ℝ) ≤ u := by rw [hu_eq]; nlinarith
  have hdiv_eq : Real.log x / ((κ : ℝ) * Real.log y * 11000) = uκ / 11000 := by
    simp only [uκ, div_div]
  rw [hdiv_eq]
  by_cases hly3 : Real.log y < 3
  · have hy_le : y ≤ 21 := by
      have h1 : y < Real.exp 3 := (Real.log_lt_iff_lt_exp (by linarith)).mp hly3
      have h2 : Real.exp 3 ≤ (11 / 4 : ℝ) ^ 3 := by
        rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt.le 3
      norm_num at h2; linarith
    have hcrt := sieveTV_le_primorial_div M hy hyx
    have h4y : 2 * (4 : ℝ) ^ y ≤ x ^ (3 / 4 : ℝ) := by
      have hlhs : 2 * (4 : ℝ) ^ y ≤ (2 : ℝ) ^ (43 : ℝ) := by
        rw [show (4 : ℝ) ^ y = (2 : ℝ) ^ (2 * y) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)],
          show (2 : ℝ) * (2 : ℝ) ^ (2 * y) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * y) by
            rw [Real.rpow_one], ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hrhs : (2 : ℝ) ^ (43 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
        refine Real.exp_le_exp.mpr ?_
        have hly2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
        have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [hlx_eq]; nlinarith
      exact hlhs.trans hrhs
    have hdiv : (2 * (4 : ℝ) ^ y) / x ≤ x ^ (-(1 / 4 : ℝ)) := by
      calc (2 * (4 : ℝ) ^ y) / x ≤ x ^ (3 / 4 : ℝ) / x :=
            div_le_div_of_nonneg_right h4y (by linarith)
        _ = x ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]
            congr 1; norm_num
    have hnn : 0 ≤ 5 * (uκ / 11000) ^ (-u / 10) := by positivity
    linarith [hcrt.trans hdiv]
  · have hly_ge : 3 ≤ Real.log y := not_lt.mp hly3
    let P_S : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let DS : ℝ := ∏ p ∈ P_S, (p : ℝ)
    let qF : Finset ℕ → ℝ := fun S =>
      (∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p))
    have htail : ∑ S ∈ P_L.powerset.filter
        (fun S : Finset ℕ => x ^ (1 / 4 : ℝ) < ∏ p ∈ S, (p : ℝ)),
        ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
          max (M.modLaw σ - M.empLaw x σ) 0 ≤
        (uκ / 11000) ^ (-u / 10) := by
      have hrk := rankin_tail_le M hκ hy hyx (by norm_num : (0 : ℝ) < 1 / 4) P_L
        (Finset.filter_subset _ _) (by change 1500 ≤ (1 / 4 : ℝ) * uκ; linarith)
      calc _ ≤ ((1 / 4 : ℝ) * uκ / 1500) ^ (-(1 / 4 : ℝ) * u) :=
            (Finset.sum_le_sum fun S hS =>
              slice_sum_le_qF M S (Finset.mem_filter.mp hS).1).trans hrk
        _ ≤ (uκ / 11000) ^ (-(1 / 4 : ℝ) * u) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ ≤ (uκ / 11000) ^ (-u / 10) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let γ : ℝ := 1 / 8
    let s : ℝ := u / 5
    let J : ℕ := ⌊2 * Real.log y⌋₊ + 1
    let m : ℕ → ℕ := fun j => ⌊((3 / 25 : ℝ) * u * (2 : ℝ) ^ j - 1) / 2⌋₊
    have hm_ub : ∀ j : ℕ, ((2 * m j + 1 : ℕ) : ℝ) ≤ (3 / 25 : ℝ) * u * (2 : ℝ) ^ j :=
      fun j => by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hfl := Nat.floor_le (show 0 ≤ ((3 / 25 : ℝ) * u * (2 : ℝ) ^ j - 1) / 2 by nlinarith)
        push_cast [m]; linarith
    have hm_lb : ∀ j < J, (1 / 10 : ℝ) * u * ((j + 1 : ℕ) : ℝ) ≤
        ((2 * m j + 1 : ℕ) : ℝ) := fun j _ => by
      have hlt := Nat.lt_floor_add_one (((3 / 25 : ℝ) * u * (2 : ℝ) ^ j - 1) / 2)
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2j_ge : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast nat_add_one_le_two_pow j
      have h1 : (1 / 10 : ℝ) * u * (2 : ℝ) ^ j ≤ ((2 * m j + 1 : ℕ) : ℝ) := by
        push_cast [m]; nlinarith
      exact (mul_le_mul_of_nonneg_left h2j_ge (by linarith)).trans h1
    have hsupp : ∑ j ∈ Finset.range J, ((2 * m j + 1 : ℕ) : ℝ) * γ ^ j ≤ s := by
      calc ∑ j ∈ Finset.range J, ((2 * m j + 1 : ℕ) : ℝ) * γ ^ j
          ≤ ∑ j ∈ Finset.range J, ((3 / 25 : ℝ) * u * (1 / 4 : ℝ) ^ j) :=
            Finset.sum_le_sum fun j _ =>
              (mul_le_mul_of_nonneg_right (hm_ub j) (by positivity)).trans
                (le_of_eq (by dsimp only [γ]; rw [mul_assoc, ← mul_pow]; norm_num))
        _ = (3 / 25 : ℝ) * u * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (3 / 25 : ℝ) * u * (1 / (1 - (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (geom_series_le (by norm_num) (by norm_num) J) (by linarith)
        _ ≤ s := by simp only [s]; linarith
    let Bg : ℝ := Real.log (1 / γ) + 17
    have hBg_bounds : 1 ≤ Bg ∧ Bg ≤ 20 := by
      have hl8 : Real.log (8 : ℝ) ≤ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        push_cast; linarith
      have hl8_0 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
      have h1g : (1 : ℝ) / γ = 8 := by simp only [γ]; norm_num
      simp only [Bg, h1g]; exact ⟨by linarith, by linarith⟩
    have herr_bound : ∑ j ∈ Finset.range J,
        Real.exp (2 * Bg * (κ : ℝ)) *
          (Real.exp 1 * Bg * (κ : ℝ) / ((2 * m j + 1 : ℕ) : ℝ)) ^ (2 * m j + 1) ≤
        2 * (uκ / 11000) ^ (-u / 10) := by
      have hA0 : Real.exp 2 * Bg / (1 / 10 : ℝ) ≤ (2000 : ℝ) := by
        have he2 : Real.exp 2 ≤ (11 / 4 : ℝ) ^ 2 := by
          rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt.le 2
        nlinarith [hBg_bounds.2]
      have hb := bonferroni_sum_le hκ hBg_bounds.1 (by norm_num : (0 : ℝ) < 1 / 10)
        hu_eq (by norm_num : (0 : ℝ) < 2000) hA0 (by linarith) (by linarith)
        (by rw [hu_eq]; nlinarith [hBg_bounds.2]) m hm_lb
      have hcmp : (uκ / 2000) ^ (-(1 / 10 : ℝ) * u) ≤ (uκ / 11000) ^ (-u / 10) := by
        rw [show -(1 / 10 : ℝ) * u = -u / 10 by ring]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      linarith
    have hDS_le : DS ≤ x ^ (1 / 8 : ℝ) := by
      refine (small_primes_prod_le_exp y κ).trans ?_
      rw [Real.rpow_def_of_pos (by linarith), hlx_eq, hu_eq]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hys_eq : y ^ s = x ^ (1 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith), hlx_eq]
      simp only [s]; congr 1; ring
    let lowS := P_L.powerset.filter
      (fun S : Finset ℕ => ¬x ^ (1 / 4 : ℝ) < ∏ p ∈ S, (p : ℝ))
    have hsum_qF : ∑ S ∈ lowS, qF S ≤ 1 := by
      calc ∑ S ∈ lowS, qF S ≤ ∑ S ∈ P_L.powerset, (qF S * ∏ _p ∈ S, (1 : ℝ)) := by
            simp only [Finset.prod_const_one, mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S hS _ => mul_nonneg
                (finset_prod_nonneg _ _ fun p hp =>
                  (activeProb_bounds M (Finset.filter_subset _ _
                    (Finset.mem_powerset.mp hS hp))).1)
                (finset_prod_nonneg _ _ fun p hp => by
                  have := (activeProb_bounds M (Finset.filter_subset _ _
                    (Finset.sdiff_subset hp))).2.1; linarith)
        _ = 1 := by rw [subset_weight_sum_mul]; simp
    have hhead : ∑ S ∈ lowS, ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
          max (M.modLaw σ - M.empLaw x σ) 0 ≤
        2 * (uκ / 11000) ^ (-u / 10) +
        (DS / (⌊x⌋₊ : ℝ)) * ∑ S ∈ P_L.powerset,
          ∑ E ∈ (P_L \ S).powerset.filter
              (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ x ^ (3 / 5 : ℝ)),
            (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) := by
      calc _ ≤ ∑ S ∈ lowS, (qF S * (2 * (uκ / 11000) ^ (-u / 10)) +
              (DS / (⌊x⌋₊ : ℝ)) * ∑ E ∈ (P_L \ S).powerset.filter
                  (fun E : Finset ℕ => (∏ p ∈ E, (p : ℝ)) ≤ y ^ s),
                (∏ p ∈ S ∪ E, (activeCard M p : ℝ))) :=
            Finset.sum_le_sum fun S hS => by
              have hSL : S ⊆ P_L := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
              have hq_nn : 0 ≤ qF S := mul_nonneg
                (finset_prod_nonneg _ _ fun p hp =>
                  (activeProb_bounds M (Finset.filter_subset _ _ (hSL hp))).1)
                (finset_prod_nonneg _ _ fun p hp => by
                  have := (activeProb_bounds M (Finset.filter_subset _ _
                    (Finset.sdiff_subset hp))).2.1; linarith)
              have hsl := slice_atom_sieve_le M hκ hy hyx (by norm_num : (0 : ℝ) < γ)
                (by norm_num : γ ≤ 1 / 4) m S hSL hsupp
              exact hsl.trans (add_le_add
                (mul_le_mul_of_nonneg_left herr_bound hq_nn) le_rfl)
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            refine add_le_add (mul_le_of_le_one_left (by positivity) hsum_qF)
              (mul_le_mul_of_nonneg_left ?_
                (div_nonneg (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
                  (Nat.cast_nonneg _)))
            refine (Finset.sum_le_sum fun S hS =>
              Finset.sum_le_sum_of_subset_of_nonneg (fun E hE => ?_)
                (fun _ _ _ => finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ =>
                  finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
            have hS' := Finset.mem_filter.mp hS
            have hE' := Finset.mem_filter.mp hE
            refine Finset.mem_filter.mpr ⟨hE'.1, ?_⟩
            have hdSE : Disjoint S E := Finset.disjoint_of_subset_right
              (Finset.mem_powerset.mp hE'.1) Finset.disjoint_sdiff
            rw [Finset.prod_union hdSE, ← mul_assoc]
            have hpE : (∏ p ∈ E, (p : ℝ)) ≤ x ^ (1 / 5 : ℝ) := hys_eq ▸ hE'.2
            calc DS * (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ E, (p : ℝ))
                ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 5 : ℝ) :=
                  mul_le_mul (mul_le_mul hDS_le (not_lt.mp hS'.2)
                    (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _) (by positivity))
                    hpE (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _) (by positivity)
              _ ≤ x ^ (3 / 5 : ℝ) := by
                  rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hr2 : 1 / (uκ * Real.log y) + 43 / uκ + 2 / (Real.log y) ^ 2 ≤ (3 / 8 : ℝ) := by
      have h1 : 1 / (uκ * Real.log y) ≤ (1 / 36000 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h2 : 43 / uκ ≤ (43 / 12000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
      have h3 : 2 / (Real.log y) ^ 2 ≤ (2 / 9 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      linarith
    rcases smooth_remainder_split hκ hy hyx (by norm_num : (0 : ℝ) < 2 / 5) le_rfl
        (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) hly_ge hu (by linarith) hr2 with
      ⟨lam, hlam0, hlam1, ht, hsplit_le⟩
    have hrem1 := (smooth_remainder_le M hy hyx hlam0 hlam1 ht
      (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 1 - 2 / 5))).trans hsplit_le
    rw [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num,
      show (-1 : ℝ) + 2 * (3 / 8 : ℝ) = -(1 / 4 : ℝ) by norm_num, hdiv_eq] at hrem1
    have hpow_le : (uκ / 11000) ^ (-(3 / 5 : ℝ) * u) ≤ (uκ / 11000) ^ (-u / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [sieveTV_partition_large M (by linarith),
      ← Finset.sum_filter_add_sum_filter_not P_L.powerset
        (fun S : Finset ℕ => x ^ (1 / 4 : ℝ) < ∏ p ∈ S, (p : ℝ))]
    linarith

/-- Completely explicit dimension-uniform total variation bound for Helfgott's higher-
dimensional Kubilius model over all primes `p ≤ y`, all `κ ≥ 1`, and all shifts `a`. -/
theorem kubiliusTV_le_explicit {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hu : (12000 : ℝ) ≤ Real.log x / ((κ : ℝ) * Real.log y)) :
    kubiliusTV x y a ≤
      5 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
        (-(Real.log x / Real.log y) / 10) +
      x ^ (-(1 / 4 : ℝ)) :=
  (shiftModel y a).sieveTV_le_explicit hκ hy hyx hu

/-- Truncation budget and linear lower bounds for the adaptive Brun--Hooley parameters. -/
private lemma tenenbaum_truncation_bounds {δ α u : ℝ} (J : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < (1 / 10 : ℝ)) (hα_ge : δ ≤ α) (hu0 : 0 ≤ u)
    (hd2u : 4 ≤ δ ^ 2 * u) :
    let s : ℝ := α * u
    let γ : ℝ := δ / 4
    let c0 : ℝ := (1 - 2 * δ) * α
    let m : ℕ → ℕ := fun j =>
      if j = 0 then ⌊((1 - δ) * s - 1) / 2⌋₊ else ⌊(s * (2 : ℝ) ^ j - 1) / 2⌋₊
    (∑ j ∈ Finset.range J, ((2 * m j + 1 : ℕ) : ℝ) * γ ^ j ≤ s) ∧
      (δ / 2 ≤ c0) ∧
      (∀ j < J, c0 * u * ((j + 1 : ℕ) : ℝ) ≤ ((2 * m j + 1 : ℕ) : ℝ)) := by
  intro s γ c0 m
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  have hs_ge : δ * u ≤ s := mul_le_mul_of_nonneg_right hα_ge hu0
  have hδs_ge4 : 4 ≤ δ * s :=
    hd2u.trans (by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hs_ge hδ0.le)
  have hs0 : 0 ≤ s := (mul_nonneg hδ0.le hu0).trans hs_ge
  have hs4 : 4 ≤ s := hδs_ge4.trans (mul_le_of_le_one_left hs0 (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · have hm0 : ((2 * m 0 + 1 : ℕ) : ℝ) ≤ (1 - δ) * s := by
      have h1ds : 2 ≤ (1 - δ) * s :=
        (by norm_num : (2 : ℝ) ≤ (1 / 2 : ℝ) * 4).trans
          (mul_le_mul (by linarith) hs4 (by norm_num) (by linarith))
      have hfl := Nat.floor_le (show 0 ≤ ((1 - δ) * s - 1) / 2 by linarith)
      dsimp only [m]; rw [if_pos rfl]; push_cast; linarith
    have hmj : ∀ j : ℕ, 1 ≤ j → ((2 * m j + 1 : ℕ) : ℝ) ≤ s * (2 : ℝ) ^ j := fun j hj => by
      have hne : j ≠ 0 := by omega
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hsj : 4 ≤ s * (2 : ℝ) ^ j := hs4.trans (le_mul_of_one_le_right hs0 h2j)
      have hfl := Nat.floor_le (show 0 ≤ (s * (2 : ℝ) ^ j - 1) / 2 by linarith)
      dsimp only [m]; rw [if_neg hne]; push_cast; linarith
    rcases J with _ | J'
    · rw [Finset.range_zero, Finset.sum_empty]; exact hs0
    · rw [Finset.sum_range_succ', pow_zero, mul_one]
      have h2g_nn : 0 ≤ 2 * γ := by linarith
      have h2g_lt1 : 2 * γ < 1 := by dsimp only [γ]; linarith
      have htail_j : ∑ k ∈ Finset.range J',
          ((2 * m (k + 1) + 1 : ℕ) : ℝ) * γ ^ (k + 1) ≤
          s * (2 * γ * (1 / (1 - 2 * γ))) := by
        calc _ ≤ ∑ k ∈ Finset.range J', s * (2 * γ) * (2 * γ) ^ k :=
              Finset.sum_le_sum fun k _ =>
                (mul_le_mul_of_nonneg_right (hmj (k + 1) (by omega))
                  (pow_nonneg hγ0.le _)).trans
                  (le_of_eq (by rw [mul_assoc s, ← mul_pow, pow_succ']; ring))
          _ = s * (2 * γ) * ∑ k ∈ Finset.range J', (2 * γ) ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ s * (2 * γ) * (1 / (1 - 2 * γ)) :=
              mul_le_mul_of_nonneg_left (geom_series_le h2g_nn h2g_lt1 J')
                (mul_nonneg hs0 h2g_nn)
          _ = s * (2 * γ * (1 / (1 - 2 * γ))) := mul_assoc _ _ _
      have h2g : 2 * γ * (1 / (1 - 2 * γ)) ≤ δ := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        dsimp only [γ]; nlinarith
      linarith [mul_le_mul_of_nonneg_left h2g hs0]
  · calc δ / 2 = (1 / 2 : ℝ) * δ := by ring
      _ ≤ (1 - 2 * δ) * α := mul_le_mul (by linarith) hα_ge hδ0.le (by linarith)
  · intro j _
    by_cases hj0 : j = 0
    · subst hj0; dsimp only [m]; rw [if_pos rfl]
      have hlt := Nat.lt_floor_add_one (((1 - δ) * s - 1) / 2)
      have heq : c0 * u = (1 - 2 * δ) * s := by dsimp only [c0, s]; ring
      push_cast; linarith
    · dsimp only [m]; rw [if_neg hj0]
      have hlt := Nat.lt_floor_add_one ((s * (2 : ℝ) ^ j - 1) / 2)
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hdsj : 2 ≤ 2 * (δ * s) * (2 : ℝ) ^ j :=
        (by linarith : (2 : ℝ) ≤ 2 * (δ * s)).trans
          (le_mul_of_one_le_right (by linarith) h2j)
      have h1 : (1 - 2 * δ) * s * (2 : ℝ) ^ j ≤
          ((2 * ⌊(s * (2 : ℝ) ^ j - 1) / 2⌋₊ + 1 : ℕ) : ℝ) := by
        have heq : (1 - 2 * δ) * s * (2 : ℝ) ^ j =
            s * (2 : ℝ) ^ j - 2 * (δ * s) * (2 : ℝ) ^ j := by ring
        push_cast; linarith
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast nat_add_one_le_two_pow j
      rw [show c0 * u * ((j + 1 : ℕ) : ℝ) = (1 - 2 * δ) * s * ((j + 1 : ℕ) : ℝ) by
        dsimp only [c0, s]; ring]
      exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hs0)).trans h1

/-- Dyadic-log slice partition of `{S ⊆ P_L : ∏_{p ∈ S} p ≤ x^(1 - 3 δ)}`. -/
private lemma tenenbaum_slice_partition {y x δ : ℝ} (P_L : Finset ℕ)
    (hPL : P_L ⊆ primesUpTo y) (hx2 : 2 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ < (1 / 10 : ℝ)) :
    let K_sl : ℕ := ⌊(1 - 3 * δ) / δ⌋₊ + 1
    let sliceSet : ℕ → Finset (Finset ℕ) := fun r =>
      P_L.powerset.filter (fun S : Finset ℕ =>
        (if r = 0 then (0 : ℝ) else x ^ ((r : ℝ) * δ)) < (∏ p ∈ S, (p : ℝ)) ∧
          (∏ p ∈ S, (p : ℝ)) ≤ x ^ (min (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ)))
    (P_L.powerset.filter (fun S : Finset ℕ => ¬x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)) =
      (Finset.range K_sl).biUnion sliceSet) ∧
    (∀ r₁ ∈ (Finset.range K_sl : Set ℕ), ∀ r₂ ∈ (Finset.range K_sl : Set ℕ),
      r₁ ≠ r₂ → Function.onFun Disjoint sliceSet r₁ r₂) := by
  intro K_sl sliceSet
  have hlx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  refine ⟨?_, ?_⟩
  · ext S
    simp only [sliceSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, not_lt]
    constructor
    · rintro ⟨hSP, hSle⟩
      have hpos : 0 < ∏ p ∈ S, (p : ℝ) := finset_prod_pos _ _ fun p hp =>
        by exact_mod_cast (prime_of_mem_primesUpTo (hPL (Finset.mem_powerset.mp hSP hp))).pos
      have hge1 : 1 ≤ ∏ p ∈ S, (p : ℝ) :=
        (by simp : (1 : ℝ) = ∏ _p ∈ S, (1 : ℝ)).trans_le
          (finset_prod_le _ _ _ (fun _ _ => by norm_num) fun p hp =>
            by exact_mod_cast
              (prime_of_mem_primesUpTo (hPL (Finset.mem_powerset.mp hSP hp))).one_lt.le)
      have hlogS : Real.log (∏ p ∈ S, (p : ℝ)) ≤ (1 - 3 * δ) * Real.log x :=
        (Real.log_le_log hpos hSle).trans (le_of_eq (Real.log_rpow (by linarith) _))
      set τ := Real.log (∏ p ∈ S, (p : ℝ)) / (δ * Real.log x)
      have hτ0 : 0 ≤ τ := div_nonneg (Real.log_nonneg hge1) (mul_pos hδ0 hlx_pos).le
      have hτ_ub : τ ≤ (1 - 3 * δ) / δ := by
        dsimp only [τ]; rw [div_le_div_iff₀ (mul_pos hδ0 hlx_pos) hδ0]; nlinarith
      by_cases hτ_zero : τ = 0
      · refine ⟨0, by omega, hSP, by rw [if_pos rfl]; exact hpos, ?_⟩
        have hl0 : Real.log (∏ p ∈ S, (p : ℝ)) = 0 :=
          (div_eq_zero_iff.mp hτ_zero).resolve_right (mul_pos hδ0 hlx_pos).ne'
        rw [← Real.exp_log hpos, hl0, Real.exp_zero]
        exact Real.one_le_rpow (by linarith) (le_min (by positivity) (by linarith))
      · let r : ℕ := if ((⌊τ⌋₊ : ℕ) : ℝ) = τ then ⌊τ⌋₊ - 1 else ⌊τ⌋₊
        have hfl : ⌊τ⌋₊ ≤ ⌊(1 - 3 * δ) / δ⌋₊ := Nat.floor_mono hτ_ub
        have hr_lt : r < K_sl := by dsimp only [r, K_sl]; split_ifs <;> omega
        have hr_int : (r : ℝ) < τ ∧ τ ≤ ((r + 1 : ℕ) : ℝ) := by
          by_cases he : ((⌊τ⌋₊ : ℕ) : ℝ) = τ
          · have hfl1 : 1 ≤ ⌊τ⌋₊ := by
              by_contra h0
              have hz : ⌊τ⌋₊ = 0 := by omega
              rw [hz, Nat.cast_zero] at he; exact hτ_zero he.symm
            dsimp only [r]; rw [if_pos he, Nat.cast_sub hfl1, Nat.cast_one,
              Nat.sub_add_cancel hfl1, he]
            exact ⟨by linarith, le_rfl⟩
          · dsimp only [r]; rw [if_neg he]; push_cast
            exact ⟨lt_of_le_of_ne (Nat.floor_le hτ0) he, (Nat.lt_floor_add_one τ).le⟩
        refine ⟨r, hr_lt, hSP, ?_, ?_⟩
        · split_ifs
          · exact hpos
          · have := (lt_div_iff₀ (mul_pos hδ0 hlx_pos)).mp hr_int.1
            rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log hpos]
            exact Real.exp_lt_exp.mpr (by linarith)
        · rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log hpos]
          refine Real.exp_le_exp.mpr ?_
          rcases min_cases (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]
            have := (div_le_iff₀ (mul_pos hδ0 hlx_pos)).mp hr_int.2
            linarith
          · rw [hm]; linarith
    · rintro ⟨_, _, hSP, _, h2⟩
      exact ⟨hSP, h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (min_le_right _ _))⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro S h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_neg (show r₂ ≠ 0 by omega)] at a2
      have hle : min (((r₁ + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ) ≤ (r₂ : ℝ) * δ :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show r₁ + 1 ≤ r₂ by omega)) hδ0.le)
      linarith [Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hle, a1.2, a2.1]
    · rw [if_neg (show r₁ ≠ 0 by omega)] at a1
      have hle : min (((r₂ + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ) ≤ (r₁ : ℝ) * δ :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show r₂ + 1 ≤ r₁ by omega)) hδ0.le)
      linarith [Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hle, a2.2, a1.1]

/-- Single-slice Brun--Hooley and Rankin bound in `sieveTV_le_tenenbaum_uniform`. -/
private lemma tenenbaum_single_slice_le {ε y x A2 : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 1 ≤ κ) (hy : 2 ≤ y) (hyx : y ≤ x)
    (hA0_le : 16 * (Real.log (1 / (ε / 40)) + 17) / (ε / 10) ≤ A2)
    (hA1_le : 1500 / (ε / 10) ≤ A2) (hA2_ge : 11000 ≤ A2)
    (huκ_3A2 : 3 * A2 ≤ Real.log x / ((κ : ℝ) * Real.log y))
    (hd2u : 4 ≤ (ε / 10) ^ 2 * (Real.log x / Real.log y))
    (hDS_le : (∏ p ∈ (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ), (p : ℝ)) ≤
      x ^ ((ε / 10) / 2)) (r : ℕ) :
    let δ : ℝ := ε / 10
    let P_S : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let DS : ℝ := ∏ p ∈ P_S, (p : ℝ)
    let D : ℝ := x ^ (1 - (3 / 2 : ℝ) * δ)
    let u : ℝ := Real.log x / Real.log y
    let uκ : ℝ := Real.log x / ((κ : ℝ) * Real.log y)
    let sliceR : Finset (Finset ℕ) := P_L.powerset.filter (fun S : Finset ℕ =>
      (if r = 0 then (0 : ℝ) else x ^ ((r : ℝ) * δ)) < (∏ p ∈ S, (p : ℝ)) ∧
        (∏ p ∈ S, (p : ℝ)) ≤ x ^ (min (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ)))
    ∑ S ∈ sliceR,
      (∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
        max (M.modLaw σ - M.empLaw x σ) 0 -
      (DS / (⌊x⌋₊ : ℝ)) * ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ))) ≤
    2 * (uκ / A2) ^ (-(1 - ε / 2) * u) := by
  intro δ P_S P_L DS D u uκ sliceR
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < (1 / 10 : ℝ) := by dsimp only [δ]; linarith
  let γ : ℝ := δ / 4
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  have hγ1 : γ ≤ (1 / 4 : ℝ) := by dsimp only [γ]; linarith
  let Bg : ℝ := Real.log (1 / γ) + 17
  have hBg_ge1 : 1 ≤ Bg := by
    have := Real.log_nonneg ((one_le_div hγ0).mpr (by linarith : γ ≤ 1))
    dsimp only [Bg]; linarith
  let A0 : ℝ := 16 * Bg / δ
  let A1 : ℝ := 1500 / δ
  have hA0_le' : A0 ≤ A2 := by
    simpa only [A0, Bg, γ, δ, show ε / 10 / 4 = ε / 40 by ring] using hA0_le
  have hA1_le' : A1 ≤ A2 := hA1_le
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hu_eq : u = (κ : ℝ) * uκ := by dsimp only [u, uκ]; field_simp
  have hlx_eq : Real.log x = u * Real.log y := by dsimp only [u]; field_simp
  have hx0 : 0 < x := by linarith
  have hA2_pos : 0 < A2 := by linarith
  have huκ_3 : 3 * A2 ≤ uκ := huκ_3A2
  have huκ_pos : 0 < uκ := by linarith
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hdiv_ge3 : 3 ≤ uκ / A2 := (le_div_iff₀ hA2_pos).mpr (by linarith)
  let J : ℕ := ⌊2 * Real.log y⌋₊ + 1
  let qF : Finset ℕ → ℝ := fun S =>
    (∏ p ∈ S, activeProb M p) * (∏ p ∈ P_L \ S, (1 - activeProb M p))
  set hi : ℝ := min (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ)
  set α : ℝ := (1 - 2 * δ) - hi
  have hα_ge : δ ≤ α := by
    have hh : hi ≤ 1 - 3 * δ := min_le_right _ _
    dsimp only [α]; linarith
  have hα_r : 1 - ((r : ℝ) + 3) * δ ≤ α := by
    have hh : hi ≤ ((r : ℝ) + 1) * δ := by
      simpa only [hi, Nat.cast_add, Nat.cast_one] using
        min_le_left (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ)
    dsimp only [α]; linarith
  let s : ℝ := α * u
  let c0 : ℝ := (1 - 2 * δ) * α
  let m : ℕ → ℕ := fun j =>
    if j = 0 then ⌊((1 - δ) * s - 1) / 2⌋₊ else ⌊(s * (2 : ℝ) ^ j - 1) / 2⌋₊
  rcases tenenbaum_truncation_bounds J hδ0 hδ1 hα_ge hu_pos.le hd2u with
    ⟨hsupp, hc0_lb, hm_lb⟩
  have hA0_c0 : Real.exp 2 * Bg / c0 ≤ A2 := by
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt.le 2).trans (by norm_num)
    calc Real.exp 2 * Bg / c0 ≤ 8 * Bg / (δ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right he2 (by linarith))
            (by positivity) hc0_lb
      _ = A0 := by dsimp only [A0]; ring
      _ ≤ A2 := hA0_le'
  have hcu_Bg : 2 * Bg * (κ : ℝ) ≤ c0 * u := by
    have h1 : 16 * Bg = δ * A0 := by dsimp only [A0]; rw [mul_div_cancel₀ _ hδ0.ne']
    have h2 : A0 ≤ uκ := hA0_le'.trans (by linarith)
    have h3 : 16 * Bg ≤ δ * uκ := h1.trans_le (mul_le_mul_of_nonneg_left h2 hδ0.le)
    have h4 : 2 * Bg ≤ (δ / 2) * uκ := by linarith
    calc 2 * Bg * (κ : ℝ) ≤ ((δ / 2) * uκ) * (κ : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (by linarith)
      _ ≤ (c0 * uκ) * (κ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0_lb huκ_pos.le) (by linarith)
      _ = c0 * u := by rw [hu_eq]; ring
  have h2_cu : 2 ≤ c0 * u := by
    have : (1 : ℝ) ≤ Bg * (κ : ℝ) := one_le_mul_of_one_le_of_one_le hBg_ge1 hκr
    linarith
  have hc0_pos : 0 < c0 := lt_of_lt_of_le (half_pos hδ0) hc0_lb
  have herr_sl := bonferroni_sum_le hκ hBg_ge1 hc0_pos hu_eq
    hA2_pos hA0_c0 huκ_3A2 h2_cu hcu_Bg m hm_lb
  have hys_hi : x ^ (δ / 2) * x ^ hi * y ^ s = D := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < y), mul_comm (Real.log y) s,
      show s * Real.log y = α * Real.log x by dsimp only [s]; rw [hlx_eq]; ring,
      mul_comm α (Real.log x), ← Real.rpow_def_of_pos hx0,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    dsimp only [D, α]; congr 1; ring
  have hpt_sl : ∀ S ∈ sliceR,
      ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
        max (M.modLaw σ - M.empLaw x σ) 0 -
      (DS / (⌊x⌋₊ : ℝ)) * ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) ≤
      qF S * (2 * (uκ / A2) ^ (-c0 * u)) := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hSL : S ⊆ P_L := Finset.mem_powerset.mp hS'.1
    have hsl := slice_atom_sieve_le M hκ hy hyx hγ0 hγ1 m S hSL hsupp
    have hq_nn : 0 ≤ qF S := mul_nonneg
      (finset_prod_nonneg _ _ fun p hp =>
        (activeProb_bounds M (Finset.filter_subset _ _ (hSL hp))).1)
      (finset_prod_nonneg _ _ fun p hp => by
        have := (activeProb_bounds M (Finset.filter_subset _ _
          (Finset.sdiff_subset hp))).2.1; linarith)
    have hrem_mono : ∑ E ∈ (P_L \ S).powerset.filter
        (fun E : Finset ℕ => (∏ p ∈ E, (p : ℝ)) ≤ y ^ s),
        (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) ≤
        ∑ E ∈ (P_L \ S).powerset.filter
          (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
          (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun E hE => by
        have hE' := Finset.mem_filter.mp hE
        refine Finset.mem_filter.mpr ⟨hE'.1, ?_⟩
        have hdSE : Disjoint S E := Finset.disjoint_of_subset_right
          (Finset.mem_powerset.mp hE'.1) Finset.disjoint_sdiff
        rw [Finset.prod_union hdSE, ← mul_assoc, ← hys_hi]
        exact mul_le_mul (mul_le_mul hDS_le hS'.2.2
          (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
          (Real.rpow_nonneg hx0.le _)) hE'.2
          (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)))
        (fun _ _ _ => finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
    have hDS_nn : 0 ≤ DS / (⌊x⌋₊ : ℝ) :=
      div_nonneg (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrm := mul_le_mul_of_nonneg_left hrem_mono hDS_nn
    linarith [mul_le_mul_of_nonneg_left herr_sl hq_nn]
  have hq_sl : ∑ S ∈ sliceR, qF S ≤ (uκ / A2) ^ (-((r : ℝ) * δ) * u) := by
    by_cases hr0 : r = 0
    · simp only [hr0, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero]
      calc ∑ S ∈ sliceR, qF S
          ≤ ∑ S ∈ P_L.powerset, (qF S * ∏ _p ∈ S, (1 : ℝ)) := by
            simp only [Finset.prod_const_one, mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S hS _ => mul_nonneg
                (finset_prod_nonneg _ _ fun p hp =>
                  (activeProb_bounds M (Finset.filter_subset _ _
                    (Finset.mem_powerset.mp hS hp))).1)
                (finset_prod_nonneg _ _ fun p hp => by
                  have := (activeProb_bounds M (Finset.filter_subset _ _
                    (Finset.sdiff_subset hp))).2.1; linarith)
        _ = 1 := by rw [subset_weight_sum_mul]; simp
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have h1500 : (1500 : ℝ) ≤ (r : ℝ) * δ * uκ := by
        have h1 : (1500 : ℝ) = δ * A1 := by dsimp only [A1]; rw [mul_div_cancel₀ _ hδ0.ne']
        have h2 : A1 ≤ uκ := hA1_le'.trans (by linarith)
        have h3 : (1500 : ℝ) ≤ δ * uκ := h1.trans_le (mul_le_mul_of_nonneg_left h2 hδ0.le)
        exact h3.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hr1)
      have hrk := rankin_tail_le M hκ hy hyx (by positivity : 0 < (r : ℝ) * δ)
        P_L (Finset.filter_subset _ _) h1500
      have hsub_rk : sliceR ⊆ P_L.powerset.filter
          (fun S : Finset ℕ => x ^ ((r : ℝ) * δ) < ∏ p ∈ S, (p : ℝ)) := fun S hS => by
        have h := Finset.mem_filter.mp hS; rw [if_neg hr0] at h
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
      calc ∑ S ∈ sliceR, qF S
          ≤ ((r : ℝ) * δ * uκ / 1500) ^ (-((r : ℝ) * δ) * u) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_rk fun S hS _ => mul_nonneg
              (finset_prod_nonneg _ _ fun p hp =>
                (activeProb_bounds M (Finset.filter_subset _ _
                  (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp))).1)
              (finset_prod_nonneg _ _ fun p hp => by
                have := (activeProb_bounds M (Finset.filter_subset _ _
                  (Finset.sdiff_subset hp))).2.1; linarith)).trans hrk
        _ ≤ (uκ / A2) ^ (-((r : ℝ) * δ) * u) := by
            refine Real.rpow_le_rpow_of_nonpos (div_pos huκ_pos hA2_pos) ?_
              (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
            calc uκ / A2 ≤ uκ / A1 :=
                  div_le_div_of_nonneg_left huκ_pos.le (div_pos (by norm_num) hδ0) hA1_le'
              _ = δ * uκ / 1500 := by dsimp only [A1]; rw [div_div_eq_mul_div, mul_comm uκ δ]
              _ ≤ (r : ℝ) * δ * uκ / 1500 :=
                  div_le_div_of_nonneg_right
                    (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hr1)
                    (by norm_num)
  have hexp_comb : 1 - ε / 2 ≤ (r : ℝ) * δ + c0 := by
    have h1 : (1 - 2 * δ) * (1 - ((r : ℝ) + 3) * δ) ≤ c0 :=
      mul_le_mul_of_nonneg_left hα_r (by linarith)
    have h2 : (r : ℝ) * δ + (1 - 2 * δ) * (1 - ((r : ℝ) + 3) * δ) =
        1 - 5 * δ + 2 * ((r : ℝ) + 3) * δ ^ 2 := by ring
    have h3 : 0 ≤ 2 * ((r : ℝ) + 3) * δ ^ 2 := by positivity
    have h5d : 5 * δ = ε / 2 := by dsimp only [δ]; ring
    linarith
  calc _ ≤ (∑ S ∈ sliceR, qF S) * (2 * (uκ / A2) ^ (-c0 * u)) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_sl
    _ ≤ (uκ / A2) ^ (-((r : ℝ) * δ) * u) * (2 * (uκ / A2) ^ (-c0 * u)) :=
        mul_le_mul_of_nonneg_right hq_sl (by positivity)
    _ = 2 * (uκ / A2) ^ (-(((r : ℝ) * δ + c0) * u)) := by
        rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
          ← Real.rpow_add (div_pos huκ_pos hA2_pos)]; congr 2; ring
    _ ≤ 2 * (uκ / A2) ^ (-(1 - ε / 2) * u) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)) (by norm_num)

/-- Absorption of the `2 K_sl + 3` slice factor into `(u_κ / A)^(-(1 - ε) u)`. -/
private lemma tenenbaum_absorb_slices {ε u uκ A2 A : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA2_pos : 0 < A2) (hA_pos : 0 < A)
    (hA2_le_A : A2 ≤ A) (huκ_3A2 : 3 * A2 ≤ uκ) (huA : A ≤ uκ)
    (hA_d2 : 4 / (ε / 10) ^ 2 ≤ A) (hu_ge : uκ ≤ u) :
    let K_sl : ℕ := ⌊(1 - 3 * (ε / 10)) / (ε / 10)⌋₊ + 1
    (2 * (K_sl : ℝ) + 3) * (uκ / A2) ^ (-(1 - ε / 2) * u) ≤
      (uκ / A) ^ (-(1 - ε) * u) := by
  intro K_sl
  have hδ0 : 0 < ε / 10 := by linarith
  have hK_le : 2 * (K_sl : ℝ) + 3 ≤ 25 / ε := by
    have hfl : ((⌊(1 - 3 * (ε / 10)) / (ε / 10)⌋₊ : ℕ) : ℝ) ≤
        (1 - 3 * (ε / 10)) / (ε / 10) := Nat.floor_le (div_nonneg (by linarith) hδ0.le)
    have h1 : (1 - 3 * (ε / 10)) / (ε / 10) ≤ 10 / ε := by
      rw [div_le_div_iff₀ hδ0 hε0]; nlinarith
    have h2 : (5 : ℝ) ≤ 5 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hKc : (K_sl : ℝ) = ((⌊(1 - 3 * (ε / 10)) / (ε / 10)⌋₊ : ℕ) : ℝ) + 1 := by
      dsimp only [K_sl]; push_cast; rfl
    linarith [show 2 * (10 / ε) + 5 / ε = 25 / ε by ring]
  have hdiv_pos : 0 < uκ / A2 := div_pos (by linarith) hA2_pos
  have hexp_abs : 25 / ε ≤ (uκ / A2) ^ ((ε / 2) * u) := by
    have h3 : (3 : ℝ) ≤ uκ / A2 := (le_div_iff₀ hA2_pos).mpr (by linarith)
    have hlog3 : (1 : ℝ) ≤ Real.log (uκ / A2) :=
      (Real.le_log_iff_exp_le hdiv_pos).mpr (exp_one_lt.le.trans (by linarith))
    have hu_lb : 400 / ε ^ 2 ≤ u := by
      have : 400 / ε ^ 2 = 4 / (ε / 10) ^ 2 := by ring
      linarith
    have heu : 25 / ε ≤ (ε / 2) * u := by
      calc 25 / ε ≤ (ε / 2) * (400 / ε ^ 2) := by
            rw [show (ε / 2) * (400 / ε ^ 2) = 200 / ε by field_simp; ring]
            exact div_le_div_of_nonneg_right (by norm_num) hε0.le
        _ ≤ (ε / 2) * u := mul_le_mul_of_nonneg_left hu_lb (by linarith)
    calc 25 / ε ≤ Real.exp (25 / ε) := by
          have := Real.add_one_le_exp (25 / ε); linarith
      _ ≤ Real.exp (Real.log (uκ / A2) * ((ε / 2) * u)) :=
          Real.exp_le_exp.mpr (heu.trans
            (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hlog3))
      _ = (uκ / A2) ^ ((ε / 2) * u) := (Real.rpow_def_of_pos hdiv_pos _).symm
  have hu_nn : 0 ≤ u := by linarith
  calc (2 * (K_sl : ℝ) + 3) * (uκ / A2) ^ (-(1 - ε / 2) * u)
      ≤ (uκ / A2) ^ ((ε / 2) * u) * (uκ / A2) ^ (-(1 - ε / 2) * u) :=
        mul_le_mul_of_nonneg_right (hK_le.trans hexp_abs) (Real.rpow_nonneg hdiv_pos.le _)
    _ = (uκ / A2) ^ (-(1 - ε) * u) := by
        rw [← Real.rpow_add hdiv_pos]; congr 1; ring
    _ ≤ (uκ / A) ^ (-(1 - ε) * u) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hA_pos)
          (div_le_div_of_nonneg_left (by linarith) hA2_pos hA2_le_A)
          (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (by linarith) hu_nn))

/-- Small-`log y` CRT regime and remainder condition for `sieveTV_le_tenenbaum_uniform`. -/
private lemma tenenbaum_small_logy_and_hr2 {ε y x A : ℝ} {κ : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 1 ≤ κ) (hy : 2 ≤ y) (hyx : y ≤ x)
    (hA_exp : 6 * Real.exp (8 / Real.sqrt ε) / ε ≤ A)
    (hA_d2 : 4 / (ε / 10) ^ 2 ≤ A)
    (huA : A ≤ Real.log x / ((κ : ℝ) * Real.log y)) :
    (Real.log y < 8 / Real.sqrt ε → (2 * (4 : ℝ) ^ y) / x ≤ x ^ (-1 + ε)) ∧
    (8 / Real.sqrt ε ≤ Real.log y →
      1 / ((Real.log x / ((κ : ℝ) * Real.log y)) * Real.log y) +
        43 / (Real.log x / ((κ : ℝ) * Real.log y)) + 2 / (Real.log y) ^ 2 ≤ ε / 2) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hlx_eq : Real.log x = (κ : ℝ) * uκ * Real.log y := by dsimp only [uκ]; field_simp
  let L0 : ℝ := 8 / Real.sqrt ε
  have hL0_pos : 0 < L0 := div_pos (by norm_num) (Real.sqrt_pos.mpr hε0)
  refine ⟨fun hly_lt => ?_, fun hly_ge => ?_⟩
  · have hy_lt : y < Real.exp L0 := (Real.log_lt_iff_lt_exp (by linarith)).mp hly_lt
    have hlog_lhs : Real.log (2 * (4 : ℝ) ^ y) ≤ ε * Real.log x := by
      have h1 : Real.log (2 * (4 : ℝ) ^ y) ≤ 4 * Real.exp L0 := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_rpow (by norm_num)]
        have hl2 : Real.log 2 < 1 :=
          (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_one_ge])
        have hl4 : Real.log 4 < 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        have hyl : y * Real.log 4 ≤ 2 * Real.exp L0 := by nlinarith [Real.exp_pos L0]
        linarith [Real.one_le_exp hL0_pos.le]
      have h2 : 6 * Real.exp L0 ≤ A * ε := (div_le_iff₀ hε0).mp hA_exp
      have hly2 : (2 / 3 : ℝ) ≤ Real.log y :=
        log_two_gt.le.trans (Real.log_le_log (by norm_num) hy)
      have hlx_lb : (2 / 3 : ℝ) * A ≤ Real.log x := by
        have hku : A ≤ (κ : ℝ) * uκ :=
          huA.trans (le_mul_of_one_le_left
            (lt_of_lt_of_le (by positivity) (hA_exp.trans huA)).le hκr)
        have hA_nn : 0 ≤ A := (by positivity : (0 : ℝ) < 6 * Real.exp L0 / ε).le.trans hA_exp
        rw [hlx_eq]; linarith [mul_le_mul hku hly2 (by norm_num) (hA_nn.trans hku)]
      nlinarith
    have hle_xε : 2 * (4 : ℝ) ^ y ≤ x ^ ε := by
      rw [← Real.exp_log (show 0 < 2 * (4 : ℝ) ^ y by positivity),
        Real.rpow_def_of_pos (show 0 < x by linarith), mul_comm (Real.log x) ε]
      exact Real.exp_le_exp.mpr hlog_lhs
    calc (2 * (4 : ℝ) ^ y) / x ≤ x ^ ε / x :=
          div_le_div_of_nonneg_right hle_xε (by linarith)
      _ = x ^ (-1 + ε) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]
          congr 1; ring
  · have ha_eps : 400 / ε ≤ uκ :=
      ((show 400 / ε ≤ 4 / (ε / 10) ^ 2 by
        rw [show 4 / (ε / 10) ^ 2 = 400 / ε ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hε0 2)
          (by nlinarith)).trans hA_d2).trans huA
    have huκ_pos : 0 < uκ := lt_of_lt_of_le (div_pos (by norm_num) hε0) ha_eps
    have hly1 : 1 ≤ Real.log y :=
      ((one_le_div (Real.sqrt_pos.mpr hε0)).mpr
        ((Real.sqrt_le_one.mpr hε1.le).trans (by norm_num))).trans hly_ge
    have h1 : 1 / (uκ * Real.log y) ≤ ε / 400 :=
      (one_div_le_one_div_of_le (div_pos (by norm_num) hε0)
        (ha_eps.trans (le_mul_of_one_le_right huκ_pos.le hly1))).trans
        (le_of_eq (one_div_div _ _))
    have h2 : 43 / uκ ≤ (43 / 400 : ℝ) * ε :=
      (div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hε0) ha_eps).trans
        (le_of_eq (by field_simp))
    have h3 : 2 / (Real.log y) ^ 2 ≤ ε / 32 := by
      have hL02 : L0 ^ 2 = 64 / ε := by
        dsimp only [L0]; rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
      exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hL0_pos 2)
        (pow_le_pow_left₀ hL0_pos.le hly_ge 2)).trans
        (le_of_eq (by rw [hL02]; field_simp; ring))
    linarith

/-- All-`κ`-uniform Tenenbaum-sharp total variation upper bound for any `κ`-dimensional
local residue-partition model: for every `ε ∈ (0, 1)`, there exists `A ≥ 1` depending
only on `ε` such that `M.sieveTV x ≤ (u_κ / A)^(-(1 - ε) u) + x^(-1 + ε)` for all
`κ ≥ 1`, all `2 ≤ y ≤ x`, and all models `M` whenever `u_κ ≥ A`. -/
theorem LocalSieveModel.sieveTV_le_tenenbaum_uniform {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (y : ℝ) (M : LocalSieveModel y κ) (x : ℝ),
        2 ≤ y → y ≤ x →
        A ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        M.sieveTV x ≤
          (Real.log x / ((κ : ℝ) * Real.log y * A)) ^
            (-(1 - ε) * (Real.log x / Real.log y)) +
          x ^ (-1 + ε) := by
  let δ : ℝ := ε / 10
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < (1 / 10 : ℝ) := by dsimp only [δ]; linarith
  let L0 : ℝ := 8 / Real.sqrt ε
  let A0 : ℝ := 16 * (Real.log (1 / (ε / 40)) + 17) / δ
  let A1 : ℝ := 1500 / δ
  obtain ⟨A2, hA0_le, hA1_le, hA2_ge⟩ :
      ∃ A2 : ℝ, A0 ≤ A2 ∧ A1 ≤ A2 ∧ 11000 ≤ A2 :=
    ⟨max (max A0 A1) 11000, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨A, hA_3A2, hA_exp, hA_d2, hA_12k⟩ :
      ∃ A : ℝ, 3 * A2 ≤ A ∧ 6 * Real.exp L0 / ε ≤ A ∧ 4 / δ ^ 2 ≤ A ∧ 12000 ≤ A :=
    ⟨max (max (3 * A2) (6 * Real.exp L0 / ε)) (max (4 / δ ^ 2) 12000),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨A, by linarith, ?_⟩
  intro κ hκ y M x hy hyx huA
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hx2 : 2 ≤ x := le_trans hy hyx
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by dsimp only [u, uκ]; field_simp
  have hu_ge_uκ : uκ ≤ u := by
    rw [hu_eq]; exact le_mul_of_one_le_left (by linarith) hκr
  rw [show Real.log x / ((κ : ℝ) * Real.log y * A) = uκ / A by dsimp only [uκ]; rw [div_div]]
  by_cases hly_lt : Real.log y < L0
  · have hdiv := (tenenbaum_small_logy_and_hr2 hε0 hε1 hκ hy hyx hA_exp hA_d2 huA).1 hly_lt
    have hcrt := sieveTV_le_primorial_div M hy hyx
    have hnn1 : 0 ≤ (uκ / A) ^ (-(1 - ε) * u) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    linarith [hcrt.trans hdiv]
  · have hly_ge : L0 ≤ Real.log y := not_lt.mp hly_lt
    have hly3 : 3 ≤ Real.log y :=
      (show (3 : ℝ) ≤ L0 by
        dsimp only [L0]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]
        linarith [Real.sqrt_le_one.mpr hε1.le]).trans hly_ge
    let P_S : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => p ≤ 2 * κ)
    let P_L : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => 2 * κ < p)
    let DS : ℝ := ∏ p ∈ P_S, (p : ℝ)
    have hd2A : 4 ≤ δ ^ 2 * A := by
      have := (div_le_iff₀ (pow_pos hδ0 2)).mp hA_d2; linarith
    have huκ_3A2 : 3 * A2 ≤ uκ := hA_3A2.trans huA
    have hd2u : 4 ≤ δ ^ 2 * u :=
      hd2A.trans (mul_le_mul_of_nonneg_left (huA.trans hu_ge_uκ) (sq_nonneg δ))
    have hDS_le : DS ≤ x ^ (δ / 2) := by
      refine (small_primes_prod_le_exp y κ).trans ?_
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      refine Real.exp_le_exp.mpr ?_
      have hlx : Real.log x = (κ : ℝ) * (uκ * Real.log y) := by
        dsimp only [uκ]; field_simp
      have hdA : 1 ≤ δ * uκ := by
        have h1 : 4 ≤ δ * (δ * uκ) := by
          rw [← mul_assoc, ← sq]
          exact hd2A.trans (mul_le_mul_of_nonneg_left huA (sq_nonneg δ))
        exact (by norm_num : (1 : ℝ) ≤ 4).trans
          (h1.trans (mul_le_of_le_one_left (mul_nonneg hδ0.le (by linarith)) (by linarith)))
      have h4 : 3 ≤ (δ / 2) * (uκ * Real.log y) := by
        calc (3 : ℝ) ≤ 3 * (δ * uκ) := by linarith
          _ = (δ / 2) * (uκ * 6) := by ring
          _ ≤ (δ / 2) * (uκ * Real.log y) := by
              have hly6 : 6 ≤ Real.log y :=
                (show (6 : ℝ) ≤ L0 by
                  dsimp only [L0]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]
                  linarith [Real.sqrt_le_one.mpr hε1.le]).trans hly_ge
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hly6 (by linarith)) (by linarith)
      rw [hlx]; nlinarith
    let D : ℝ := x ^ (1 - (3 / 2 : ℝ) * δ)
    let K_sl : ℕ := ⌊(1 - 3 * δ) / δ⌋₊ + 1
    let sliceSet : ℕ → Finset (Finset ℕ) := fun r =>
      P_L.powerset.filter (fun S : Finset ℕ =>
        (if r = 0 then (0 : ℝ) else x ^ ((r : ℝ) * δ)) < (∏ p ∈ S, (p : ℝ)) ∧
          (∏ p ∈ S, (p : ℝ)) ≤ x ^ (min (((r + 1 : ℕ) : ℝ) * δ) (1 - 3 * δ)))
    rcases tenenbaum_slice_partition P_L (Finset.filter_subset _ _) hx2 hδ0 hδ1 with
      ⟨hlow_part, hslice_disj⟩
    have htail : ∑ S ∈ P_L.powerset.filter
        (fun S : Finset ℕ => x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)),
        ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
          max (M.modLaw σ - M.empLaw x σ) 0 ≤
        (uκ / A2) ^ (-(1 - ε / 2) * u) := by
      have h1500 : (1500 : ℝ) ≤ (1 - 3 * δ) * uκ := by
        have h1 : (1500 : ℝ) = δ * A1 := by dsimp only [A1]; rw [mul_div_cancel₀ _ hδ0.ne']
        have h2 : A1 ≤ uκ := hA1_le.trans (by linarith)
        exact (h1.trans_le (mul_le_mul_of_nonneg_left h2 hδ0.le)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hrk := rankin_tail_le M hκ hy hyx (by linarith : 0 < 1 - 3 * δ)
        P_L (Finset.filter_subset _ _) h1500
      have hu_nn : 0 ≤ u := by linarith
      calc _ ≤ ((1 - 3 * δ) * uκ / 1500) ^ (-(1 - 3 * δ) * u) :=
            (Finset.sum_le_sum fun S hS =>
              slice_sum_le_qF M S (Finset.mem_filter.mp hS).1).trans hrk
        _ ≤ (uκ / A2) ^ (-(1 - 3 * δ) * u) := by
            refine Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) (by linarith)) ?_
              (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (by linarith) hu_nn))
            calc uκ / A2 ≤ uκ / A1 :=
                  div_le_div_of_nonneg_left (by linarith) (div_pos (by norm_num) hδ0) hA1_le
              _ = δ * uκ / 1500 := by dsimp only [A1]; rw [div_div_eq_mul_div, mul_comm uκ δ]
              _ ≤ (1 - 3 * δ) * uκ / 1500 :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by norm_num)
        _ ≤ (uκ / A2) ^ (-(1 - ε / 2) * u) := by
            have hdc : 1 - ε / 2 ≤ 1 - 3 * δ := by dsimp only [δ]; linarith
            exact Real.rpow_le_rpow_of_exponent_le
              ((one_le_div (by linarith)).mpr (by linarith))
              (by linarith [mul_le_mul_of_nonneg_right hdc hu_nn])
    have hr2 : 1 / (uκ * Real.log y) + 43 / uκ + 2 / (Real.log y) ^ 2 ≤ ε / 2 :=
      (tenenbaum_small_logy_and_hr2 hε0 hε1 hκ hy hyx hA_exp hA_d2 huA).2 hly_ge
    have h6beta : 6 / ((3 / 2 : ℝ) * δ) ≤ uκ := by
      rw [show 6 / ((3 / 2 : ℝ) * δ) = 4 / δ by ring]
      have hd_sq : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ0.le (by linarith)
      exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ0 2) hd_sq).trans
        (hA_d2.trans huA)
    rcases smooth_remainder_split hκ hy hyx (by linarith : 0 < (3 / 2 : ℝ) * δ)
        (by linarith) (by linarith : 0 < ε / 2) (by linarith) hly3
        (hA_12k.trans huA) h6beta hr2 with
      ⟨lam, hlam0, hlam1, ht, hsplit_le⟩
    have hrem_tot : (DS / (⌊x⌋₊ : ℝ)) * ∑ S ∈ P_L.powerset,
        ∑ E ∈ (P_L \ S).powerset.filter
            (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
          (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) ≤
        2 * (uκ / A2) ^ (-(1 - ε / 2) * u) + x ^ (-1 + ε) := by
      have h1 := (smooth_remainder_le M hy hyx hlam0 hlam1 ht
        (Real.one_le_rpow (by linarith) (by linarith : 0 ≤ 1 - (3 / 2 : ℝ) * δ))).trans
        hsplit_le
      rw [show (-1 : ℝ) + 2 * (ε / 2) = -1 + ε by ring,
        show Real.log x / ((κ : ℝ) * Real.log y * 11000) = uκ / 11000 by
          dsimp only [uκ]; rw [div_div]] at h1
      have hu_nn : 0 ≤ u := by linarith
      have hcmp1 : (uκ / 11000) ^ (-(1 - (3 / 2 : ℝ) * δ) * u) ≤
          (uκ / A2) ^ (-(1 - (3 / 2 : ℝ) * δ) * u) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) (by linarith))
          (div_le_div_of_nonneg_left (by linarith) (by norm_num) hA2_ge)
          (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (by linarith) hu_nn))
      have hcmp2 : (uκ / A2) ^ (-(1 - (3 / 2 : ℝ) * δ) * u) ≤
          (uκ / A2) ^ (-(1 - ε / 2) * u) := by
        have hdc : 1 - ε / 2 ≤ 1 - (3 / 2 : ℝ) * δ := by dsimp only [δ]; linarith
        exact Real.rpow_le_rpow_of_exponent_le
          ((one_le_div (by linarith)).mpr (by linarith))
          (by linarith [mul_le_mul_of_nonneg_right hdc hu_nn])
      exact h1.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hcmp1.trans hcmp2) (by norm_num)) le_rfl)
    have hsum_low : ∑ S ∈ P_L.powerset.filter
        (fun S : Finset ℕ => ¬x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)),
        ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
          max (M.modLaw σ - M.empLaw x σ) 0 ≤
        (2 * (K_sl : ℝ)) * (uκ / A2) ^ (-(1 - ε / 2) * u) +
        (DS / (⌊x⌋₊ : ℝ)) * ∑ S ∈ P_L.powerset,
          ∑ E ∈ (P_L \ S).powerset.filter
              (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
            (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) := by
      have hdiff_sum : ∑ S ∈ P_L.powerset.filter
          (fun S : Finset ℕ => ¬x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)),
          (∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
              P_L.filter (fun p : ℕ =>
                ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
            max (M.modLaw σ - M.empLaw x σ) 0 -
          (DS / (⌊x⌋₊ : ℝ)) * ∑ E ∈ (P_L \ S).powerset.filter
              (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
            (∏ p ∈ S ∪ E, (activeCard M p : ℝ))) ≤
          (2 * (K_sl : ℝ)) * (uκ / A2) ^ (-(1 - ε / 2) * u) := by
        rw [hlow_part, Finset.sum_biUnion hslice_disj]
        calc _ ≤ ∑ _r ∈ Finset.range K_sl, 2 * (uκ / A2) ^ (-(1 - ε / 2) * u) :=
              Finset.sum_le_sum fun r _ =>
                tenenbaum_single_slice_le M hε0 hε1 hκ hy hyx hA0_le hA1_le hA2_ge
                  huκ_3A2 hd2u hDS_le r
          _ = (2 * (K_sl : ℝ)) * (uκ / A2) ^ (-(1 - ε / 2) * u) := by simp; ring
      rw [Finset.sum_sub_distrib] at hdiff_sum
      have hrem_sub : ∑ S ∈ P_L.powerset.filter
          (fun S : Finset ℕ => ¬x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)),
          (DS / (⌊x⌋₊ : ℝ)) * ∑ E ∈ (P_L \ S).powerset.filter
              (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
            (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) ≤
          (DS / (⌊x⌋₊ : ℝ)) * ∑ S ∈ P_L.powerset,
            ∑ E ∈ (P_L \ S).powerset.filter
                (fun E : Finset ℕ => DS * (∏ p ∈ S ∪ E, (p : ℝ)) ≤ D),
              (∏ p ∈ S ∪ E, (activeCard M p : ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ =>
              finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
          (div_nonneg (finset_prod_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
            (Nat.cast_nonneg _))
      linarith
    have habsorb := tenenbaum_absorb_slices hε0 hε1 (by linarith) (by linarith)
      (by linarith) huκ_3A2 huA hA_d2 hu_ge_uκ
    have hpart : M.sieveTV x = ∑ S ∈ P_L.powerset,
        ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
          P_L.filter (fun p : ℕ =>
            ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
          max (M.modLaw σ - M.empLaw x σ) 0 := sieveTV_partition_large M (by linarith)
    rw [hpart, ← Finset.sum_filter_add_sum_filter_not P_L.powerset
      (fun S : Finset ℕ => x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ))]
    have hlow2 : ∑ S ∈ P_L.powerset.filter
          (fun S : Finset ℕ => ¬x ^ (1 - 3 * δ) < ∏ p ∈ S, (p : ℝ)),
          ∑ σ ∈ Finset.univ.filter (fun σ : M.Outcome =>
            P_L.filter (fun p : ℕ =>
              ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ M.zero p) = S),
            max (M.modLaw σ - M.empLaw x σ) 0 ≤
        (2 * (K_sl : ℝ)) * (uκ / A2) ^ (-(1 - ε / 2) * u) +
          (2 * (uκ / A2) ^ (-(1 - ε / 2) * u) + x ^ (-1 + ε)) :=
      hsum_low.trans (add_le_add le_rfl hrem_tot)
    refine (add_le_add htail hlow2).trans ?_
    exact (le_of_eq (by ring :
      (uκ / A2) ^ (-(1 - ε / 2) * u) +
        ((2 * (K_sl : ℝ)) * (uκ / A2) ^ (-(1 - ε / 2) * u) +
          (2 * (uκ / A2) ^ (-(1 - ε / 2) * u) + x ^ (-1 + ε))) =
      (2 * (K_sl : ℝ) + 3) * (uκ / A2) ^ (-(1 - ε / 2) * u) + x ^ (-1 + ε))).trans
      (add_le_add habsorb le_rfl)

/-- All-`κ`-uniform Tenenbaum-sharp total variation upper bound for Helfgott's higher-
dimensional Kubilius model: for every `ε ∈ (0, 1)`, there exists `A ≥ 1` depending only
on `ε` such that `kubiliusTV x y a ≤ (u_κ / A)^(-(1 - ε) u) + x^(-1 + ε)` for all
`κ ≥ 1`, all `a : Fin κ → ℤ`, and all `2 ≤ y ≤ x` with `u_κ ≥ A`. -/
theorem kubiliusTV_le_tenenbaum_uniform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        A ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        kubiliusTV x y a ≤
          (Real.log x / ((κ : ℝ) * Real.log y * A)) ^
            (-(1 - ε) * (Real.log x / Real.log y)) +
          x ^ (-1 + ε) := by
  rcases LocalSieveModel.sieveTV_le_tenenbaum_uniform hε0 hε1 with ⟨A, hA1, hA⟩
  exact ⟨A, hA1, fun κ hκ a x y hy hyx hu => hA κ hκ y (shiftModel y a) x hy hyx hu⟩

/-- Explicit unconditional `O(exp (-c u_κ))` upper bound across all `κ ≥ 1`, `a`, and
`2 ≤ y ≤ x` (Helfgott's first question). -/
theorem kubiliusTV_le_exp_uKappa {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    kubiliusTV x y a ≤
      Real.exp 3300 * Real.exp (-(Real.log x / ((κ : ℝ) * Real.log y)) / 10) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  by_cases hbig : (33000 : ℝ) ≤ uκ
  · have hexp1 := kubiliusTV_le_explicit hκ a hy hyx (by linarith)
    rw [show Real.log x / ((κ : ℝ) * Real.log y * 11000) = uκ / 11000 by
      simp only [uκ, div_div]] at hexp1
    have hbase : Real.exp 1 ≤ uκ / 11000 := exp_one_lt.le.trans (by linarith)
    have hu_ge : uκ ≤ u := by rw [hu_eq]; nlinarith
    have ht1 : (uκ / 11000) ^ (-u / 10) ≤ Real.exp (-uκ / 10) := by
      calc (uκ / 11000) ^ (-u / 10)
          ≤ (Real.exp 1) ^ (-u / 10) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1) hbase (by linarith)
        _ = Real.exp (-u / 10) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        _ ≤ Real.exp (-uκ / 10) := Real.exp_le_exp.mpr (by linarith)
    have ht2 : x ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-uκ / 10) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      refine Real.exp_le_exp.mpr ?_
      have hlx : Real.log x = (κ : ℝ) * uκ * Real.log y := by
        simp only [uκ]; field_simp
      have hly2 : (2 / 3 : ℝ) ≤ Real.log y :=
        log_two_gt.le.trans (Real.log_le_log (by norm_num) hy)
      have h1 : uκ * (2 / 3 : ℝ) ≤ uκ * Real.log y :=
        mul_le_mul_of_nonneg_left hly2 (by linarith)
      nlinarith
    have h6 : (6 : ℝ) ≤ Real.exp 3300 := by
      have := Real.add_one_le_exp (3300 : ℝ); linarith
    nlinarith [Real.exp_pos (-uκ / 10)]
  · exact (sieveTV_le_one (shiftModel y a) (by linarith)).trans
      (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))

/-- Explicit unconditional `exp (3300 κ) * (exp (-u / 10) + x^(-1 / 10))` bound across
all `κ ≥ 1`, `a`, and `2 ≤ y ≤ x`, eliminating the spurious `(log y)^κ` factor from the
naive Brun fundamental lemma with optimal `exp (Θ(κ))` dependence. -/
theorem kubiliusTV_le_exp_kappa_mul_exp_u {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    kubiliusTV x y a ≤
      Real.exp (3300 * (κ : ℝ)) *
        (Real.exp (-(Real.log x / Real.log y) / 10) + x ^ (-(1 / 10 : ℝ))) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  by_cases hbig : (33000 : ℝ) ≤ uκ
  · have hexp1 := kubiliusTV_le_explicit hκ a hy hyx (by linarith)
    rw [show Real.log x / ((κ : ℝ) * Real.log y * 11000) = uκ / 11000 by
      simp only [uκ, div_div]] at hexp1
    have hbase : Real.exp 1 ≤ uκ / 11000 := exp_one_lt.le.trans (by linarith)
    have ht1 : (uκ / 11000) ^ (-u / 10) ≤ Real.exp (-u / 10) := by
      calc (uκ / 11000) ^ (-u / 10)
          ≤ (Real.exp 1) ^ (-u / 10) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1) hbase (by rw [hu_eq]; nlinarith)
        _ = Real.exp (-u / 10) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    have ht2 : x ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : (5 : ℝ) ≤ Real.exp (3300 * (κ : ℝ)) := by
      have := Real.add_one_le_exp (3300 * (κ : ℝ)); linarith
    have hx0 : 0 < x ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith [Real.exp_pos (-u / 10)]
  · have htv1 : kubiliusTV x y a ≤ 1 := sieveTV_le_one (shiftModel y a) (by linarith)
    have hu_lt : u < 33000 * (κ : ℝ) := by rw [hu_eq]; nlinarith
    have h2 : (1 : ℝ) ≤ Real.exp (3300 * (κ : ℝ)) * Real.exp (-u / 10) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact (htv1.trans h2).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)

/-- Unconditional all-`κ`-uniform `O(u_κ^(-c u_κ) + x^(-c))` upper bound with `c = 1 / 20`
(Helfgott's second question). -/
theorem kubiliusTV_le_superexp_uKappa :
    ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / ((κ : ℝ) * Real.log y)) ^
              (-(1 / 20 : ℝ) * (Real.log x / ((κ : ℝ) * Real.log y))) +
            x ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨U0, hU0_1, hU0_12k, hU0_sq⟩ :
      ∃ U0 : ℝ, 1 ≤ U0 ∧ 12000 ≤ U0 ∧ (11000 : ℝ) ^ 2 ≤ U0 :=
    ⟨200000000, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hC5, hCU⟩ : ∃ C : ℝ, 0 < C ∧ 5 ≤ C ∧ U0 ^ (U0 / 20) ≤ C :=
    ⟨max 5 (U0 ^ (U0 / 20)), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      le_max_left _ _, le_max_right _ _⟩
  refine ⟨C, hC0, ?_⟩
  intro κ hκ a x y hy hyx
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  have huκ_pos : 0 < uκ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hx_nn : 0 ≤ x ^ (-(1 / 20 : ℝ)) := Real.rpow_nonneg (by linarith) _
  by_cases hbig : U0 ≤ uκ
  · have hexp1 := kubiliusTV_le_explicit hκ a hy hyx (hU0_12k.trans hbig)
    rw [show Real.log x / ((κ : ℝ) * Real.log y * 11000) = uκ / 11000 by
      simp only [uκ, div_div]] at hexp1
    have hsq : uκ ^ (1 / 2 : ℝ) ≤ uκ / 11000 := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : (11000 : ℝ) ^ 2 ≤ uκ := hU0_sq.trans hbig
      have hsq' : (11000 * Real.sqrt uκ) ^ 2 ≤ uκ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt huκ_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg uκ]
    have hu_ge : uκ ≤ u := by rw [hu_eq]; nlinarith
    have ht1 : (uκ / 11000) ^ (-u / 10) ≤ uκ ^ (-(1 / 20 : ℝ) * uκ) := by
      calc (uκ / 11000) ^ (-u / 10)
          ≤ (uκ ^ (1 / 2 : ℝ)) ^ (-u / 10) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        _ = uκ ^ (-(1 / 20 : ℝ) * u) := by
            rw [← Real.rpow_mul huκ_pos.le]; congr 1; ring
        _ ≤ uκ ^ (-(1 / 20 : ℝ) * uκ) :=
            Real.rpow_le_rpow_of_exponent_le (hU0_1.trans hbig) (by linarith)
    have ht2 : x ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1_nn : 0 ≤ uκ ^ (-(1 / 20 : ℝ) * uκ) := by positivity
    nlinarith
  · have htv1 : kubiliusTV x y a ≤ 1 := sieveTV_le_one (shiftModel y a) (by linarith)
    by_cases hge1 : 1 ≤ uκ
    · have hbig' : uκ ≤ U0 := le_of_not_ge hbig
      have h1 : uκ ^ ((1 / 20 : ℝ) * uκ) ≤ C :=
        ((Real.rpow_le_rpow (by linarith) hbig' (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hU0_1 (by linarith))).trans hCU
      have h2 : (1 : ℝ) ≤ C * uκ ^ (-(1 / 20 : ℝ) * uκ) := by
        calc (1 : ℝ) = uκ ^ ((1 / 20 : ℝ) * uκ) * uκ ^ (-(1 / 20 : ℝ) * uκ) := by
              rw [← Real.rpow_add huκ_pos]; simp
          _ ≤ C * uκ ^ (-(1 / 20 : ℝ) * uκ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      exact (htv1.trans h2).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hx_nn) hC0.le)
    · have h1 : (1 : ℝ) ≤ uκ ^ (-(1 / 20 : ℝ) * uκ) := by
        rw [Real.rpow_def_of_pos huκ_pos]
        exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
          (Real.log_nonpos huκ_pos.le (not_le.mp hge1).le) (by linarith))
      nlinarith

/-- Fixed-dimension Tenenbaum asymptotic bound: for every fixed `κ ≥ 1` and `ε ∈ (0, 1)`,
`kubiliusTV x y a = O_{κ, ε}(u^(-(1 - ε) u) + x^(-1 + ε))` uniformly in `a` and
`2 ≤ y ≤ x`. -/
theorem kubiliusTV_le_fixed_kappa_tenenbaum {κ : ℕ} (hκ : 1 ≤ κ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / Real.log y) ^
              (-(1 - ε) * (Real.log x / Real.log y)) +
            x ^ (-1 + ε)) := by
  rcases kubiliusTV_le_tenenbaum_uniform (show 0 < ε / 2 by linarith)
      (show ε / 2 < 1 by linarith) with ⟨A, hA1, hA⟩
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  let U0 : ℝ := max ((κ : ℝ) * A) (((κ : ℝ) * A) ^ (2 / ε))
  have hU0_ge1 : 1 ≤ U0 := (one_le_mul_of_one_le_of_one_le hκr hA1).trans (le_max_left _ _)
  let C : ℝ := max 1 (U0 ^ U0)
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro a x y hy hyx
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set u := Real.log x / Real.log y
  have hu1 : 1 ≤ u := (one_le_div hly).mpr (Real.log_le_log (by linarith) hyx)
  by_cases hbig : U0 ≤ u
  · have huA : A ≤ Real.log x / ((κ : ℝ) * Real.log y) := by
      rw [show Real.log x / ((κ : ℝ) * Real.log y) = u / (κ : ℝ) by
        simp only [u]; field_simp]
      exact (le_div_iff₀' (by linarith)).mpr ((le_max_left _ _).trans hbig)
    have hmain := hA κ hκ a x y hy hyx huA
    rw [show Real.log x / ((κ : ℝ) * Real.log y * A) = u / ((κ : ℝ) * A) by
      simp only [u]; field_simp] at hmain
    have hpow_kA : (κ : ℝ) * A ≤ u ^ (ε / 2) := by
      calc (κ : ℝ) * A = (((κ : ℝ) * A) ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul (by positivity),
              show (2 / ε) * (ε / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ u ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hbig) (by linarith)
    have hquot : u ^ (1 - ε / 2) ≤ u / ((κ : ℝ) * A) := by
      rw [le_div_iff₀ (by positivity)]
      calc u ^ (1 - ε / 2) * ((κ : ℝ) * A)
          ≤ u ^ (1 - ε / 2) * u ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left hpow_kA (by positivity)
        _ = u := by
            rw [← Real.rpow_add (by linarith), show 1 - ε / 2 + ε / 2 = 1 by ring,
              Real.rpow_one]
    have ht1 : (u / ((κ : ℝ) * A)) ^ (-(1 - ε / 2) * u) ≤ u ^ (-(1 - ε) * u) := by
      calc (u / ((κ : ℝ) * A)) ^ (-(1 - ε / 2) * u)
          ≤ (u ^ (1 - ε / 2)) ^ (-(1 - ε / 2) * u) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hquot (by nlinarith)
        _ = u ^ (-((1 - ε / 2) ^ 2) * u) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ u ^ (-(1 - ε) * u) :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by nlinarith [sq_nonneg (ε / 2)])
    have ht2 : x ^ (-1 + ε / 2) ≤ x ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc kubiliusTV x y a ≤ 1 * (u ^ (-(1 - ε) * u) + x ^ (-1 + ε)) := by linarith
      _ ≤ C * (u ^ (-(1 - ε) * u) + x ^ (-1 + ε)) :=
          mul_le_mul_of_nonneg_right hC1
            (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
  · have htv1 : kubiliusTV x y a ≤ 1 := sieveTV_le_one (shiftModel y a) (by linarith)
    have h1 : u ^ ((1 - ε) * u) ≤ C :=
      ((Real.rpow_le_rpow (by linarith) (le_of_not_ge hbig) (by nlinarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hU0_ge1 (by nlinarith))).trans (le_max_right _ _)
    have h2 : (1 : ℝ) ≤ C * u ^ (-(1 - ε) * u) := by
      calc (1 : ℝ) = u ^ ((1 - ε) * u) * u ^ (-(1 - ε) * u) := by
            rw [← Real.rpow_add (by linarith),
              show (1 - ε) * u + -(1 - ε) * u = 0 by ring, Real.rpow_zero]
        _ ≤ C * u ^ (-(1 - ε) * u) := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (htv1.trans h2).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)) (by linarith))

/-- Affirmative resolution of H. A. Helfgott's MathOverflow Question 371011: establishes
the `κ`-uniform `O(exp (-c u_κ))` and `O(u_κ^(-c u_κ) + x^(-c))` total variation bounds
as well as the fixed-`κ` `(log y)^κ`-free `O_κ(exp (-c u) + x^(-c))` bound across all
integer shifts `a : Fin κ → ℤ` and all `2 ≤ y ≤ x`. -/
theorem mathoverflow_371011 :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * Real.exp (-c * (Real.log x / ((κ : ℝ) * Real.log y)))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / ((κ : ℝ) * Real.log y)) ^
              (-c * (Real.log x / ((κ : ℝ) * Real.log y))) +
            x ^ (-c))) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c))) := by
  refine ⟨⟨Real.exp 3300, 1 / 10, Real.exp_pos _, by norm_num, ?_⟩, ?_, ?_⟩
  · intro κ hκ a x y hy hyx
    rw [show -(1 / 10 : ℝ) * (Real.log x / ((κ : ℝ) * Real.log y)) =
      -(Real.log x / ((κ : ℝ) * Real.log y)) / 10 by ring]
    exact kubiliusTV_le_exp_uKappa hκ a hy hyx
  · rcases kubiliusTV_le_superexp_uKappa with ⟨C, hC, h⟩
    exact ⟨C, 1 / 20, hC, by norm_num, h⟩
  · intro κ hκ
    refine ⟨Real.exp (3300 * (κ : ℝ)), 1 / 10, Real.exp_pos _, by norm_num, ?_⟩
    intro a x y hy hyx
    rw [show -(1 / 10 : ℝ) * (Real.log x / Real.log y) =
      -(Real.log x / Real.log y) / 10 by ring]
    exact kubiliusTV_le_exp_kappa_mul_exp_u hκ a hy hyx

/-! ### Section 5: Sharp `u_κ = 1` phase transition and matching supercritical lower bounds -/

private lemma canonical_shift_large_prime {κ p : ℕ} (hp : Nat.Prime p) (hkp : κ < p) :
    ((Finset.range p).filter
      (fun m => localProfile p (fun i : Fin κ => (i.1 : ℤ)) m ≠ fun _ => false)).card = κ ∧
    ∀ l : Fin κ → Bool, l ≠ (fun _ => false) →
      ((Finset.range p).filter
        (fun m => localProfile p (fun i : Fin κ => (i.1 : ℤ)) m = l)).card ≤ 1 := by
  let a : Fin κ → ℤ := fun i => (i.1 : ℤ)
  have hact_eq : (Finset.range p).filter
      (fun m => localProfile p a m ≠ fun _ => false) = Finset.range κ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmp, hne⟩
      have hex : ∃ i : Fin κ, (p : ℤ) ∣ (m : ℤ) - (i.1 : ℤ) := by
        by_contra hno; apply hne; funext i
        exact if_neg (fun h => hno ⟨i, h⟩)
      rcases hex with ⟨i, k, hk⟩
      have hk0 : k = 0 := by
        have hi : (i.1 : ℤ) < (κ : ℤ) := by exact_mod_cast i.2
        have hkpz : (κ : ℤ) < (p : ℤ) := by exact_mod_cast hkp
        have hmpz : (m : ℤ) < (p : ℤ) := by exact_mod_cast hmp
        have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        nlinarith
      rw [hk0, mul_zero] at hk
      have hmi : m = i.1 := by exact_mod_cast (show (m : ℤ) = (i.1 : ℤ) by linarith)
      exact hmi ▸ i.2
    · intro hmk
      refine ⟨lt_trans hmk hkp, fun heq => ?_⟩
      have hval := congr_fun heq ⟨m, hmk⟩
      simp [localProfile, a] at hval
  refine ⟨by rw [hact_eq, Finset.card_range], fun l hl => ?_⟩
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  have a1 := Finset.mem_filter.mp hm₁
  have a2 := Finset.mem_filter.mp hm₂
  have hex : ∃ i : Fin κ, l i = true := by
    by_contra hno; apply hl; funext i
    cases h : l i with
    | false => rfl
    | true => exact False.elim (hno ⟨i, h⟩)
  rcases hex with ⟨i, hi⟩
  have hd1 : (p : ℤ) ∣ (m₁ : ℤ) - (i.1 : ℤ) := by
    have := a1.2.symm ▸ hi; dsimp only [localProfile, a] at this
    by_contra hnd; rw [if_neg hnd] at this; exact Bool.false_ne_true this
  have hd2 : (p : ℤ) ∣ (m₂ : ℤ) - (i.1 : ℤ) := by
    have := a2.2.symm ▸ hi; dsimp only [localProfile, a] at this
    by_contra hnd; rw [if_neg hnd] at this; exact Bool.false_ne_true this
  rcases unique_residue_mod_prime hp.pos (i.1 : ℤ) with ⟨_, _, huniq⟩
  exact (huniq m₁ ⟨a1.1, hd1⟩).trans (huniq m₂ ⟨a2.1, hd2⟩).symm

private lemma kubiliusTV_ge_event_sub_support {x y δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ)
    {κ : ℕ} (a : Fin κ → ℤ) (E : Finset (SieveOutcome y κ))
    (hatom : ∀ σ ∈ E, kubiliusLaw y a σ ≤ δ) :
    (∑ σ ∈ E, kubiliusLaw y a σ) - x * δ ≤ kubiliusTV x y a := by
  let E0 := E.filter (fun σ => empiricalLaw x y a σ = 0)
  let E1 := E.filter (fun σ => ¬empiricalLaw x y a σ = 0)
  have hpart : ∑ σ ∈ E, kubiliusLaw y a σ =
      ∑ σ ∈ E0, kubiliusLaw y a σ + ∑ σ ∈ E1, kubiliusLaw y a σ :=
    (Finset.sum_filter_add_sum_filter_not E _ _).symm
  have hvar := (kubiliusTV_eq_sup_event hx y a).1 E0
  have hP0 : ∑ σ ∈ E0, empiricalLaw x y a σ = 0 :=
    Finset.sum_eq_zero fun σ hσ => (Finset.mem_filter.mp hσ).2
  have hQ0_nn : 0 ≤ ∑ σ ∈ E0, kubiliusLaw y a σ :=
    Finset.sum_nonneg fun σ _ => modLaw_nonneg (shiftModel y a) σ
  rw [hP0, zero_sub, abs_neg, abs_of_nonneg hQ0_nn] at hvar
  have hcard_E1 : (E1.card : ℝ) ≤ x := by
    have h1 : E1.card ≤ ∑ σ ∈ E1,
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => empiricalProfile y a n = σ)).card := by
      calc E1.card = ∑ _σ ∈ E1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun σ hσ => by
            have hne := (Finset.mem_filter.mp hσ).2
            simp only [empiricalLaw] at hne
            by_contra h0
            have hc0 : ((Finset.Icc 1 ⌊x⌋₊).filter
                (fun n => empiricalProfile y a n = σ)).card = 0 := by omega
            simp [hc0] at hne
    have h2 : ∑ σ ∈ E1, ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => empiricalProfile y a n = σ)).card ≤ ⌊x⌋₊ := by
      rw [← Finset.card_biUnion]
      · refine (Finset.card_le_card fun n hn => ?_).trans (by rw [Nat.card_Icc 1 ⌊x⌋₊]; omega)
        rcases Finset.mem_biUnion.mp hn with ⟨_, _, hnf⟩
        exact (Finset.mem_filter.mp hnf).1
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by linarith))
  have hQ1 : ∑ σ ∈ E1, kubiliusLaw y a σ ≤ x * δ := by
    calc ∑ σ ∈ E1, kubiliusLaw y a σ
        ≤ ∑ _σ ∈ E1, δ := Finset.sum_le_sum fun σ hσ => hatom σ (Finset.filter_subset _ E hσ)
      _ = (E1.card : ℝ) * δ := by simp
      _ ≤ x * δ := mul_le_mul_of_nonneg_right hcard_E1 hδ
  linarith

private lemma canonical_atom_le_inv_prod {y : ℝ} {κ : ℕ} (P1 : Finset ℕ)
    (hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p) (σ : SieveOutcome y κ) :
    kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ ≤
      1 / ∏ p ∈ P1.filter (fun p : ℕ =>
        ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false), (p : ℝ) := by
  let a : Fin κ → ℤ := fun i => (i.1 : ℤ)
  let act := P1.filter (fun p : ℕ =>
    ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)
  let subAct : Finset (primesUpTo y) := Finset.univ.filter (fun p => p.1 ∈ act)
  have hloc_le1 : ∀ p : primesUpTo y,
      (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
        (p.1 : ℝ) ≤ 1 := fun p => by
    rw [div_le_one (by exact_mod_cast (prime_of_mem_primesUpTo p.2).pos)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hloc_act : ∀ p ∈ subAct,
      (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
        (p.1 : ℝ) ≤ 1 / (p.1 : ℝ) := fun p hp => by
    have hpa' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).2
    have hpr := prime_of_mem_primesUpTo p.2
    rcases hpa'.2 with ⟨_, hne⟩
    have hc1 := (canonical_shift_large_prime hpr (hP1 p.1 hpa'.1).2).2 (σ p) hne
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc1) (Nat.cast_nonneg _)
  simp only [kubiliusLaw]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : primesUpTo y => p.1 ∈ act)]
  have hrest : ∏ p ∈ Finset.univ.filter (fun p : primesUpTo y => ¬p.1 ∈ act),
      (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
        (p.1 : ℝ) ≤ 1 :=
    (finset_prod_le _ _ _ (fun _ _ => by positivity) (fun p _ => hloc_le1 p)).trans (by simp)
  have hact_prod : ∏ p ∈ subAct, (1 / (p.1 : ℝ)) = 1 / ∏ q ∈ act, (q : ℝ) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_bij (fun p _ => p.1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (hP1 q (Finset.mem_filter.mp hq).1).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
      (fun _ _ => one_div _)
  calc _ ≤ (∏ p ∈ subAct, (1 / (p.1 : ℝ))) * 1 :=
        mul_le_mul (finset_prod_le _ _ _ (fun _ _ => by positivity) hloc_act) hrest
          (finset_prod_nonneg _ _ fun _ _ => by positivity)
          (finset_prod_nonneg _ _ fun _ _ => by positivity)
    _ = 1 / ∏ q ∈ act, (q : ℝ) := by rw [mul_one, hact_prod]

private lemma canonical_active_subset_prob {y : ℝ} {κ : ℕ} (P1 : Finset ℕ)
    (hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p) (S : Finset ℕ) (hS : S ⊆ P1) :
    ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ =>
      P1.filter (fun p : ℕ =>
        ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false) = S),
      kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ =
    (∏ p ∈ S, ((κ : ℝ) / (p : ℝ))) * (∏ p ∈ P1 \ S, (1 - (κ : ℝ) / (p : ℝ))) := by
  let a : Fin κ → ℤ := fun i => (i.1 : ℤ)
  let z : Fin κ → Bool := fun _ => false
  let R1 : Finset (primesUpTo y) := Finset.univ.filter (fun p => p.1 ∈ P1)
  let Sp : ∀ p : primesUpTo y, Finset (Fin κ → Bool) := fun p =>
    if p.1 ∈ P1 then
      if p.1 ∈ S then Finset.univ.erase z else {z}
    else Finset.univ
  have hpi : Finset.univ.filter (fun σ : SieveOutcome y κ =>
      P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ z) = S) =
      Fintype.piFinset Sp := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hs p => ?_, fun hf => ?_⟩
    · dsimp only [Sp]
      by_cases hp1 : p.1 ∈ P1
      · rw [if_pos hp1]
        by_cases hpS : p.1 ∈ S
        · rw [if_pos hpS]
          rcases (Finset.mem_filter.mp (hs ▸ hpS)).2 with ⟨_, hne⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        · rw [if_neg hpS, Finset.mem_singleton]
          by_contra hne; exact hpS (hs ▸ Finset.mem_filter.mpr ⟨hp1, p.2, hne⟩)
      · rw [if_neg hp1]; exact Finset.mem_univ _
    · ext q; simp only [Finset.mem_filter]
      refine ⟨?_, fun hqS => ?_⟩
      · rintro ⟨hq1, hqy, hne⟩
        have hm := hf ⟨q, hqy⟩
        dsimp only [Sp] at hm; rw [if_pos hq1] at hm
        by_cases hqS : q ∈ S
        · exact hqS
        · rw [if_neg hqS, Finset.mem_singleton] at hm; exact False.elim (hne hm)
      · have hq1 := hS hqS
        have hqy := (hP1 q hq1).1
        have hm := hf ⟨q, hqy⟩
        dsimp only [Sp] at hm; rw [if_pos hq1, if_pos hqS] at hm
        exact ⟨hq1, hqy, (Finset.mem_erase.mp hm).1⟩
  have hps : ∑ σ ∈ Fintype.piFinset Sp, kubiliusLaw y a σ =
      ∏ p : primesUpTo y, ∑ l ∈ Sp p,
        (((Finset.range p.1).filter (fun m => localProfile p.1 a m = l)).card : ℝ) /
          (p.1 : ℝ) :=
    (Finset.prod_univ_sum Sp fun (p : primesUpTo y) (l : Fin κ → Bool) =>
      (((Finset.range p.1).filter (fun m => localProfile p.1 a m = l)).card : ℝ) /
        (p.1 : ℝ)).symm
  change ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ =>
    P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ z) = S),
    kubiliusLaw y a σ = _
  rw [hpi, hps, ← Finset.prod_subset (Finset.subset_univ R1) (fun p _ hnot => by
    have hnp : p.1 ∉ P1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [Sp]; rw [if_neg hnp]; exact sum_local_fiber (shiftModel y a) p)]
  have hbij : ∏ p ∈ R1, ∑ l ∈ Sp p,
      (((Finset.range p.1).filter (fun m => localProfile p.1 a m = l)).card : ℝ) /
        (p.1 : ℝ) =
      ∏ q ∈ P1, (if q ∈ S then (κ : ℝ) / (q : ℝ) else 1 - (κ : ℝ) / (q : ℝ)) := by
    refine Finset.prod_bij (fun p _ => p.1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (hP1 q hq).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) fun p hp => ?_
    have hp1 := (Finset.mem_filter.mp hp).2
    have hpr := prime_of_mem_primesUpTo p.2
    have hact := (canonical_shift_large_prime (κ := κ) hpr (hP1 p.1 hp1).2).1
    have htot : ∑ l : Fin κ → Bool,
        (((Finset.range p.1).filter (fun m => localProfile p.1 a m = l)).card : ℝ) /
          (p.1 : ℝ) = 1 := sum_local_fiber (shiftModel y a) p
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hpr.pos
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range p.1)
      (fun m => localProfile p.1 a m = z)
    rw [Finset.card_range, hact] at hadd
    have hadd_r : (((Finset.range p.1).filter
        (fun m => localProfile p.1 a m = z)).card : ℝ) + (κ : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast hadd
    have hz : (((Finset.range p.1).filter
        (fun m => localProfile p.1 a m = z)).card : ℝ) / (p.1 : ℝ) =
        1 - (κ : ℝ) / (p.1 : ℝ) := by field_simp; linarith
    dsimp only [Sp]; rw [if_pos hp1]
    by_cases hpS : p.1 ∈ S
    · rw [if_pos hpS, if_pos hpS]
      have her := Finset.add_sum_erase Finset.univ
        (fun l : Fin κ → Bool => (((Finset.range p.1).filter
          (fun m => localProfile p.1 a m = l)).card : ℝ) / (p.1 : ℝ))
        (Finset.mem_univ z)
      linarith
    · rw [if_neg hpS, if_neg hpS, Finset.sum_singleton]; exact hz
  rw [hbij]
  have hsplitU := (Finset.union_sdiff_of_subset hS).symm
  conv_lhs => arg 1; rw [hsplitU]
  rw [Finset.prod_union Finset.disjoint_sdiff]
  exact congr_arg₂ _ (Finset.prod_congr rfl fun _ hq => if_pos hq)
    (Finset.prod_congr rfl fun _ hq => if_neg (Finset.mem_sdiff.mp hq).2)

private lemma bernoulli_sum_mean_zero (P : Finset ℕ) (g c : ℕ → ℝ) :
    ∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) *
      ((∑ p ∈ S, c p) - (∑ p ∈ P, c p * g p)) = 0 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert r Q hr ihQ =>
    have hpins := Finset.powerset_insert Q r
    have hpd : Disjoint Q.powerset (Q.powerset.image (insert r)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩
      exact hr (Finset.mem_powerset.mp h1 (Finset.mem_insert_self r T))
    have hpi : ∀ S₁ ∈ Q.powerset, ∀ S₂ ∈ Q.powerset,
        insert r S₁ = insert r S₂ → S₁ = S₂ := by
      intro S₁ h1 S₂ h2 heq
      have a1 : r ∉ S₁ := fun h => hr (Finset.mem_powerset.mp h1 h)
      have a2 : r ∉ S₂ := fun h => hr (Finset.mem_powerset.mp h2 h)
      have := congr_arg (fun U : Finset ℕ => U.erase r) heq
      simpa [Finset.erase_insert a1, Finset.erase_insert a2] using this
    rw [hpins, Finset.sum_union hpd, Finset.sum_image hpi,
      Finset.sum_insert hr, ← Finset.sum_add_distrib]
    have hcomb : ∀ S ∈ Q.powerset,
        ((∏ p ∈ S, g p) * (∏ p ∈ insert r Q \ S, (1 - g p))) *
          ((∑ p ∈ S, c p) - (c r * g r + ∑ p ∈ Q, c p * g p)) +
        ((∏ p ∈ insert r S, g p) * (∏ p ∈ insert r Q \ insert r S, (1 - g p))) *
          ((∑ p ∈ insert r S, c p) - (c r * g r + ∑ p ∈ Q, c p * g p)) =
        ((∏ p ∈ S, g p) * (∏ p ∈ Q \ S, (1 - g p))) *
          ((∑ p ∈ S, c p) - (∑ p ∈ Q, c p * g p)) := fun S hS => by
      have hrS : r ∉ S := fun h => hr (Finset.mem_powerset.mp hS h)
      have hs1 : insert r Q \ S = insert r (Q \ S) := Finset.insert_sdiff_of_notMem _ hrS
      have hs2 : insert r Q \ insert r S = Q \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun e => h2 (Or.inl e)),
          fun h => h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun h => h.elim (fun e => hr (e ▸ h1)) h2⟩⟩
      rw [hs1, hs2, Finset.prod_insert (fun h => hr (Finset.sdiff_subset h)),
        Finset.prod_insert hrS, Finset.sum_insert hrS]
      ring
    rw [Finset.sum_congr rfl hcomb, ihQ]

private lemma bernoulli_sum_variance (P : Finset ℕ) (g c : ℕ → ℝ) :
    ∑ S ∈ P.powerset,
      ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) *
        ((∑ p ∈ S, c p) - (∑ p ∈ P, c p * g p)) ^ 2 =
    ∑ p ∈ P, (c p) ^ 2 * g p * (1 - g p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hpins := Finset.powerset_insert P q
    have hpd : Disjoint P.powerset (P.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩
      exact hq (Finset.mem_powerset.mp h1 (Finset.mem_insert_self q T))
    have hpi : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
        insert q S₁ = insert q S₂ → S₁ = S₂ := by
      intro S₁ h1 S₂ h2 heq
      have a1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp h1 h)
      have a2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp h2 h)
      have := congr_arg (fun U : Finset ℕ => U.erase q) heq
      simpa [Finset.erase_insert a1, Finset.erase_insert a2] using this
    rw [hpins, Finset.sum_union hpd, Finset.sum_image hpi,
      Finset.sum_insert hq, Finset.sum_insert hq, ← Finset.sum_add_distrib]
    have htot : ∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) = 1 := by
      simpa using subset_weight_sum_mul P g (fun _ => 1)
    have hrew : ∑ S ∈ P.powerset,
        (((∏ p ∈ S, g p) * (∏ p ∈ insert q P \ S, (1 - g p))) *
          ((∑ p ∈ S, c p) - (c q * g q + ∑ p ∈ P, c p * g p)) ^ 2 +
         ((∏ p ∈ insert q S, g p) * (∏ p ∈ insert q P \ insert q S, (1 - g p))) *
          ((∑ p ∈ insert q S, c p) - (c q * g q + ∑ p ∈ P, c p * g p)) ^ 2) =
        ((c q) ^ 2 * g q * (1 - g q)) *
          (∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p)))) +
        ∑ S ∈ P.powerset, ((∏ p ∈ S, g p) * (∏ p ∈ P \ S, (1 - g p))) *
          ((∑ p ∈ S, c p) - (∑ p ∈ P, c p * g p)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hq (Finset.mem_powerset.mp hS h)
      have hs1 : insert q P \ S = insert q (P \ S) := Finset.insert_sdiff_of_notMem _ hqS
      have hs2 : insert q P \ insert q S = P \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun e => h2 (Or.inl e)),
          fun h => h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun h => h.elim (fun e => hq (e ▸ h1)) h2⟩⟩
      rw [hs1, hs2, Finset.prod_insert (fun h => hq (Finset.sdiff_subset h)),
        Finset.prod_insert hqS, Finset.sum_insert hqS]
      ring
    rw [hrew, htot, mul_one, ih]

/-- Sharp subcritical collapse at `u_κ < 1`: for every `η ∈ (0, 1)`, `κ ≥ 1`, and
`2 ≤ y ≤ x` with `y ≥ max (exp (48 / η)) ((2κ)^(4 / η))` and `u_κ ≤ 1 - η`,
`kubiliusTV x y (0, ..., κ - 1) ≥ 1 - 15 / (η^2 κ) - y^(-η κ / 4)`. -/
theorem kubiliusTV_ge_one_sub_subcritical {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {κ : ℕ} (hκ : 1 ≤ κ) {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hy1 : Real.exp (48 / η) ≤ y) (hy2 : (2 * (κ : ℝ)) ^ (4 / η) ≤ y)
    (hu : Real.log x / ((κ : ℝ) * Real.log y) ≤ 1 - η) :
    1 - 15 / (η ^ 2 * (κ : ℝ)) - y ^ (-(η * (κ : ℝ) / 4)) ≤
      kubiliusTV x y (fun i : Fin κ => (i.1 : ℤ)) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hly48 : 48 / η ≤ Real.log y := by
    rw [← Real.log_exp (48 / η)]; exact Real.log_le_log (Real.exp_pos _) hy1
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set w : ℝ := max 2 (κ : ℝ)
  have hw2 : 2 ≤ w := le_max_left _ _
  have hlw_le : Real.log w ≤ (η / 4) * Real.log y := by
    have hlog2k : (4 / η) * Real.log (2 * (κ : ℝ)) ≤ Real.log y := by
      have := Real.log_le_log (by positivity) hy2
      rwa [Real.log_rpow (by positivity)] at this
    have hlw2k : Real.log w ≤ Real.log (2 * (κ : ℝ)) :=
      Real.log_le_log (by linarith) (max_le (by linarith) (by linarith))
    have hlog2k' : Real.log (2 * (κ : ℝ)) ≤ Real.log y / (4 / η) :=
      (le_div_iff₀' (show 0 < 4 / η by positivity)).mpr hlog2k
    have heq : Real.log y / (4 / η) = (η / 4) * Real.log y := by field_simp
    linarith [hlog2k']
  have hwy : w ≤ y := by
    rw [← Real.exp_log (show 0 < w by linarith), ← Real.exp_log (show 0 < y by linarith)]
    exact Real.exp_le_exp.mpr (hlw_le.trans (by nlinarith))
  let P1 : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => w < (p : ℝ))
  have hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hp'.1, by exact_mod_cast lt_of_le_of_lt (le_max_right 2 (κ : ℝ)) hp'.2⟩
  let g : ℕ → ℝ := fun p => (κ : ℝ) / (p : ℝ)
  let c : ℕ → ℝ := fun p => Real.log (p : ℝ)
  let qS : Finset ℕ → ℝ := fun S => (∏ p ∈ S, g p) * (∏ p ∈ P1 \ S, (1 - g p))
  have hqS_nn : ∀ S ∈ P1.powerset, 0 ≤ qS S := fun S _ =>
    mul_nonneg (finset_prod_nonneg _ _ fun _ _ => by positivity)
      (finset_prod_nonneg _ _ fun p hp => by
        have hlt : (κ : ℝ) < (p : ℝ) := by exact_mod_cast (hP1 p (Finset.sdiff_subset hp)).2
        have : (κ : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hlt.le
        linarith)
  set μ : ℝ := ∑ p ∈ P1, c p * g p
  have hμ_ge : (1 - (3 / 8 : ℝ) * η) * (κ : ℝ) * Real.log y ≤ μ := by
    have hμ_eq : μ = (κ : ℝ) * (∑ p ∈ primesUpTo y, Real.log (p : ℝ) / (p : ℝ) -
        ∑ p ∈ primesUpTo w, Real.log (p : ℝ) / (p : ℝ)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (primesUpTo y)
        (fun p : ℕ => w < (p : ℝ)) (fun p => Real.log (p : ℝ) / (p : ℝ))).symm
      have hfw : (primesUpTo y).filter (fun p : ℕ => ¬w < (p : ℝ)) = primesUpTo w := by
        ext p; simp only [Finset.mem_filter, mem_primesUpTo_iff, not_lt]
        exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨Nat.le_floor hle, hp⟩,
          fun ⟨hle, hp⟩ => by
            have hpw : (p : ℝ) ≤ w := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
            exact ⟨⟨Nat.le_floor (hpw.trans hwy), hp⟩, hpw⟩⟩
      rw [hfw] at hsplit
      have hs1 : ∑ p ∈ P1, c p * g p = (κ : ℝ) * ∑ p ∈ P1, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [c, g]; ring
      change ∑ p ∈ P1, c p * g p = _; rw [hs1]; congr 1; linarith
    have hMy := (sum_primesUpTo_log_div_bounds hy).1
    have hMw := (sum_primesUpTo_log_div_bounds hw2).2
    have h6 : (6 : ℝ) ≤ (η / 8) * Real.log y := by
      have := (div_le_iff₀ hη0).mp hly48; nlinarith
    rw [hμ_eq, show (1 - (3 / 8 : ℝ) * η) * (κ : ℝ) * Real.log y =
      (κ : ℝ) * ((1 - (3 / 8 : ℝ) * η) * Real.log y) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hvar_le : ∑ p ∈ P1, (c p) ^ 2 * g p * (1 - g p) ≤
      2 * (κ : ℝ) * (Real.log y) ^ 2 := by
    calc ∑ p ∈ P1, (c p) ^ 2 * g p * (1 - g p)
        ≤ ∑ p ∈ P1, ((κ : ℝ) * Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            have hpy := (hP1 p hp).1
            have hpr := prime_of_mem_primesUpTo hpy
            have hlpy : Real.log (p : ℝ) ≤ Real.log y :=
              Real.log_le_log (by exact_mod_cast hpr.pos)
                (le_of_mem_primesUpTo (by linarith) hpy)
            have h1 : (c p) ^ 2 * g p * (1 - g p) ≤ (c p) ^ 2 * g p :=
              mul_le_of_le_one_right (by dsimp only [c, g]; positivity)
                (by dsimp only [g]; linarith [show 0 ≤ (κ : ℝ) / (p : ℝ) by positivity])
            refine h1.trans ?_
            dsimp only [c, g]
            rw [show (Real.log (p : ℝ)) ^ 2 * ((κ : ℝ) / (p : ℝ)) =
              ((κ : ℝ) * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) by ring]
            have hlp0 : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlpy (by linarith)) (by positivity)
      _ ≤ ((κ : ℝ) * Real.log y) * ∑ p ∈ primesUpTo y, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p hp _ => by
              have hlp0 : 0 ≤ Real.log (p : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (prime_of_mem_primesUpTo hp).one_lt.le)
              positivity
      _ ≤ ((κ : ℝ) * Real.log y) * (2 * Real.log y) := by
          have hly2 : 2 ≤ Real.log y := by
            have : (48 : ℝ) ≤ 48 / η := (le_div_iff₀ hη0).mpr (by linarith); linarith
          exact mul_le_mul_of_nonneg_left
            (by linarith [(sum_primesUpTo_log_div_bounds hy).2]) (by positivity)
      _ = 2 * (κ : ℝ) * (Real.log y) ^ 2 := by ring
  set T : ℝ := (1 - (3 / 4 : ℝ) * η) * (κ : ℝ) * Real.log y
  set gap : ℝ := (3 / 8 : ℝ) * η * (κ : ℝ) * Real.log y
  have hgap_pos : 0 < gap := by positivity
  let goodS := P1.powerset.filter (fun S : Finset ℕ => T ≤ ∑ p ∈ S, c p)
  let badS := P1.powerset.filter (fun S : Finset ℕ => ¬T ≤ ∑ p ∈ S, c p)
  have hbad_le : ∑ S ∈ badS, qS S ≤ 15 / (η ^ 2 * (κ : ℝ)) := by
    have hcheb : gap ^ 2 * ∑ S ∈ badS, qS S ≤ 2 * (κ : ℝ) * (Real.log y) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ badS, gap ^ 2 * qS S
          ≤ ∑ S ∈ badS, qS S * ((∑ p ∈ S, c p) - μ) ^ 2 :=
            Finset.sum_le_sum fun S hS => by
              have hS' := Finset.mem_filter.mp hS
              have hlt : ∑ p ∈ S, c p < T := not_le.mp hS'.2
              have hdiff : gap ≤ μ - ∑ p ∈ S, c p := by
                have : T + gap = (1 - (3 / 8 : ℝ) * η) * (κ : ℝ) * Real.log y := by
                  simp only [T, gap]; ring
                linarith
              rw [mul_comm, show ((∑ p ∈ S, c p) - μ) ^ 2 = (μ - ∑ p ∈ S, c p) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hgap_pos.le hdiff 2) (hqS_nn S hS'.1)
        _ ≤ ∑ S ∈ P1.powerset, qS S * ((∑ p ∈ S, c p) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S hS _ => mul_nonneg (hqS_nn S hS) (sq_nonneg _)
        _ ≤ 2 * (κ : ℝ) * (Real.log y) ^ 2 :=
            (bernoulli_sum_variance P1 g c).trans_le hvar_le
    calc ∑ S ∈ badS, qS S
        ≤ (2 * (κ : ℝ) * (Real.log y) ^ 2) / gap ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos hgap_pos)).mpr hcheb
      _ = (128 / 9 : ℝ) / (η ^ 2 * (κ : ℝ)) := by simp only [gap]; field_simp; ring
      _ ≤ 15 / (η ^ 2 * (κ : ℝ)) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have htot : ∑ S ∈ goodS, qS S + ∑ S ∈ badS, qS S = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    simpa [qS] using subset_weight_sum_mul P1 g (fun _ => 1)
  let a : Fin κ → ℤ := fun i => (i.1 : ℤ)
  let actOf : SieveOutcome y κ → Finset ℕ := fun σ =>
    P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)
  let E : Finset (SieveOutcome y κ) := Finset.univ.filter (fun σ => actOf σ ∈ goodS)
  have hQE : ∑ σ ∈ E, kubiliusLaw y a σ = ∑ S ∈ goodS, qS S := by
    have hbi : E = goodS.biUnion (fun S => Finset.univ.filter (fun σ => actOf σ = S)) := by
      ext σ; simp [E]
    rw [hbi, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun S hS =>
        canonical_active_subset_prob P1 hP1 S
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hatom : ∀ σ ∈ E, kubiliusLaw y a σ ≤ y ^ (-((1 - (3 / 4 : ℝ) * η) * (κ : ℝ))) := by
    intro σ hσ
    have hgood : T ≤ ∑ p ∈ actOf σ, Real.log (p : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).2).2
    have hpos : ∀ p ∈ actOf σ, (0 : ℝ) < (p : ℝ) := fun p hp =>
      by exact_mod_cast (prime_of_mem_primesUpTo (hP1 p (Finset.mem_filter.mp hp).1).1).pos
    have hprod_ge : y ^ ((1 - (3 / 4 : ℝ) * η) * (κ : ℝ)) ≤ ∏ p ∈ actOf σ, (p : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith),
        ← Real.exp_log (finset_prod_pos _ _ hpos),
        Real.log_prod (fun p hp => (hpos p hp).ne')]
      exact Real.exp_le_exp.mpr (by simp only [T] at hgood; linarith)
    calc kubiliusLaw y a σ ≤ 1 / ∏ p ∈ actOf σ, (p : ℝ) :=
          canonical_atom_le_inv_prod P1 hP1 σ
      _ ≤ 1 / y ^ ((1 - (3 / 4 : ℝ) * η) * (κ : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hprod_ge
      _ = y ^ (-((1 - (3 / 4 : ℝ) * η) * (κ : ℝ))) := by
          rw [one_div, ← Real.rpow_neg (by linarith)]
  have hsupp_term : x * y ^ (-((1 - (3 / 4 : ℝ) * η) * (κ : ℝ))) ≤
      y ^ (-(η * (κ : ℝ) / 4)) := by
    have hx_le : x ≤ y ^ ((1 - η) * (κ : ℝ)) := by
      have hlx : Real.log x ≤ (1 - η) * ((κ : ℝ) * Real.log y) :=
        (div_le_iff₀ (by positivity)).mp hu
      rw [← Real.exp_log (show 0 < x by linarith), Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by linarith)
    calc x * y ^ (-((1 - (3 / 4 : ℝ) * η) * (κ : ℝ)))
        ≤ y ^ ((1 - η) * (κ : ℝ)) * y ^ (-((1 - (3 / 4 : ℝ) * η) * (κ : ℝ))) :=
          mul_le_mul_of_nonneg_right hx_le (by positivity)
      _ = y ^ (-(η * (κ : ℝ) / 4)) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hlb := kubiliusTV_ge_event_sub_support (x := x) (y := y)
    (by linarith) (Real.rpow_nonneg (by linarith) _) a E hatom
  rw [hQE] at hlb
  linarith

/-- Sharp `exp (Ω(κ))` lower bound on the dimension prefactor in Helfgott's third
question, matching `kubiliusTV_le_exp_kappa_mul_exp_u` up to the exponent constant. -/
theorem exp_kappa_prefactor_sharp {Φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
      kubiliusTV x y a ≤
        Φ κ * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c)))
    {κ : ℕ} (hκ : 120 ≤ κ) :
    (1 / 8 : ℝ) * Real.exp (c * (κ : ℝ) / 2) ≤ Φ κ := by
  have hκr : (120 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set y : ℝ := max (Real.exp 96) ((2 * (κ : ℝ)) ^ (8 : ℝ))
  have hy1 : Real.exp (48 / (1 / 2 : ℝ)) ≤ y := by
    rw [show (48 : ℝ) / (1 / 2 : ℝ) = 96 by norm_num]; exact le_max_left _ _
  have hy2 : (2 * (κ : ℝ)) ^ (4 / (1 / 2 : ℝ)) ≤ y := by
    rw [show (4 : ℝ) / (1 / 2 : ℝ) = 8 by norm_num]; exact le_max_right _ _
  have hy : 2 ≤ y := (by have := Real.add_one_le_exp (96 : ℝ); linarith :
    (2 : ℝ) ≤ Real.exp 96).trans (le_max_left _ _)
  have hly96 : (96 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 96]; exact Real.log_le_log (Real.exp_pos 96) (le_max_left _ _)
  have hly : 0 < Real.log y := by linarith
  set x : ℝ := y ^ ((κ : ℝ) / 2)
  have hyx : y ≤ x := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hu_eq : Real.log x / Real.log y = (κ : ℝ) / 2 := by
    simp only [x]; rw [Real.log_rpow (by linarith), mul_div_cancel_right₀ _ hly.ne']
  have huκ_eq : Real.log x / ((κ : ℝ) * Real.log y) = (1 / 2 : ℝ) := by
    rw [show Real.log x / ((κ : ℝ) * Real.log y) =
      (Real.log x / Real.log y) / (κ : ℝ) by field_simp, hu_eq]; field_simp
  have hsub := kubiliusTV_ge_one_sub_subcritical (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by omega : 1 ≤ κ) hy hyx hy1 hy2 (by rw [huκ_eq]; norm_num)
  have ht1 : 15 / ((1 / 2 : ℝ) ^ 2 * (κ : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) ^ 2 * (κ : ℝ) = (κ : ℝ) / 4 by ring,
      div_le_iff₀ (by linarith)]; linarith
  have ht2 : y ^ (-((1 / 2 : ℝ) * (κ : ℝ) / 4)) ≤ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine (Real.exp_le_exp.mpr (show Real.log y * (-((1 / 2 : ℝ) * (κ : ℝ) / 4)) ≤ -4
      by nlinarith)).trans ?_
    rw [Real.exp_neg]
    rw [one_div]; refine inv_anti₀ (by norm_num : (0 : ℝ) < 4) ?_
    have := Real.add_one_le_exp (4 : ℝ); linarith
  have hlb : (1 / 4 : ℝ) ≤ kubiliusTV x y (fun i : Fin κ => (i.1 : ℤ)) := by linarith
  have hub := hΦ κ (by omega) (fun i => (i.1 : ℤ)) x y hy hyx
  rw [hu_eq] at hub
  have hxc : x ^ (-c) ≤ Real.exp (-c * ((κ : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
    refine Real.exp_le_exp.mpr ?_
    have hlx : Real.log x = ((κ : ℝ) / 2) * Real.log y := Real.log_rpow (by linarith) _
    rw [hlx]
    have : ((κ : ℝ) / 2) * 1 ≤ ((κ : ℝ) / 2) * Real.log y :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hΦ_nn : 0 ≤ Φ κ := by
    by_contra hneg
    have : Φ κ * (Real.exp (-c * ((κ : ℝ) / 2)) + x ^ (-c)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp hneg) (by positivity)
    linarith
  have hcomb : (1 / 4 : ℝ) ≤ Φ κ * (2 * Real.exp (-c * ((κ : ℝ) / 2))) :=
    (hlb.trans hub).trans (mul_le_mul_of_nonneg_left (by linarith) hΦ_nn)
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (c * (κ : ℝ) / 2)).le
  have hcancel : Φ κ * (2 * Real.exp (-c * ((κ : ℝ) / 2))) *
      Real.exp (c * (κ : ℝ) / 2) = 2 * Φ κ := by
    calc Φ κ * (2 * Real.exp (-c * ((κ : ℝ) / 2))) * Real.exp (c * (κ : ℝ) / 2)
        = 2 * Φ κ * (Real.exp (-c * ((κ : ℝ) / 2)) * Real.exp (c * (κ : ℝ) / 2)) := by ring
      _ = 2 * Φ κ := by
          rw [← Real.exp_add, show -c * ((κ : ℝ) / 2) + c * (κ : ℝ) / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  rw [hcancel] at hmul; linarith

/-- Refutation of a `κ`-uniform `O(exp (-c u) + x^(-c))` bound (negative half of
Helfgott's third question). -/
theorem not_uniform_exp_u :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c)) := by
  rintro ⟨C, c, hC, hc, h⟩
  let κ : ℕ := max 120 (⌊(16 * C) / c⌋₊ + 1)
  have hsharp := exp_kappa_prefactor_sharp (Φ := fun _ => C) (κ := κ) hc h (le_max_left 120 _)
  have hgt : (16 * C) / c < (κ : ℝ) := by
    have h1 : (16 * C) / c < ((⌊(16 * C) / c⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one ((16 * C) / c)
    have h2 : ((⌊(16 * C) / c⌋₊ + 1 : ℕ) : ℝ) ≤ (κ : ℝ) := by
      exact_mod_cast le_max_right 120 (⌊(16 * C) / c⌋₊ + 1)
    linarith
  have hck : 8 * C < c * (κ : ℝ) / 2 := by
    have := (div_lt_iff₀ hc).mp hgt; linarith
  have hexp := Real.add_one_le_exp (c * (κ : ℝ) / 2)
  linarith

private lemma esymm_ge_pow (P : Finset ℕ) (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ τ) :
    ∀ r : ℕ, (r : ℝ) * τ ≤ ∑ p ∈ P, t p →
      ((∑ p ∈ P, t p - (r : ℝ) * τ) / (r : ℝ)) ^ r ≤
        ∑ D ∈ P.powersetCard r, ∏ p ∈ D, t p := by
  have hfac : ∀ r : ℕ, (r : ℝ) * τ ≤ ∑ p ∈ P, t p →
      (∑ p ∈ P, t p - (r : ℝ) * τ) ^ r ≤
        ((r.factorial : ℕ) : ℝ) * ∑ D ∈ P.powersetCard r, ∏ p ∈ D, t p := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hle
      have hk_le : (k : ℝ) * τ ≤ ∑ p ∈ P, t p := by push_cast at hle; linarith
      have ihk := ih hk_le
      have hstep : (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) *
          (∑ E ∈ P.powersetCard k, ∏ p ∈ E, t p) ≤
          ((k + 1 : ℕ) : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, t p := by
        have hrhs : ((k + 1 : ℕ) : ℝ) *
            ∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, t p =
            ∑ E ∈ P.powersetCard k, (∑ q ∈ P \ E, t q) * ∏ p ∈ E, t p := by
          have h1 : ((k + 1 : ℕ) : ℝ) *
              ∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, t p =
              ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun D => D), ∏ p ∈ x.1, t p := by
            rw [Finset.sum_sigma, Finset.mul_sum]
            refine Finset.sum_congr rfl fun D hD => ?_
            dsimp only; rw [Finset.sum_const, (Finset.mem_powersetCard.mp hD).2, nsmul_eq_mul]
          have h2 : ∑ E ∈ P.powersetCard k, (∑ q ∈ P \ E, t q) * ∏ p ∈ E, t p =
              ∑ y ∈ (P.powersetCard k).sigma (fun E => P \ E),
                t y.2 * ∏ p ∈ y.1, t p := by
            rw [Finset.sum_sigma]
            exact Finset.sum_congr rfl fun E _ => Finset.sum_mul _ _ _
          rw [h1, h2]
          refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨D, q⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_powersetCard,
              Finset.mem_sdiff] at hx ⊢
            refine ⟨⟨(Finset.erase_subset q D).trans hx.1.1, ?_⟩,
              hx.1.1 hx.2, Finset.notMem_erase q D⟩
            rw [Finset.card_erase_of_mem hx.2, hx.1.2, Nat.add_sub_cancel]
          · rintro ⟨D₁, q₁⟩ hx₁ ⟨D₂, q₂⟩ hx₂ heq
            simp only [Finset.mem_sigma, Sigma.mk.injEq] at hx₁ hx₂ heq
            have hq : q₁ = q₂ := eq_of_heq heq.2
            subst hq
            have hD : D₁ = D₂ := by
              rw [← Finset.insert_erase hx₁.2, heq.1, Finset.insert_erase hx₂.2]
            simp [hD]
          · rintro ⟨E, q⟩ hy
            simp only [Finset.mem_sigma, Finset.mem_powersetCard,
              Finset.mem_sdiff] at hy ⊢
            exact ⟨⟨insert q E, q⟩, ⟨⟨Finset.insert_subset_iff.mpr ⟨hy.2.1, hy.1.1⟩, by
              rw [Finset.card_insert_of_notMem hy.2.2, hy.1.2]⟩,
              Finset.mem_insert_self q E⟩, by simp [Finset.erase_insert hy.2.2]⟩
          · rintro ⟨D, q⟩ hx
            rw [← Finset.mul_prod_erase D t (Finset.mem_sigma.mp hx).2]
        rw [hrhs, Finset.mul_sum]
        refine Finset.sum_le_sum fun E hE => ?_
        have hE' := Finset.mem_powersetCard.mp hE
        have hrem : ∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ ≤ ∑ q ∈ P \ E, t q := by
          have hun : ∑ p ∈ P, t p = ∑ q ∈ P \ E, t q + ∑ q ∈ E, t q := by
            conv_lhs => rw [← Finset.sdiff_union_of_subset hE'.1]
            exact Finset.sum_union Finset.sdiff_disjoint
          have hE_le : ∑ q ∈ E, t q ≤ (k : ℝ) * τ :=
            (Finset.sum_le_sum fun q hq => (ht q (hE'.1 hq)).2).trans
              (by simp [hE'.2])
          push_cast; linarith
        exact mul_le_mul_of_nonneg_right hrem
          (finset_prod_nonneg _ _ fun p hp => (ht p (hE'.1 hp)).1)
      have hsub_nn : 0 ≤ ∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ := by linarith
      have hmono : ∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ ≤
          ∑ p ∈ P, t p - (k : ℝ) * τ := by push_cast; linarith
      calc (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) ^ (k + 1)
          = (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) *
              (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) ^ k := pow_succ' _ _
        _ ≤ (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) *
              (∑ p ∈ P, t p - (k : ℝ) * τ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub_nn hmono k) hsub_nn
        _ ≤ (∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) *
              (((k.factorial : ℕ) : ℝ) * ∑ E ∈ P.powersetCard k, ∏ p ∈ E, t p) :=
            mul_le_mul_of_nonneg_left ihk hsub_nn
        _ = ((k.factorial : ℕ) : ℝ) * ((∑ p ∈ P, t p - ((k + 1 : ℕ) : ℝ) * τ) *
              ∑ E ∈ P.powersetCard k, ∏ p ∈ E, t p) := by ring
        _ ≤ ((k.factorial : ℕ) : ℝ) *
              (((k + 1 : ℕ) : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, t p) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = (((k + 1).factorial : ℕ) : ℝ) *
              ∑ D ∈ P.powersetCard (k + 1), ∏ p ∈ D, t p := by
            rw [Nat.factorial_succ]; push_cast; ring
  intro r hle
  rcases r with _ | k
  · simp
  · set r := k + 1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hf_le : ((r.factorial : ℕ) : ℝ) ≤ (r : ℝ) ^ r := by
      exact_mod_cast Nat.factorial_le_pow r
    have hnn : 0 ≤ ∑ D ∈ P.powersetCard r, ∏ p ∈ D, t p :=
      Finset.sum_nonneg fun _ hD => finset_prod_nonneg _ _ fun p hp =>
        (ht p ((Finset.mem_powersetCard.mp hD).1 hp)).1
    rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)]
    exact (hfac r hle).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hf_le hnn)

/-- Mertens lower bounds on the Euler factor and sum of `κ / (p - κ)` over `(y^(1 - ε/8), y]`. -/
private lemma large_prime_window_bounds {ε y u : ℝ} {κ : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 1 ≤ κ) (hy : 2 ≤ y)
    (hly_ge : 96 / ε ≤ Real.log y) (hw2 : 2 ≤ y ^ (1 - ε / 8))
    (hwy : y ^ (1 - ε / 8) ≤ y) (h4k_u : 4 * (κ : ℝ) ≤ u)
    (hP1_2k : ∀ p ∈ (primesUpTo y).filter (fun p : ℕ => y ^ (1 - ε / 8) < (p : ℝ)),
      2 * (κ : ℝ) < (p : ℝ)) :
    let P1 : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => y ^ (1 - ε / 8) < (p : ℝ))
    (Real.exp (-18 * u) ≤ ∏ p ∈ P1, (1 - (κ : ℝ) / (p : ℝ))) ∧
      ((ε / 16) * (κ : ℝ) ≤ ∑ p ∈ P1, (κ : ℝ) / ((p : ℝ) - (κ : ℝ))) := by
  intro P1
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have h1b : 0 < 1 - ε / 8 := by linarith
  have hlw_eq : Real.log (y ^ (1 - ε / 8)) = (1 - ε / 8) * Real.log y :=
    Real.log_rpow hy0 (1 - ε / 8)
  refine ⟨?_, ?_⟩
  · have hinv_le : ∑ p ∈ P1, (1 / (p : ℝ)) ≤ 18 := by
      have h1 := sum_prime_inv_Ioc_le_add hw2 hwy
      rw [hlw_eq, show Real.log y / ((1 - ε / 8) * Real.log y) = 1 / (1 - ε / 8) by
        field_simp] at h1
      have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1b)
      have h3 : 1 / (1 - ε / 8) ≤ 2 := (div_le_iff₀ h1b).mpr (by linarith)
      linarith
    have hinv_nn : 0 ≤ ∑ p ∈ P1, (1 / (p : ℝ)) :=
      Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hsum_le : 2 * (κ : ℝ) * (∑ p ∈ P1, (1 / (p : ℝ))) ≤ 18 * u := by
      have hk_u : 2 * (κ : ℝ) ≤ u := by linarith
      have h1 : 2 * (κ : ℝ) * (∑ p ∈ P1, (1 / (p : ℝ))) ≤ 2 * (κ : ℝ) * 18 :=
        mul_le_mul_of_nonneg_left hinv_le (by linarith)
      linarith
    calc Real.exp (-18 * u)
        ≤ Real.exp (∑ p ∈ P1, (-2 * ((κ : ℝ) / (p : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show ∑ p ∈ P1, (-2 * ((κ : ℝ) / (p : ℝ))) =
            -(2 * (κ : ℝ) * ∑ p ∈ P1, (1 / (p : ℝ))) by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          linarith
      _ = ∏ p ∈ P1, Real.exp (-2 * ((κ : ℝ) / (p : ℝ))) := Real.exp_sum _ _
      _ ≤ ∏ p ∈ P1, (1 - (κ : ℝ) / (p : ℝ)) :=
          finset_prod_le _ _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp => by
            have hp2k := hP1_2k p hp
            exact one_sub_ge_exp_neg_two (div_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg p))
              ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  · have hinv_ge := sum_prime_inv_Ioc_ge hw2 hwy
    rw [hlw_eq, mul_div_cancel_right₀ _ hly.ne'] at hinv_ge
    have h6 : 6 / Real.log y ≤ ε / 16 :=
      (div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hε0) hly_ge).trans
        (le_of_eq (by field_simp; ring))
    have hinv_e16 : ε / 16 ≤ ∑ p ∈ P1, (1 / (p : ℝ)) := by linarith
    calc (ε / 16) * (κ : ℝ)
        ≤ (∑ p ∈ P1, (1 / (p : ℝ))) * (κ : ℝ) :=
          mul_le_mul_of_nonneg_right hinv_e16 (by linarith)
      _ = ∑ p ∈ P1, (κ : ℝ) / (p : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => one_div_mul_eq_div _ _
      _ ≤ ∑ p ∈ P1, (κ : ℝ) / ((p : ℝ) - (κ : ℝ)) := Finset.sum_le_sum fun p hp => by
          have hp2k := hP1_2k p hp
          exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- Final exponent combination in `kubiliusTV_ge_tenenbaum_lower`. -/
private lemma tenenbaum_lower_rpow_combine {ε x y u uκ B0 B : ℝ} {κ r : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hy : 2 ≤ y) (hx0 : 0 < x)
    (hu_ge : 4 ≤ u) (huκ_ge : 4 / ε ≤ uκ) (hκr : (1 : ℝ) ≤ (κ : ℝ))
    (hB0_ge : 64 * Real.exp 18 ≤ B0) (hB_eq : B = 2 * B0)
    (hyB : (B * (κ : ℝ) * uκ) ^ (8 / ε) ≤ y)
    (hlx_eq : Real.log x = u * Real.log y)
    (hr_lb : (1 + ε / 4) * u ≤ (1 - ε / 8) * (r : ℝ)) :
    x * y ^ (-((1 - ε / 8) * (r : ℝ))) ≤
      (1 / 2 : ℝ) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) ∧
    (B * uκ) ^ (-(1 + ε) * u) ≤
      (1 / 2 : ℝ) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) := by
  have huκ_ge4 : 4 ≤ uκ :=
    ((le_div_iff₀ hε0).mpr (by linarith) : (4 : ℝ) ≤ 4 / ε).trans huκ_ge
  have hB0_ge64 : 64 ≤ B0 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 18 by norm_num); linarith
  have hB0u_ge2 : 2 ≤ B0 * uκ := by nlinarith
  have hB0u_ge1 : 1 ≤ B0 * uκ := by linarith
  have hB_pos : 0 < B := by linarith
  have hB0u_le_y : (B0 * uκ) ^ (2 : ℝ) ≤ y ^ (ε / 4) := by
    have h1 : (B * (κ : ℝ) * uκ) ^ (2 : ℝ) ≤ y ^ (ε / 4) := by
      have hbase_nn : 0 ≤ B * (κ : ℝ) * uκ :=
        mul_nonneg (mul_nonneg hB_pos.le (by linarith)) (by linarith)
      rw [show (2 : ℝ) = (8 / ε) * (ε / 4) by field_simp; ring, Real.rpow_mul hbase_nn]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hyB (by linarith)
    have h2 : B0 * uκ ≤ B * (κ : ℝ) * uκ :=
      mul_le_mul_of_nonneg_right
        ((by linarith : B0 ≤ B * 1).trans (mul_le_mul_of_nonneg_left hκr hB_pos.le))
        (by linarith)
    exact (Real.rpow_le_rpow (by linarith) h2 (by norm_num)).trans h1
  have h1 : x * y ^ (-((1 - ε / 8) * (r : ℝ))) ≤ x ^ (-(ε / 4)) := by
    have hyr : y ^ (-((1 - ε / 8) * (r : ℝ))) ≤ x ^ (-(1 + ε / 4)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < y), Real.rpow_def_of_pos hx0, hlx_eq]
      refine Real.exp_le_exp.mpr ?_
      have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
      nlinarith
    calc x * y ^ (-((1 - ε / 8) * (r : ℝ)))
        ≤ x ^ (1 : ℝ) * x ^ (-(1 + ε / 4)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hyr hx0.le
      _ = x ^ (-(ε / 4)) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have h2 : x ^ (-(ε / 4)) ≤ (B0 * uκ) ^ (-2 * u) := by
    have hinv : (y ^ (ε / 4)) ^ (-u) ≤ ((B0 * uκ) ^ (2 : ℝ)) ^ (-u) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _)
        hB0u_le_y (by linarith)
    have hlhs : (y ^ (ε / 4)) ^ (-u) = x ^ (-(ε / 4)) := by
      rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith : 0 < y),
        Real.rpow_def_of_pos hx0, hlx_eq]
      congr 1; ring
    have hrhs : ((B0 * uκ) ^ (2 : ℝ)) ^ (-u) = (B0 * uκ) ^ (-2 * u) := by
      rw [← Real.rpow_mul (by linarith)]; congr 1; ring
    rwa [hlhs, hrhs] at hinv
  have hhalf_ge : (B0 * uκ) ^ (-(1 / 4 : ℝ) * u) ≤ (1 / 2 : ℝ) := by
    calc (B0 * uκ) ^ (-(1 / 4 : ℝ) * u)
        ≤ (B0 * uκ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB0u_ge1 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      _ = (1 / 2 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · calc x * y ^ (-((1 - ε / 8) * (r : ℝ)))
        ≤ (B0 * uκ) ^ (-2 * u) := h1.trans h2
      _ ≤ (B0 * uκ) ^ (-(1 / 4 : ℝ) * u + -(1 + (3 / 4 : ℝ) * ε) * u) :=
          Real.rpow_le_rpow_of_exponent_le hB0u_ge1 (by nlinarith)
      _ = (B0 * uκ) ^ (-(1 / 4 : ℝ) * u) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) :=
          Real.rpow_add (by linarith) _ _
      _ ≤ (1 / 2 : ℝ) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) :=
          mul_le_mul_of_nonneg_right hhalf_ge (Real.rpow_nonneg (by linarith) _)
  · have hstep : (B * uκ) ^ (-(1 + ε) * u) ≤
        (2 : ℝ) ^ (-(1 + ε) * u) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) := by
      rw [show B * uκ = 2 * (B0 * uκ) by rw [hB_eq]; ring,
        Real.mul_rpow (by norm_num) (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hB0u_ge1 (by nlinarith))
        (Real.rpow_nonneg (by norm_num) _)
    have h2pow : (2 : ℝ) ^ (-(1 + ε) * u) ≤ (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact hstep.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) _))

/-- Exact Kubilius probability of having `r` active canonical-shift primes in `P1`. -/
private lemma canonical_esymm_event_prob {y : ℝ} {κ : ℕ} (P1 : Finset ℕ)
    (hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p)
    (hP1_2k : ∀ p ∈ P1, 2 * (κ : ℝ) < (p : ℝ)) (r : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ =>
      (P1.filter (fun p : ℕ =>
        ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)) ∈ P1.powersetCard r),
      kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ =
    (∏ p ∈ P1, (1 - (κ : ℝ) / (p : ℝ))) *
      ∑ S ∈ P1.powersetCard r, ∏ p ∈ S, ((κ : ℝ) / ((p : ℝ) - (κ : ℝ))) := by
  let actOf : SieveOutcome y κ → Finset ℕ := fun σ =>
    P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)
  have hbi : Finset.univ.filter (fun σ : SieveOutcome y κ => actOf σ ∈ P1.powersetCard r) =
      (P1.powersetCard r).biUnion (fun S => Finset.univ.filter (fun σ => actOf σ = S)) := by
    ext σ; simp
  change ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ => actOf σ ∈ P1.powersetCard r),
    kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ = _
  rw [hbi, Finset.sum_biUnion, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSP1 : S ⊆ P1 := (Finset.mem_powersetCard.mp hS).1
    rw [canonical_active_subset_prob P1 hP1 S hSP1]
    have hWsplit : (∏ p ∈ P1, (1 - (κ : ℝ) / (p : ℝ))) =
        (∏ p ∈ S, (1 - (κ : ℝ) / (p : ℝ))) *
          (∏ p ∈ P1 \ S, (1 - (κ : ℝ) / (p : ℝ))) := by
      have hsplitU := (Finset.union_sdiff_of_subset hSP1).symm
      conv_lhs => arg 1; rw [hsplitU]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hWsplit, mul_right_comm, ← Finset.prod_mul_distrib]
    refine congr_arg₂ _ (Finset.prod_congr rfl fun p hp => ?_) rfl
    have hp2k := hP1_2k p (hSP1 hp)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpk : (p : ℝ) - (κ : ℝ) ≠ 0 := by linarith
    field_simp
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro σ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Pointwise Kubilius atom bound on the `r`-active canonical-shift event over `(w, y]`. -/
private lemma canonical_esymm_atom_le {y β : ℝ} {κ r : ℕ} (hy : 2 ≤ y)
    (P1 : Finset ℕ) (hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p)
    (hP1_w : ∀ p ∈ P1, y ^ (1 - β) ≤ (p : ℝ)) :
    ∀ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ =>
      (P1.filter (fun p : ℕ =>
        ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)) ∈ P1.powersetCard r),
      kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ ≤ y ^ (-((1 - β) * (r : ℝ))) := by
  intro σ hσ
  let act := P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)
  have hcard : act.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hσ).2).2
  have h1 := canonical_atom_le_inv_prod P1 hP1 σ
  have hw_nn : 0 ≤ y ^ (1 - β) := Real.rpow_nonneg (by linarith) _
  have hprod_ge : y ^ ((1 - β) * (r : ℝ)) ≤ ∏ p ∈ act, (p : ℝ) := by
    calc y ^ ((1 - β) * (r : ℝ))
        = (y ^ (1 - β)) ^ (r : ℝ) := Real.rpow_mul (by linarith) _ _
      _ = (y ^ (1 - β)) ^ r := Real.rpow_natCast _ r
      _ = ∏ _p ∈ act, y ^ (1 - β) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ p ∈ act, (p : ℝ) :=
          finset_prod_le _ _ _ (fun _ _ => hw_nn) fun p hp =>
            hP1_w p (Finset.filter_subset _ _ hp)
  calc kubiliusLaw y (fun i : Fin κ => (i.1 : ℤ)) σ ≤ 1 / (∏ p ∈ act, (p : ℝ)) := h1
    _ ≤ 1 / y ^ ((1 - β) * (r : ℝ)) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) hprod_ge
    _ = y ^ (-((1 - β) * (r : ℝ))) := by rw [one_div, Real.rpow_neg (by linarith)]

/-- Lower bound on `W1 * e_r(t)` in `kubiliusTV_ge_tenenbaum_lower`. -/
private lemma esymm_euler_lower {ε u uκ w W1 : ℝ} {κ r : ℕ} (P1 : Finset ℕ) (t : ℕ → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκr : (1 : ℝ) ≤ (κ : ℝ)) (hu_eq : u = (κ : ℝ) * uκ)
    (huκ_ge1 : 1 ≤ uκ) (hw_pos : 0 < w)
    (hw_ge_Bku : (128 / ε) * (κ : ℝ) * uκ ≤ w)
    (hr_pos : 0 < (r : ℝ)) (hu_le_r : u ≤ (r : ℝ)) (hr_2u : (r : ℝ) ≤ 2 * u)
    (hr_ub : (r : ℝ) ≤ (1 + (3 / 4 : ℝ) * ε) * u)
    (hW1_ge : Real.exp (-18 * u) ≤ W1)
    (hS_ge : (ε / 16) * (κ : ℝ) ≤ ∑ p ∈ P1, t p)
    (ht_bounds : ∀ p ∈ P1, 0 ≤ t p ∧ t p ≤ 2 * (κ : ℝ) / w) :
    ((64 * Real.exp 18 / ε) * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) ≤
      W1 * ∑ S ∈ P1.powersetCard r, ∏ p ∈ S, t p := by
  have huκ_pos : 0 < uκ := by linarith
  let τ : ℝ := 2 * (κ : ℝ) / w
  have hrτ_le : (r : ℝ) * τ ≤ (ε / 32) * (κ : ℝ) := by
    calc (r : ℝ) * τ ≤ (2 * u) * (2 * (κ : ℝ) / w) :=
          mul_le_mul_of_nonneg_right hr_2u (by positivity)
      _ = (4 * (κ : ℝ) ^ 2 * uκ) / w := by rw [hu_eq]; ring
      _ ≤ (4 * (κ : ℝ) ^ 2 * uκ) / ((128 / ε) * (κ : ℝ) * uκ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hw_ge_Bku
      _ = (ε / 32) * (κ : ℝ) := by field_simp; ring
  have hdiff_ge : (ε / 32) * (κ : ℝ) ≤ ∑ p ∈ P1, t p - (r : ℝ) * τ := by linarith
  have her_ge : (64 * uκ / ε) ^ (-(r : ℝ)) ≤ ∑ S ∈ P1.powersetCard r, ∏ p ∈ S, t p := by
    have hrt : (r : ℝ) * (2 * (κ : ℝ) / w) ≤ ∑ p ∈ P1, t p :=
      hrτ_le.trans ((by nlinarith : (ε / 32) * (κ : ℝ) ≤ (ε / 16) * (κ : ℝ)).trans hS_ge)
    have h1 := esymm_ge_pow P1 t (by positivity) ht_bounds r hrt
    have hbase : ε / (64 * uκ) ≤ (∑ p ∈ P1, t p - (r : ℝ) * τ) / (r : ℝ) := by
      rw [show ε / (64 * uκ) = ((ε / 32) * (κ : ℝ)) / (2 * u) by
        rw [hu_eq]; field_simp; ring]
      exact div_le_div₀ (by positivity) hdiff_ge hr_pos hr_2u
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
    exact (pow_le_pow_left₀ (div_nonneg hε0.le (by linarith)) hbase r).trans h1
  let B0 : ℝ := 64 * Real.exp 18 / ε
  have hB0_ge1 : 1 ≤ B0 := by
    have h1 : (1 : ℝ) ≤ 64 / ε := (one_le_div hε0).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
    rw [show B0 = (64 / ε) * Real.exp 18 by dsimp only [B0]; ring]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hB0u_ge1 : 1 ≤ B0 * uκ := one_le_mul_of_one_le_of_one_le hB0_ge1 huκ_ge1
  have he18 : (Real.exp 18) ^ (-(r : ℝ)) ≤ Real.exp (-18 * u) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 18), Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u)
      ≤ (B0 * uκ) ^ (-(r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hB0u_ge1 (by linarith)
    _ = (Real.exp 18) ^ (-(r : ℝ)) * (64 * uκ / ε) ^ (-(r : ℝ)) := by
        rw [show B0 * uκ = Real.exp 18 * (64 * uκ / ε) by dsimp only [B0]; ring,
          Real.mul_rpow (Real.exp_pos 18).le (by positivity)]
    _ ≤ W1 * ∑ S ∈ P1.powersetCard r, ∏ p ∈ S, t p :=
        mul_le_mul (he18.trans hW1_ge) her_ge (by positivity)
          ((Real.exp_pos _).le.trans hW1_ge)

/-- Matching all-`κ`-uniform supercritical sieve lower bound: for every `ε ∈ (0, 1)`,
there exists `B ≥ 1` depending only on `ε` such that for all `κ ≥ 1` and all `2 ≤ y ≤ x`
with `u_κ ≥ 4 / ε` and `y ≥ (B κ u_κ)^(8 / ε)`,
`kubiliusTV x y (0, ..., κ - 1) ≥ (B u_κ)^(-(1 + ε) u)`, matching both base `u_κ` and
exponent `u = κ u_κ` of `kubiliusTV_le_tenenbaum_uniform` up to `ε`. -/
theorem kubiliusTV_ge_tenenbaum_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (x y : ℝ), 2 ≤ y → y ≤ x →
        4 / ε ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        (B * (κ : ℝ) * (Real.log x / ((κ : ℝ) * Real.log y))) ^ (8 / ε) ≤ y →
        (B * (Real.log x / ((κ : ℝ) * Real.log y))) ^
          (-(1 + ε) * (Real.log x / Real.log y)) ≤
        kubiliusTV x y (fun i : Fin κ => (i.1 : ℤ)) := by
  let B0 : ℝ := 64 * Real.exp 18 / ε
  let B : ℝ := 2 * B0
  have hB0_ge : 64 * Real.exp 18 ≤ B0 := by
    simp only [B0]; rw [le_div_iff₀ hε0]
    exact mul_le_of_le_one_right (by positivity) hε1.le
  have hB_ge1 : 1 ≤ B := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 18 by norm_num)
    simp only [B]; linarith
  refine ⟨B, hB_ge1, ?_⟩
  intro κ hκ x y hy hyx huκ_lb hy_lb
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hκr : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  set u := Real.log x / Real.log y
  set uκ := Real.log x / ((κ : ℝ) * Real.log y)
  have hu_eq : u = (κ : ℝ) * uκ := by simp only [u, uκ]; field_simp
  have hlx_eq : Real.log x = u * Real.log y := by simp only [u]; field_simp
  have huκ_ge4 : 4 ≤ uκ := ((le_div_iff₀ hε0).mpr (by linarith)).trans huκ_lb
  have hu_ge4 : 4 ≤ u := by rw [hu_eq]; nlinarith
  let β : ℝ := ε / 8
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < (1 / 8 : ℝ) := by simp only [β]; linarith
  have hBku_ge : B ≤ B * (κ : ℝ) * uκ := by
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * ((κ : ℝ) * uκ) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ = B * (κ : ℝ) * uκ := (mul_assoc _ _ _).symm
  have hly_ge : 96 / ε ≤ Real.log y := by
    have h1 := Real.log_le_log (by positivity) hy_lb
    rw [Real.log_rpow (by positivity)] at h1
    have hlogB : (18 : ℝ) ≤ Real.log (B * (κ : ℝ) * uκ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      simp only [B] at hBku_ge ⊢; linarith [Real.exp_pos 18]
    have h2 := mul_le_mul_of_nonneg_left hlogB (show 0 ≤ 8 / ε by positivity)
    have h3 : 96 / ε ≤ (8 / ε) * 18 := by
      rw [show (8 / ε) * 18 = 144 / ε by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hε0.le
    linarith
  set w : ℝ := y ^ (1 - β)
  have hw_ge_Bku : (128 / ε) * (κ : ℝ) * uκ ≤ w := by
    have h1 : (B * (κ : ℝ) * uκ) ^ ((8 / ε) * (1 - β)) ≤ w := by
      rw [Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hy_lb (by linarith)
    have h78 : (7 / 8 : ℝ) ≤ 1 - β := by linarith
    have hexp_ge1 : 1 ≤ (8 / ε) * (1 - β) := by
      have h7 : (7 : ℝ) ≤ 7 / ε := (le_div_iff₀ hε0).mpr (by linarith)
      calc (1 : ℝ) ≤ (8 / ε) * (7 / 8 : ℝ) := by
            linarith [show (8 / ε) * (7 / 8 : ℝ) = 7 / ε by ring]
        _ ≤ (8 / ε) * (1 - β) := mul_le_mul_of_nonneg_left h78 (by positivity)
    have h2 : B * (κ : ℝ) * uκ ≤ (B * (κ : ℝ) * uκ) ^ ((8 / ε) * (1 - β)) := by
      conv_lhs => rw [show B * (κ : ℝ) * uκ = (B * (κ : ℝ) * uκ) ^ (1 : ℝ) by
        rw [Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge1
    have hB128 : 128 / ε ≤ B := by
      simp only [B, B0]
      rw [show 2 * (64 * Real.exp 18 / ε) = (128 * Real.exp 18) / ε by ring]
      have := Real.one_le_exp (show (0 : ℝ) ≤ 18 by norm_num)
      exact div_le_div_of_nonneg_right (by linarith) hε0.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB128 (by linarith)) (by linarith)).trans (h2.trans h1)
  have hw_gt_2k : 2 * (κ : ℝ) < w := by
    have : (128 : ℝ) ≤ 128 / ε := (le_div_iff₀ hε0).mpr (by linarith); nlinarith
  have hw2 : 2 ≤ w := by linarith
  have hwy : w ≤ y := by
    calc w ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = y := Real.rpow_one y
  let P1 : Finset ℕ := (primesUpTo y).filter (fun p : ℕ => w < (p : ℝ))
  have hP1 : ∀ p ∈ P1, p ∈ primesUpTo y ∧ κ < p := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hp'.1, by exact_mod_cast (show (κ : ℝ) < (p : ℝ) by linarith [hp'.2])⟩
  have hP1_2k : ∀ p ∈ P1, 2 * (κ : ℝ) < (p : ℝ) := fun p hp =>
    lt_trans hw_gt_2k (Finset.mem_filter.mp hp).2
  let r : ℕ := ⌊(1 + ε / 4) * u / (1 - β)⌋₊ + 1
  have hr_gt : (1 + ε / 4) * u < (1 - β) * (r : ℝ) := by
    have hlt : (1 + ε / 4) * u / (1 - β) < (r : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have := (div_lt_iff₀ (show 0 < 1 - β by linarith)).mp hlt; linarith
  have hr_ub : (r : ℝ) ≤ (1 + (3 / 4 : ℝ) * ε) * u := by
    have hfl : ((⌊(1 + ε / 4) * u / (1 - β)⌋₊ : ℕ) : ℝ) ≤ (1 + ε / 4) * u / (1 - β) :=
      Nat.floor_le (div_nonneg (by positivity) (by linarith))
    have hrat : (1 + ε / 4) / (1 - β) ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 + ε / 2) * (1 - β) - (1 + ε / 4) = (ε / 16) * (2 - ε) := by
        simp only [β]; ring
      nlinarith
    have h1 : (1 + ε / 4) * u / (1 - β) ≤ (1 + ε / 2) * u := by
      rw [mul_comm (1 + ε / 4) u, mul_div_assoc, mul_comm u]
      exact mul_le_mul_of_nonneg_right hrat (by linarith)
    have h2 : (1 : ℝ) ≤ (ε / 4) * u := by
      have : 4 / ε ≤ u := by rw [hu_eq]; nlinarith
      have := (div_le_iff₀ hε0).mp this; linarith
    have hrc : (r : ℝ) = ((⌊(1 + ε / 4) * u / (1 - β)⌋₊ : ℕ) : ℝ) + 1 := by
      push_cast [r]; rfl
    linarith
  have hr_2u : (r : ℝ) ≤ 2 * u := hr_ub.trans (by nlinarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let a : Fin κ → ℤ := fun i => (i.1 : ℤ)
  let actOf : SieveOutcome y κ → Finset ℕ := fun σ =>
    P1.filter (fun p : ℕ => ∃ hp : p ∈ primesUpTo y, σ ⟨p, hp⟩ ≠ fun _ => false)
  let E : Finset (SieveOutcome y κ) :=
    Finset.univ.filter (fun σ => actOf σ ∈ P1.powersetCard r)
  let t : ℕ → ℝ := fun p => (κ : ℝ) / ((p : ℝ) - (κ : ℝ))
  let W1 : ℝ := ∏ p ∈ P1, (1 - (κ : ℝ) / (p : ℝ))
  have hQE_eq : ∑ σ ∈ E, kubiliusLaw y a σ =
      W1 * ∑ S ∈ P1.powersetCard r, ∏ p ∈ S, t p :=
    canonical_esymm_event_prob P1 hP1 hP1_2k r
  have h4k_u : 4 * (κ : ℝ) ≤ u := by rw [hu_eq]; nlinarith
  rcases large_prime_window_bounds hε0 hε1 hκ hy hly_ge hw2 hwy h4k_u hP1_2k with
    ⟨hW1_ge, hS_ge⟩
  have huκ_ge4 : 4 ≤ uκ := ((le_div_iff₀ hε0).mpr (by linarith)).trans huκ_lb
  have hu_ge4 : 4 ≤ u :=
    huκ_ge4.trans (by rw [hu_eq]; exact le_mul_of_one_le_left (by linarith) hκr)
  have ht_bounds : ∀ p ∈ P1, 0 ≤ t p ∧ t p ≤ 2 * (κ : ℝ) / w := fun p hp => by
    have hpw : w < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hp2k : 2 * (κ : ℝ) < (p : ℝ) := hP1_2k p hp
    have hpk : 0 < (p : ℝ) - (κ : ℝ) := by linarith
    refine ⟨div_nonneg (Nat.cast_nonneg κ) hpk.le,
      (div_le_div_iff₀ hpk (show 0 < w by linarith)).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left hpw.le (Nat.cast_nonneg κ)).trans
      ((mul_le_mul_of_nonneg_left (show (p : ℝ) ≤ 2 * ((p : ℝ) - (κ : ℝ)) by linarith)
        (Nat.cast_nonneg κ)).trans (le_of_eq (by ring)))
  have hr_lb' : (1 + ε / 4) * u ≤ (1 - ε / 8) * (r : ℝ) := by
    have h1b : 0 < 1 - ε / 8 := by linarith
    have hlt := Nat.lt_floor_add_one ((1 + ε / 4) * u / (1 - β))
    have hrc : (r : ℝ) = ((⌊(1 + ε / 4) * u / (1 - β)⌋₊ : ℕ) : ℝ) + 1 := by
      dsimp only [r]; push_cast; rfl
    exact (div_le_iff₀' h1b).mp (by dsimp only [β] at hlt hrc; linarith)
  have hu_le_r : u ≤ (r : ℝ) := by
    have h1 := mul_le_of_le_one_left hr_pos.le (show 1 - ε / 8 ≤ 1 by linarith)
    have h2 : 0 ≤ (ε / 4) * u := mul_nonneg (div_nonneg hε0.le (by norm_num)) (by linarith)
    linarith
  have hQE_ge : (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) ≤ ∑ σ ∈ E, kubiliusLaw y a σ := by
    rw [hQE_eq]
    exact esymm_euler_lower P1 t hε0 hε1 hκr hu_eq (by linarith) (by linarith)
      hw_ge_Bku hr_pos hu_le_r hr_2u hr_ub hW1_ge hS_ge ht_bounds
  have hatom : ∀ σ ∈ E, kubiliusLaw y a σ ≤ y ^ (-((1 - β) * (r : ℝ))) :=
    canonical_esymm_atom_le hy P1 hP1 (fun p hp => (Finset.mem_filter.mp hp).2.le)
  rcases tenenbaum_lower_rpow_combine hε0 hε1 hy (by linarith : 0 < x)
      hu_ge4 huκ_lb hκr hB0_ge rfl hy_lb hlx_eq hr_lb' with
    ⟨hsupp_le, hgoal_le⟩
  have hlb := kubiliusTV_ge_event_sub_support (show 1 ≤ x by linarith)
    (Real.rpow_nonneg (show 0 ≤ y by linarith) _) a E hatom
  exact hgoal_le.trans ((show (1 / 2 : ℝ) * (B0 * uκ) ^ (-(1 + (3 / 4 : ℝ) * ε) * u) ≤
    (∑ σ ∈ E, kubiliusLaw y a σ) - x * y ^ (-((1 - β) * (r : ℝ))) by
      dsimp only [β]; linarith [hQE_ge, hsupp_le]).trans hlb)

/-- Matching odd-`x` discretization lower bound: for all `κ ≥ 1`, all `a : Fin κ → ℤ`,
all `m ≥ 1`, and all `y ≥ 2`, `kubiliusTV (2m + 1) y a ≥ 1 / (2(2m + 1))`, showing the
polynomial `x^(-1 + ε)` term in `kubiliusTV_le_tenenbaum_uniform` is optimal up to `x^ε`. -/
theorem kubiliusTV_odd_ge_inv {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 2 ≤ y) :
    1 / (2 * (2 * (m : ℝ) + 1)) ≤ kubiliusTV (2 * (m : ℝ) + 1) y a := by
  let p2 : primesUpTo y := ⟨2, mem_primesUpTo_of_le Nat.prime_two hy⟩
  let i0 : Fin κ := ⟨0, by omega⟩
  set x : ℝ := 2 * (m : ℝ) + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx1 : 1 ≤ x := by simp only [x]; linarith
  have hfloor : ⌊x⌋₊ = 2 * m + 1 := by
    rw [show x = ((2 * m + 1 : ℕ) : ℝ) by simp only [x]; push_cast; ring,
      Nat.floor_natCast]
  let E : Finset (SieveOutcome y κ) := Finset.univ.filter (fun σ => σ p2 i0 = true)
  have hQ : ∑ σ ∈ E, kubiliusLaw y a σ = (1 / 2 : ℝ) := by
    simpa [E, p2] using kubiliusLaw_marginal y a p2 i0
  have hP_card : ∑ σ ∈ E, empiricalLaw x y a σ =
      (((Finset.Icc 1 (2 * m + 1)).filter
        (fun n : ℕ => (2 : ℤ) ∣ (n : ℤ) - a i0)).card : ℝ) / x := by
    have hx_eq : ((⌊x⌋₊ : ℕ) : ℝ) = x := by rw [hfloor]; simp only [x]; push_cast; ring
    simp only [empiricalLaw, ← finset_sum_div, hx_eq]
    congr 1; norm_cast
    rw [hfloor, ← Finset.card_biUnion]
    · congr 1; ext n
      simp only [E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h2, h1, rfl⟩
        refine ⟨h1, ?_⟩
        dsimp only [empiricalProfile, p2] at h2
        push_cast at h2
        by_contra hnd; rw [if_neg hnd] at h2; exact Bool.false_ne_true h2
      · rintro ⟨h1, h2⟩
        exact ⟨empiricalProfile y a n, by simp [empiricalProfile, p2, h2], h1, rfl⟩
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  set cnt := ((Finset.Icc 1 (2 * m + 1)).filter (fun n : ℕ => (2 : ℤ) ∣ (n : ℤ) - a i0)).card
  have hcnt : cnt = m ∨ cnt = m + 1 := by
    rcases unique_residue_mod_prime (by norm_num : 0 < 2) (a i0) with ⟨r, hr, huniq⟩
    have hfilt : (Finset.Icc 1 (2 * m + 1)).filter (fun n : ℕ => (2 : ℤ) ∣ (n : ℤ) - a i0) =
        (Finset.Icc 1 (2 * m + 1)).filter (fun n => n % 2 = r) := by
      ext n; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, dvd_sub_iff_mod]
      exact ⟨fun h => huniq (n % 2) ⟨Finset.mem_range.mpr (Nat.mod_lt n (by norm_num)), h⟩,
        fun h => h ▸ hr.2⟩
    have happrox := card_Icc_mod_eq_approx (2 * m + 1) (by norm_num : 0 < 2) r
      (Finset.mem_range.mp hr.1)
    rw [show (2 * m + 1) / 2 = m by omega] at happrox
    dsimp only [cnt]; rwa [hfilt]
  have hvar := (kubiliusTV_eq_sup_event hx1 y a).1 E
  rw [hP_card, hQ] at hvar
  have hx_pos : 0 < x := by linarith
  have habs : |(cnt : ℝ) / x - (1 / 2 : ℝ)| = 1 / (2 * x) := by
    rcases hcnt with h | h <;> rw [h]
    · rw [show (m : ℝ) / x - (1 / 2 : ℝ) = -(1 / (2 * x)) by
        simp only [x]; field_simp; ring, abs_neg, abs_of_pos (by positivity)]
    · push_cast
      rw [show ((m : ℝ) + 1) / x - (1 / 2 : ℝ) = 1 / (2 * x) by
        simp only [x]; field_simp; ring, abs_of_pos (by positivity)]
  rwa [habs] at hvar

end Mathoverflow371011

theorem OMA.solution : type_of% @OMA.S_mo_371011.main :=
  Mathoverflow371011.mathoverflow_371011

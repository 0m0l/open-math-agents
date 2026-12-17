import OMAReductions.R_oeis_a393131_R1
import Mathlib

/-!
A composite odd squarefree integer `m = 2 * n + 1` satisfying `p - 1 ∣ n` for every prime
`p ∣ m` has Solovay–Strassen subgroup index `a n = 2` (`OMA.R_oeis_a393131_R1.H1`):
- By Fermat's little theorem and the Chinese remainder theorem (`Squarefree m`), every unit
  `r` modulo `m` satisfies `r ^ n ≡ 1 [MOD m]`.
- For every `r` coprime to `m`, `jacobiOfUnit r m = ∏_{p ∣ m} legendreSym p r ∈ {1, -1}`, so
  `r` passes the congruence iff `jacobiOfUnit r m = 1`.
- Picking a quadratic non-residue at `p₀ = m.minFac` and `1` modulo `m / p₀` gives a unit `u`
  with `jacobiOfUnit u m = -1`, and multiplication by `u` modulo `m` pairs the passing units
  bijectively with the non-passing units.
-/

open OMA.S_oeis_a393131

section Helpers

private def jFactor (p r : ℕ) : ℤ :=
  if (List.range p).any (fun x => (x * x) % p == r % p) then (1 : ℤ) else -1

private lemma jFactor_eq_one_or_neg_one (p r : ℕ) :
    jFactor p r = 1 ∨ jFactor p r = -1 := by
  unfold jFactor
  split_ifs <;> simp

private lemma list_prod_one_or_neg_one : ∀ L : List ℤ,
    (∀ x ∈ L, x = 1 ∨ x = -1) → L.prod = 1 ∨ L.prod = -1
  | [], _ => Or.inl rfl
  | x :: t, hx => by
    have ht := list_prod_one_or_neg_one t (fun y hy => hx y (List.mem_cons_of_mem x hy))
    rcases hx x List.mem_cons_self with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]

private lemma jacobiOfUnit_eq_one_or_neg_one (r m : ℕ) :
    jacobiOfUnit r m = 1 ∨ jacobiOfUnit r m = -1 := by
  refine list_prod_one_or_neg_one _ fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨p, -, rfl⟩
  exact jFactor_eq_one_or_neg_one p r

private lemma jacobiOfUnit_one (m : ℕ) : jacobiOfUnit 1 m = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hmem : (List.range p).any (fun y => (y * y) % p == 1 % p) = true := by
    rw [List.any_eq_true]
    refine ⟨1, List.mem_range.mpr hpp.one_lt, by simp⟩
  simp [hmem]

private lemma jFactor_eq_legendreSym {p r : ℕ} (hp : p.Prime) (hrp : Nat.Coprime r p) :
    jFactor p r = @legendreSym p ⟨hp⟩ (r : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr0 : (r : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, ← hp.coprime_iff_not_dvd, Nat.coprime_comm]
  have hiff : (List.range p).any (fun x => (x * x) % p == r % p) = true ↔ IsSquare (r : ZMod p) := by
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨x, -, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      have hcast : ((x * x : ℕ) : ZMod p) = (r : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
      simpa [mul_comm, sq] using hcast.symm
    · rintro ⟨y, hy⟩
      refine ⟨y.val, ZMod.val_lt y, ?_⟩
      have hcast : ((y.val * y.val : ℕ) : ZMod p) = (r : ZMod p) := by
        simp [hy]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  unfold jFactor
  by_cases hsq : IsSquare (r : ZMod p)
  · have htrue : (List.range p).any (fun x => (x * x) % p == r % p) = true := hiff.mpr hsq
    rw [if_pos htrue, (legendreSym.eq_one_iff' p hr0).mpr hsq]
  · have hfalse : (List.range p).any (fun x => (x * x) % p == r % p) = false :=
      Bool.eq_false_iff.mpr fun h => hsq (hiff.mp h)
    rw [if_neg (by simp [hfalse]), (legendreSym.eq_neg_one_iff' p).mpr hsq]

private lemma list_prod_map_mul {α : Type*} : ∀ (L : List α) (f g : α → ℤ),
    (L.map (fun x => f x * g x)).prod = (L.map f).prod * (L.map g).prod
  | [], _, _ => by simp
  | a :: t, f, g => by
    simp only [List.map_cons, List.prod_cons, list_prod_map_mul t f g]
    ring

private lemma jacobiOfUnit_mul_mod {m u r : ℕ} (_hm0 : m ≠ 0)
    (hu : Nat.Coprime u m) (hr : Nat.Coprime r m) :
    jacobiOfUnit ((u * r) % m) m = jacobiOfUnit u m * jacobiOfUnit r m := by
  have hmap : m.primeFactorsList.map (fun p =>
        if (List.range p).any (fun x => (x * x) % p == ((u * r) % m) % p) then (1 : ℤ) else -1) =
      m.primeFactorsList.map (fun p =>
        (if (List.range p).any (fun x => (x * x) % p == u % p) then (1 : ℤ) else -1) *
        (if (List.range p).any (fun x => (x * x) % p == r % p) then (1 : ℤ) else -1)) := by
    refine List.map_congr_left fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    have hup : Nat.Coprime u p := hu.coprime_dvd_right hpm
    have hrp : Nat.Coprime r p := hr.coprime_dvd_right hpm
    have hurm_mod : ((u * r) % m) % p = (u * r) % p := Nat.mod_mod_of_dvd (u * r) hpm
    have hurp : Nat.Coprime ((u * r) % m) p := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm _ p, Nat.gcd_rec p _, hurm_mod,
        ← Nat.gcd_rec p _, Nat.gcd_comm p _]
      exact (hup.mul_left hrp).gcd_eq_one
    change jFactor p ((u * r) % m) = jFactor p u * jFactor p r
    rw [jFactor_eq_legendreSym hpp hurp, jFactor_eq_legendreSym hpp hup,
      jFactor_eq_legendreSym hpp hrp]
    have : Fact p.Prime := ⟨hpp⟩
    have hcast : (((u * r) % m : ℕ) : ZMod p) = ((u * r : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hurm_mod
    have hleg : legendreSym p (((u * r) % m : ℕ) : ℤ) =
        legendreSym p ((u * r : ℕ) : ℤ) := by
      simp only [legendreSym, Int.cast_natCast, hcast]
    rw [hleg, Nat.cast_mul, legendreSym.mul]
  unfold jacobiOfUnit
  rw [hmap, list_prod_map_mul]

private lemma list_prod_dvd_of_coprime : ∀ {L : List ℕ} {k : ℕ},
    (∀ p ∈ L, p.Prime) → L.Nodup → (∀ p ∈ L, p ∣ k) → L.prod ∣ k
  | [], _, _, _, _ => one_dvd _
  | p :: t, k, hpr, hnd, hdvd => by
    simp only [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p List.mem_cons_self
    have htdvd : t.prod ∣ k := list_prod_dvd_of_coprime
      (fun q hq => hpr q (List.mem_cons_of_mem p hq)) hnd.2
      (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hcop : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ p) → Nat.Coprime p L.prod := by
      intro L hL
      induction L with
      | nil => exact Nat.coprime_one_right _
      | cons q r ihr =>
        have hq := hL q List.mem_cons_self
        exact ((Nat.coprime_primes hp hq.1).mpr hq.2.symm).mul_right
          (ihr fun z hz => hL z (List.mem_cons_of_mem q hz))
    exact (hcop t fun q hq => ⟨hpr q (List.mem_cons_of_mem p hq), fun heq => hnd.1 (heq ▸ hq)⟩).mul_dvd_of_dvd_of_dvd
      (hdvd p List.mem_cons_self) htdvd

private lemma unit_pow_modEq_one {m n r : ℕ} (hm : Squarefree m) (hm3 : 3 ≤ m)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ m → p - 1 ∣ n) (hr : Nat.Coprime r m) :
    r ^ n ≡ 1 [MOD m] := by
  have hm0 : m ≠ 0 := by omega
  have hrpos : 0 < r := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.coprime_zero_left] at hr
    omega
  have hr1 : 1 ≤ r ^ n := Nat.one_le_pow n r hrpos
  have hdvd : ∀ p ∈ m.primeFactorsList, p ∣ r ^ n - 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    have hcop : Nat.Coprime r p := hr.coprime_dvd_right hpm
    have hfermat : r ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hpp hcop
    obtain ⟨k, hk⟩ := hdiv p hpp hpm
    have hrn : r ^ n ≡ 1 [MOD p] := by
      rw [hk, pow_mul]
      simpa only [one_pow] using hfermat.pow k
    exact (Nat.modEq_iff_dvd' hr1).mp hrn.symm
  have hprod_dvd : m.primeFactorsList.prod ∣ r ^ n - 1 :=
    list_prod_dvd_of_coprime (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
      hm.nodup_primeFactorsList hdvd
  rw [Nat.prod_primeFactorsList hm0] at hprod_dvd
  exact ((Nat.modEq_iff_dvd' hr1).mpr hprod_dvd).symm

private lemma list_prod_neg_one_of_unique {L : List ℕ} {p₀ : ℕ} {f : ℕ → ℤ}
    (hnodup : L.Nodup) (hp0 : p₀ ∈ L) (hf0 : f p₀ = -1)
    (hrest : ∀ p ∈ L, p ≠ p₀ → f p = 1) : (L.map f).prod = -1 := by
  induction L with
  | nil => simp at hp0
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    by_cases ha : a = p₀
    · have ht : (t.map f).prod = 1 :=
        List.prod_eq_one fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact hrest q (List.mem_cons_of_mem a hq) (fun hq' => hnodup.1 (ha ▸ hq' ▸ hq))
      simp [ha, hf0, ht]
    · have hmem : p₀ ∈ t := by
        rcases List.mem_cons.mp hp0 with h | h
        · exact False.elim (ha h.symm)
        · exact h
      have hfa : f a = 1 := hrest a List.mem_cons_self ha
      simp [hfa, ih hnodup.2 hmem (fun q hq => hrest q (List.mem_cons_of_mem a hq))]

private lemma coprime_of_mod_eq {u a k : ℕ} (hmod : u % k = a % k) (ha : Nat.Coprime a k) :
    Nat.Coprime u k := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm u k, Nat.gcd_rec k u, hmod,
    ← Nat.gcd_rec k a, Nat.gcd_comm k a]
  exact ha.gcd_eq_one

private lemma exists_neg_jacobi_unit {m : ℕ} (hm : Squarefree m) (hm3 : 3 ≤ m)
    (hodd : ¬ 2 ∣ m) : ∃ u : ℕ, u < m ∧ Nat.Coprime u m ∧ jacobiOfUnit u m = -1 := by
  have hm0 : m ≠ 0 := by omega
  let p₀ := m.minFac
  have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
  have hp₀_dvd : p₀ ∣ m := Nat.minFac_dvd m
  have hp₀_ne2 : p₀ ≠ 2 := fun h => hodd (h ▸ hp₀_dvd)
  have hmul_eq : p₀ * (m / p₀) = m := Nat.mul_div_cancel' hp₀_dvd
  have hcop_pq : Nat.Coprime p₀ (m / p₀) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd p₀ (m / p₀) * Nat.gcd p₀ (m / p₀) ∣ p₀ * (m / p₀) :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [hmul_eq] at hd1
    exact Nat.isUnit_iff.mp (hm _ hd1)
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hrc : ringChar (ZMod p₀) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp₀_ne2
  obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare hrc
  have ha_ne0 : a ≠ 0 := fun h => ha_nsq (h ▸ ⟨0, (zero_mul 0).symm⟩)
  have ha_val_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => by
    apply ha_ne0
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
  have ha_val_lt : a.val < p₀ := ZMod.val_lt a
  have ha_cop : Nat.Coprime a.val p₀ := (hp₀.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd ha_val_pos h
    omega).symm
  obtain ⟨u₀, hu₀_p, hu₀_q⟩ := Nat.chineseRemainder hcop_pq a.val 1
  let u := u₀ % m
  have hu_lt : u < m := Nat.mod_lt _ (by omega)
  have hu_mod_m : u ≡ u₀ [MOD m] := Nat.mod_modEq u₀ m
  have hu_mod_p : u ≡ a.val [MOD p₀] := (hu_mod_m.of_dvd hp₀_dvd).trans hu₀_p
  have hu_mod_q : u ≡ 1 [MOD (m / p₀)] := (hu_mod_m.of_dvd (Nat.div_dvd_of_dvd hp₀_dvd)).trans hu₀_q
  have hu_cop_p : Nat.Coprime u p₀ := coprime_of_mod_eq hu_mod_p ha_cop
  have hu_cop_q : Nat.Coprime u (m / p₀) := coprime_of_mod_eq hu_mod_q (Nat.coprime_one_left _)
  have hu_cop : Nat.Coprime u m := by
    rw [← hmul_eq]
    exact hu_cop_p.mul_right hu_cop_q
  refine ⟨u, hu_lt, hu_cop, ?_⟩
  unfold jacobiOfUnit
  refine list_prod_neg_one_of_unique hm.nodup_primeFactorsList
    ((Nat.mem_primeFactorsList_iff_dvd hm0 hp₀).mpr hp₀_dvd) ?_ ?_
  · have hucop : Nat.Coprime u p₀ := hu_cop_p
    have hnsq_u : ¬ IsSquare (u : ZMod p₀) := by
      have hcast : (u : ZMod p₀) = (a.val : ZMod p₀) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu_mod_p
      rw [hcast, ZMod.natCast_zmod_val]
      exact ha_nsq
    change jFactor p₀ u = -1
    rw [jFactor_eq_legendreSym hp₀ hucop]
    exact (legendreSym.eq_neg_one_iff' p₀).mpr hnsq_u
  · intro p hp_mem hp_ne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hpq : p ∣ m / p₀ := by
      rw [← hmul_eq] at hpm
      rcases hpp.dvd_mul.mp hpm with hp_p0 | hp_q
      · exact False.elim (hp_ne ((Nat.prime_dvd_prime_iff_eq hpp hp₀).mp hp_p0))
      · exact hp_q
    have hu_mod_p' : u ≡ 1 [MOD p] := hu_mod_q.of_dvd hpq
    have hucop' : Nat.Coprime u p := hu_cop.coprime_dvd_right hpm
    have hsq_u : IsSquare (u : ZMod p) := by
      have hcast : (u : ZMod p) = ((1 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu_mod_p'
      rw [hcast, Nat.cast_one]
      exact ⟨1, (one_mul 1).symm⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hu_zne : (u : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff, ← hpp.coprime_iff_not_dvd, Nat.coprime_comm]
    change jFactor p u = 1
    rw [jFactor_eq_legendreSym hpp hucop']
    exact (legendreSym.eq_one_iff' p hu_zne).mpr hsq_u

end Helpers

theorem OMA.solution : OMA.R_oeis_a393131_R1.H1 := by
  intro n hn hm hcomp hdiv
  set m := 2 * n + 1 with hm_def
  have hm3 : 3 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  have hodd : ¬ 2 ∣ m := by omega
  let units := (Finset.range m).filter (fun r => Nat.Coprime r m)
  let passing := units.filter (fun r =>
    (Int.ofNat r ^ n) % (m : ℤ) = jacobiOfUnit r m % (m : ℤ))
  have hpassing_iff : ∀ r ∈ units, r ∈ passing ↔ jacobiOfUnit r m = 1 := by
    intro r hr
    have hrcop : Nat.Coprime r m := (Finset.mem_filter.mp hr).2
    have hmod_nat : r ^ n % m = 1 := by
      have h := unit_pow_modEq_one hm hm3 hdiv hrcop
      change r ^ n % m = 1 % m at h
      rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at h
    have hmod_int : (Int.ofNat r ^ n) % (m : ℤ) = 1 := by
      change ((r : ℤ) ^ n) % (m : ℤ) = 1
      norm_cast
    simp only [passing, Finset.mem_filter, hr, true_and, hmod_int]
    rcases jacobiOfUnit_eq_one_or_neg_one r m with hj | hj <;> rw [hj]
    · have h1m : (1 : ℤ) % (m : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      simp [h1m]
    · have hm1 : (-1 : ℤ) % (m : ℤ) ≠ 1 := by
        have hlt : 0 ≤ (-1 : ℤ) % (m : ℤ) ∧ (-1 : ℤ) % (m : ℤ) < m :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hdvd : (m : ℤ) ∣ (-1 : ℤ) - (-1 : ℤ) % (m : ℤ) := by
          refine ⟨(-1 : ℤ) / (m : ℤ), ?_⟩
          linarith [Int.mul_ediv_add_emod (-1 : ℤ) (m : ℤ)]
        intro heq
        rw [heq] at hdvd
        have hle : (m : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (by simpa using hdvd.neg_right)
        omega
      simp [hm1.symm]
  have h1_mem_units : 1 ∈ units :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left m⟩
  have h1_mem_passing : 1 ∈ passing :=
    (hpassing_iff 1 h1_mem_units).mpr (jacobiOfUnit_one m)
  have hpassing_pos : 0 < passing.card := Finset.card_pos.mpr ⟨1, h1_mem_passing⟩
  obtain ⟨u, hu_lt, hu_cop, hu_jac⟩ := exists_neg_jacobi_unit hm hm3 hodd
  have hbij : passing.card = (units \ passing).card := by
    refine Finset.card_bij (fun r _ => (u * r) % m) ?_ ?_ ?_
    · intro r hr
      have hr_u : r ∈ units := Finset.mem_filter.mp hr |>.1
      have hr_cop : Nat.Coprime r m := (Finset.mem_filter.mp hr_u).2
      have hr_jac : jacobiOfUnit r m = 1 := (hpassing_iff r hr_u).mp hr
      have hfr_cop : Nat.Coprime ((u * r) % m) m := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm _ m, Nat.gcd_rec m _,
          Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.gcd_rec m _, Nat.gcd_comm m _]
        exact (hu_cop.mul_left hr_cop).gcd_eq_one
      have hfr_u : (u * r) % m ∈ units :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hfr_cop⟩
      have hfr_jac : jacobiOfUnit ((u * r) % m) m = -1 := by
        rw [jacobiOfUnit_mul_mod hm0 hu_cop hr_cop, hu_jac, hr_jac, mul_one]
      refine Finset.mem_sdiff.mpr ⟨hfr_u, fun hmem => ?_⟩
      have h1 := (hpassing_iff ((u * r) % m) hfr_u).mp hmem
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      have hr₁_lt : r₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
      have hr₂_lt : r₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1
      have hcast : ((u * r₁ : ℕ) : ZMod m) = ((u * r₂ : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
      let hu_unit := ZMod.unitOfCoprime u hu_cop
      have hmul : (hu_unit : ZMod m) * (r₁ : ZMod m) = (hu_unit : ZMod m) * (r₂ : ZMod m) := by
        rw [show (hu_unit : ZMod m) = (u : ZMod m) from ZMod.coe_unitOfCoprime u hu_cop]
        simpa [Nat.cast_mul] using hcast
      have hr_zmod : (r₁ : ZMod m) = (r₂ : ZMod m) := by
        have h' := congrArg (fun z : ZMod m => ((hu_unit⁻¹ : (ZMod m)ˣ) : ZMod m) * z) hmul
        simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'
      have hval := congrArg ZMod.val hr_zmod
      rwa [ZMod.val_natCast_of_lt hr₁_lt, ZMod.val_natCast_of_lt hr₂_lt] at hval
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hs_u, hs_np⟩
      have hs_lt : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs_u).1
      have hs_cop : Nat.Coprime s m := (Finset.mem_filter.mp hs_u).2
      have hs_jac : jacobiOfUnit s m = -1 := by
        rcases jacobiOfUnit_eq_one_or_neg_one s m with h1 | h1
        · exact False.elim (hs_np ((hpassing_iff s hs_u).mpr h1))
        · exact h1
      let hu_unit := ZMod.unitOfCoprime u hu_cop
      let r_z : ZMod m := (hu_unit⁻¹ : (ZMod m)ˣ) * (s : ZMod m)
      let r : ℕ := r_z.val
      have hr_lt : r < m := ZMod.val_lt r_z
      have hu_inv_unit : IsUnit (r_z) := (hu_unit⁻¹).isUnit.mul (ZMod.unitOfCoprime s hs_cop).isUnit
      have hr_cop : Nat.Coprime r m := (ZMod.isUnit_iff_coprime r m).mp (by
        simpa [r, ZMod.natCast_zmod_val] using hu_inv_unit)
      have hr_u : r ∈ units := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_cop⟩
      have hmod_s : (u * r) % m = s := by
        have hz : ((u * r : ℕ) : ZMod m) = (s : ZMod m) := by
          calc ((u * r : ℕ) : ZMod m)
              = (hu_unit : ZMod m) * (r : ZMod m) := by
                rw [Nat.cast_mul, ZMod.coe_unitOfCoprime]
            _ = (hu_unit : ZMod m) * r_z := by
                rw [ZMod.natCast_zmod_val]
            _ = (s : ZMod m) := by
                dsimp [r_z]
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        have hmEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
        change (u * r) % m = s % m at hmEq
        rwa [Nat.mod_eq_of_lt hs_lt] at hmEq
      have hr_jac : jacobiOfUnit r m = 1 := by
        have h := jacobiOfUnit_mul_mod hm0 hu_cop hr_cop
        rw [hmod_s, hs_jac, hu_jac] at h
        linarith
      exact ⟨r, (hpassing_iff r hr_u).mpr hr_jac, hmod_s⟩
  have hcard_total : units.card = 2 * passing.card := by
    have hsub : passing ⊆ units := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  change units.card / passing.card = 2
  rw [hcard_total, Nat.mul_div_cancel _ hpassing_pos]

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1

/-!
# Bounding prime powers by counting chain starts

Credit: @ywy0728qq-eng

Let T contain the odd primes occurring to exponent one. Chain together
y and 2*y-1 when both are in T. We ask only for bounds on the number of
other odd primes and on the number of starts of these chains. No bound on
a prime, an exponent, or a chain length is assumed.

The key is to delete one small start while tracking the exact rational
product. Either the number of starts decreases, or the next start is
forced. An infinite sequence of forced steps is ruled out by Euler's
theorem. The argument bounds every full prime power, including 2^a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2

-- Count distinct repeated odd primes, without their multiplicities.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ K

-- Count starts, without bounding the lengths of the chains.
def H2 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (T.filter (fun p => (p+1)/2 ∉ T)).card ≤ J

/-- A subset of the odd primes cannot be closed under the map p ↦ 2p - 1.
The term at index φ(p) is both larger than p and divisible by p. -/
theorem no_infinite_chain (P : ℕ → Prop)
    (step : ∀ p, P p → p.Prime ∧ 2 < p ∧ P (2*p-1)) (p : ℕ) (hp : P p) : False := by
  obtain ⟨prime, big, _⟩ := step p hp
  have along (i : ℕ) : P (2^i * (p-1) + 1) := by
    induction i with
    | zero => simpa [Nat.sub_add_cancel prime.pos] using hp
    | succ i ih =>
      have next := (step _ ih).2.2
      rw [pow_succ', mul_assoc]
      convert next using 1
      omega
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two prime).mpr (by omega)
  have hd : p ∣ 2^p.totient * (p-1) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (((Nat.ModEq.pow_totient cop).mul_right (p-1)).add_right 1).trans ?_
    rw [one_mul, Nat.sub_add_cancel prime.pos]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  have eq := (Nat.prime_dvd_prime_iff_eq prime (step _ (along p.totient)).1).mp hd
  have hpow : 1 < 2^p.totient :=
    Nat.one_lt_pow (Nat.totient_pos.mpr prime.pos).ne' (by decide)
  have := Nat.mul_lt_mul_of_pos_right hpow (show 0 < p-1 by omega)
  omega

/-- The reciprocal product loses at most twice the mass of the chain starts.
For every non-start its parent has exactly twice its weight. -/
theorem start_mass (X S : Finset ℕ) (hX : ∀ x ∈ X, 1 < x) (hS : S ⊆ X)
    (link : ∀ x ∈ X, x ∉ S → ∃ y ∈ X, x + 1 = 2*y) :
    1 - (∏ x ∈ X, (x : ℚ) / (x+1)) ≤ 2 * ∑ x ∈ S, 1 / ((x : ℚ)-1) := by
  let w (x : ℕ) := 1 / ((x : ℚ) - 1)
  have pos (x : ℕ) (hx : x ∈ X) : 0 ≤ w x := by
    have hx' : (1:ℚ) < x := by exact_mod_cast hX x hx
    exact one_div_nonneg.mpr (sub_nonneg.mpr hx'.le)
  have loss (Y : Finset ℕ) (hY : Y ⊆ X) :
      1 - (∏ x ∈ Y, (x : ℚ) / (x+1)) ≤ ∑ x ∈ Y, w x := by
    induction Y using Finset.induction_on with
    | empty => simp
    | @insert p T hpt ih =>
      obtain ⟨hp, ht⟩ := Finset.insert_subset_iff.mp hY
      have hp' : (1:ℚ) < p := by exact_mod_cast hX p hp
      have h₁ : 1 - (p : ℚ) / (p+1) ≤ w p := by
        rw [show 1 - (p : ℚ) / (p+1) = 1 / (p+1) by field_simp; ring]
        exact one_div_le_one_div_of_le (by linarith : 0 < (p:ℚ)-1) (by linarith)
      have h₂ : (p : ℚ) / (p+1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h₃ := mul_le_mul_of_nonneg_left (ih ht)
        (show 0 ≤ (p : ℚ) / (p+1) by positivity)
      have h₄ := mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ ∑ x ∈ T, w x from sum_nonneg fun x h => pos x (ht h))
      rw [prod_insert hpt, sum_insert hpt]
      linarith only [h₁, h₃, h₄]
  let parent (x : ℕ) := (x+1)/2
  have edge (x : ℕ) (hx : x ∈ X \ S) : parent x ∈ X ∧ x+1 = 2*parent x := by
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, he⟩ := link x hx hn
    rw [show parent x = y by dsimp [parent]; omega]
    exact ⟨hy, he⟩
  have inj : Set.InjOn parent ↑(X \ S) := by
    intro x hx y hy h
    have ex := (edge x hx).2
    have ey := (edge y hy).2
    omega
  have subset : (X \ S).image parent ⊆ X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (edge x hx).1
  have mass : 2 * ∑ x ∈ X \ S, w x ≤ ∑ x ∈ X, w x := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg subset fun x hx _ => pos x hx)
    rw [Finset.mul_sum, sum_image inj]
    apply sum_le_sum
    intro x hx
    have e : (x : ℚ) + 1 = 2 * (parent x : ℚ) := by exact_mod_cast (edge x hx).2
    have he : (x : ℚ) - 1 = 2 * ((parent x : ℚ) - 1) := by linarith
    unfold w
    have hy : (1 : ℚ) < parent x := by exact_mod_cast hX _ (edge x hx).1
    have hpos : 0 < (parent x : ℚ) - 1 := sub_pos.mpr hy
    rw [he]
    apply le_of_eq
    field_simp
  change _ ≤ 2 * ∑ x ∈ S, w x
  linarith only [loss X (by exact fun _ hx => hx), mass, sum_sdiff (f := w) hS]

/-- When the product is fixed below one, at least one start stays small. -/
theorem small_start (k : ℕ) (r : ℚ) (hr : r < 1) :
    ∃ M : ℕ, ∀ X S : Finset ℕ, (∀ x ∈ X, 1 < x) → S ⊆ X → S.card ≤ k →
    (∀ x ∈ X, x ∉ S → ∃ y ∈ X, x+1 = 2*y) →
    (∏ x ∈ X, (x : ℚ) / (x+1)) = r → ∃ x ∈ S, x ≤ M := by
  obtain ⟨M, hh⟩ := exists_nat_gt (2 * (k : ℚ) / (1-r))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hh
  refine ⟨M, ?_⟩
  intro X S hx hs hc hl hprod
  by_contra! h
  have hm := start_mass X S hx hs hl
  rw [hprod] at hm
  have bound : (∑ x ∈ S, 1 / ((x : ℚ)-1)) * M ≤ (k : ℚ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℚ) := by
        apply sum_le_sum
        intro x hx'
        have hu : (1 : ℚ) < x := by exact_mod_cast hx x (hs hx')
        have hv : (M : ℚ) + 1 ≤ x := by exact_mod_cast (show M+1 ≤ x from h x hx')
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (sub_pos.mpr hu)]
        linarith
      _ ≤ _ := by simpa using (show (S.card : ℚ) ≤ k by exact_mod_cast hc)
  linarith only [hh, bound, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg M : (0:ℚ) ≤ M)]

/-- A fixed product and a bounded number of chains bound every entry.
Only an odd prime may have a successor. The last entry can be arbitrary. -/
theorem bounded_components (k : ℕ) : ∀ r : ℚ, ∃ B : ℕ, ∀ X S : Finset ℕ,
    (∀ x ∈ X, 1 < x) → S ⊆ X → S.card ≤ k →
    (∀ x ∈ X, x ∉ S → ∃ y ∈ X, 2 < y ∧ y.Prime ∧ x+1 = 2*y) →
    (∏ x ∈ X, (x : ℚ) / (x+1)) = r → ∀ x ∈ X, x ≤ B := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let f := fun x : ℕ => (x : ℚ) / (x+1)
    let V := fun (r : ℚ) (X S : Finset ℕ) =>
      (∀ x ∈ X, 1 < x) ∧ S ⊆ X ∧ S.card ≤ k ∧
      (∀ x ∈ X, x ∉ S → ∃ y ∈ X, 2 < y ∧ y.Prime ∧ x+1 = 2*y) ∧ (∏ x ∈ X, f x) = r
    let bad := fun p : ℕ => ∃ r : ℚ, ∀ B : ℕ, ∃ X S : Finset ℕ,
      V r X S ∧ p ∈ S ∧ ∃ x ∈ X, B < x
    have step (p : ℕ) (hp : bad p) : p.Prime ∧ 2 < p ∧ bad (2*p-1) := by
      obtain ⟨r, hr⟩ := hp
      obtain ⟨X₀, S₀, ⟨_, _, hcard, _, _⟩, hs₀, _⟩ := hr 0
      have hk : 0 < k := lt_of_lt_of_le (Finset.card_pos.mpr ⟨p, hs₀⟩) hcard
      obtain ⟨D, hD⟩ := ih (k-1) (by omega) (r / f p)
      have advance (B : ℕ) : p.Prime ∧ 2 < p ∧ ∃ X S : Finset ℕ,
          V (r / f p) X S ∧ 2*p-1 ∈ S ∧ ∃ x ∈ X, B < x := by
        obtain ⟨X, S, ⟨hx, hs, hc, hl, hprod⟩, hpS, x, hxX, hbig⟩ := hr (B+D+p)
        have hpX := hs hpS
        have hx' : ∀ j ∈ X.erase p, 1 < j := fun j hj => hx j (mem_erase.mp hj).2
        have sub : S.erase p ⊆ X.erase p := by
          intro j hj
          exact mem_erase.mpr ⟨(mem_erase.mp hj).1, hs (mem_erase.mp hj).2⟩
        have hc' : (S.erase p).card ≤ k-1 := by rw [card_erase_of_mem hpS]; omega
        have prod' : (∏ t ∈ X.erase p, f t) = r / f p := by
          have pos := hx p hpX
          apply (eq_div_iff (show f p ≠ 0 by dsimp [f]; positivity)).mpr
          exact (prod_erase_mul _ _ hpX).trans hprod
        have xx : x ∈ X.erase p := mem_erase.mpr ⟨by omega, hxX⟩
        -- Without a child, deleting p decreases the number of starts.
        have bridge : ∃ z ∈ X, z ∉ S ∧ 2 < p ∧ p.Prime ∧ z+1 = 2*p := by
          by_contra no
          have tail : ∀ t ∈ X.erase p, t ∉ S.erase p →
              ∃ y ∈ X.erase p, 2 < y ∧ y.Prime ∧ t+1 = 2*y := by
            intro t ht hn
            obtain ⟨ne, ht⟩ := mem_erase.mp ht
            have nt : t ∉ S := fun hh => hn (mem_erase.mpr ⟨ne, hh⟩)
            obtain ⟨y, hy, h2, hpr, eq⟩ := hl t ht nt
            have yn : y ≠ p := by
              intro hyp
              subst y
              exact no ⟨t, ht, nt, h2, hpr, eq⟩
            exact ⟨y, mem_erase.mpr ⟨yn, hy⟩, h2, hpr, eq⟩
          have := hD (X.erase p) (S.erase p) hx' sub hc' tail prod' x xx
          omega
        obtain ⟨z, hz, _, h2, hpr, eq⟩ := bridge
        have zmem : z ∈ X.erase p := mem_erase.mpr ⟨by omega, hz⟩
        -- Promote the unique child of p to a start.
        refine ⟨hpr, h2, X.erase p, insert z (S.erase p),
          ⟨hx', insert_subset_iff.mpr ⟨zmem, sub⟩, (card_insert_le ..).trans (by omega),
          ?_, prod'⟩, ?_, x, xx, by omega⟩
        · intro t ht hn
          obtain ⟨ne, ht⟩ := mem_erase.mp ht
          have nt : t ∉ S := fun hh => hn (mem_insert_of_mem (mem_erase.mpr ⟨ne, hh⟩))
          have nz : t ≠ z := fun he => hn (mem_insert.mpr (Or.inl he))
          obtain ⟨y, hy, hy2, hyp, ey⟩ := hl t ht nt
          exact ⟨y, mem_erase.mpr ⟨by omega, hy⟩, hy2, hyp, ey⟩
        · rw [show 2*p-1 = z by omega]
          exact mem_insert_self ..
      exact ⟨(advance 0).1, (advance 0).2.1, r / f p, fun B => (advance B).2.2⟩
    intro r
    have bounds (p : ℕ) : ∃ B : ℕ, ∀ X S : Finset ℕ, V r X S → p ∈ S → ∀ x ∈ X, x ≤ B := by
      by_contra! no
      exact no_infinite_chain bad step p ⟨r, no⟩
    choose b hb using bounds
    by_cases hr : r < 1
    · obtain ⟨M, hM⟩ := small_start k r hr
      refine ⟨(range (M+1)).sup b, ?_⟩
      intro X S hx hs hc hl hprod x ht
      have link (y : ℕ) (hy : y ∈ X) (hn : y ∉ S) : ∃ t ∈ X, y+1 = 2*t := by
        obtain ⟨t, ht, _, _, e⟩ := hl y hy hn
        exact ⟨t, ht, e⟩
      obtain ⟨p, hp, hple⟩ := hM X S hx hs hc link hprod
      exact (hb p X S ⟨hx, hs, hc, hl, hprod⟩ hp x ht).trans
        (le_sup (f := b) (mem_range.mpr (by omega : p < M+1)))
    · refine ⟨0, ?_⟩
      intro X S hx _ _ _ eq x h
      exfalso
      apply hr
      rw [← eq]
      have t := prod_lt_prod_of_nonempty (s := X) (f := f) (g := fun _ => (1:ℚ))
        (fun i hi => by have := hx i hi; dsimp [f]; positivity)
        (fun i _ => by dsimp [f]; rw [div_lt_one (by positivity)]; linarith) ⟨x, h⟩
      simpa [f] using t

/-- The prime powers indexing the factors in the unitary divisor sum
are distinct. Their reciprocal abundance product is exactly one half. -/
theorem prime_power_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let X := n.primeFactors.image (fun p => p ^ n.factorization p)
    (∀ x ∈ X, 1 < x) ∧ (∏ x ∈ X, (x : ℚ) / (x+1)) = 1/2 := by
  let C := fun p : ℕ => p ^ n.factorization p
  have ne (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  have inj : Set.InjOn C ↑n.primeFactors := by
    intro p hp q hq he
    have eq := congrArg Nat.primeFactors he
    unfold C at eq
    rw [Nat.primeFactors_prime_pow (ne p hp) (Nat.prime_of_mem_primeFactors hp),
        Nat.primeFactors_prime_pow (ne q hq) (Nat.prime_of_mem_primeFactors hq)] at eq
    simpa using eq
  change (∀ x ∈ n.primeFactors.image C, 1 < x) ∧
    (∏ x ∈ n.primeFactors.image C, (x : ℚ) / (x+1)) = 1/2
  constructor
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact Nat.one_lt_pow (ne p hp) (Nat.prime_of_mem_primeFactors hp).one_lt
  · obtain ⟨npos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod npos.ne'] at hsum
    have numer : (∏ p ∈ n.primeFactors, (C p : ℚ)) = n := by
      rw [← Nat.cast_prod]
      exact congrArg Nat.cast (prod_primeFactors_pow_self npos.ne')
    have denom : (∏ p ∈ n.primeFactors, ((C p : ℚ)+1)) = 2 * (n : ℚ) := by
      calc
        _ = (∏ p ∈ n.primeFactors, ((1 + C p : ℕ) : ℚ)) := by
          apply prod_congr rfl
          intro p _
          rw [Nat.cast_add, Nat.cast_one, add_comm]
        _ = _ := by rw [← Nat.cast_prod, show (∏ p ∈ n.primeFactors, (1 + C p)) = 2*n from hsum,
          Nat.cast_mul, Nat.cast_ofNat]
    rw [prod_image inj, prod_div_distrib, numer, denom]
    field_simp

/-- A bound on every prime power, valid even without the four-prime
restriction from the target. -/
theorem bound_all (K J : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ K →
      (let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
       (T.filter (fun p => (p+1)/2 ∉ T)).card ≤ J) →
      ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B := by
  obtain ⟨B, hB⟩ := bounded_components (K+J+1) (1/2)
  refine ⟨B, ?_⟩
  intro n hn hK hJ
  let C := fun p : ℕ => p ^ n.factorization p
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let V := T.filter (fun p => (p+1)/2 ∉ T)
  let X := n.primeFactors.image C
  let S := X ∩ insert (C 2) (U.image C ∪ V)
  have bound : S.card ≤ K+J+1 := by
    have hu : U.card ≤ K := hK
    have hv : V.card ≤ J := hJ
    have ss : S ⊆ insert (C 2) (U.image C ∪ V) := inter_subset_right
    apply (card_le_card ss).trans
    apply (card_insert_le ..).trans
    exact Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans hu) hv)) le_rfl
  have simple (p : ℕ) (hp : p ∈ T) : C p = p := by
    unfold C
    rw [(mem_filter.mp hp).2.2, pow_one]
  have link : ∀ x ∈ X, x ∉ S → ∃ y ∈ X, 2 < y ∧ y.Prime ∧ x+1 = 2*y := by
    intro x hx hns
    have hnot : x ∉ insert (C 2) (U.image C ∪ V) := fun h => hns (mem_inter.mpr ⟨hx, h⟩)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have p2 : p ≠ 2 := by
      intro e
      exact hnot (mem_insert.mpr (Or.inl (congrArg C e)))
    have pt : p ∈ T := by
      refine mem_filter.mpr ⟨hp, p2, ?_⟩
      by_contra he
      have pu : p ∈ U := mem_filter.mpr ⟨hp, p2, he⟩
      exact hnot (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨p, pu, rfl⟩)))
    have nv : p ∉ V := by
      intro pv
      apply hnot
      rw [simple p pt]
      exact mem_insert_of_mem (mem_union_right _ pv)
    have yt : (p+1)/2 ∈ T := by
      by_contra h
      exact nv (mem_filter.mpr ⟨pt, h⟩)
    obtain ⟨hy, hy2, _⟩ := mem_filter.mp yt
    have prime := Nat.prime_of_mem_primeFactors hy
    have le := prime.two_le
    refine ⟨(p+1)/2, mem_image.mpr ⟨_, hy, simple _ yt⟩, by omega, prime, ?_⟩
    rw [simple p pt]
    obtain ⟨t, ht⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two p2
    omega
  obtain ⟨hx, hprod⟩ := prime_power_product hn
  intro p hp
  exact hB X S hx inter_subset_left bound link hprod (C p) (mem_image.mpr ⟨p, hp, rfl⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨J, hJ⟩
  obtain ⟨B, hB⟩ := bound_all K J
  refine ⟨B, ?_⟩
  intro n hn hfour
  by_cases hd : 2 ∣ n
  · have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
    have hpow := hB n hn (hK n hn hfour) (hJ n hn hfour) 2 h2
    exact (Nat.lt_two_pow_self.le).trans hpow
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1

import OMAStatements.S_oeis_a231571

-- Reduction oeis-a231571.R1
-- Credit: @MMexicann

namespace OMA.R_oeis_a231571_R1

open OMA.S_oeis_a231571 Filter

/-!
# A prime-divisor criterion and exact layers for A231571

For k = 1, 2, 4 define K(k,n) by three elementary tests on divisors.
We show that this is equivalent to λ(n) ∣ k(n-1). The test on square
divisors uses a square-zero element, while the separate obstruction at 32
uses a unit of order eight. Conversely we glue congruences at prime powers.

For context on k-Carmichael numbers see Grau and Oller-Marcén,
https://arxiv.org/abs/1311.3522 and OEIS A231569, A231571.
The layers below count the composites first admitted at each multiplier.
If the successive ratios tend to b > 0 and c, the desired limit is
1/(1+b+bc). Both remaining growth questions involve only divisor tests.
-/

lemma fermat_iff {n m : ℕ} (hn : 1 < n) :
    (∀ a : ℕ, Nat.Coprime a n → a ^ m ≡ 1 [MOD n]) ↔
      carmichaelLambda n ∣ m := by
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  rw [carmichaelLambda, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h u
    apply Units.ext
    have hu := (ZMod.natCast_eq_natCast_iff _ _ n).mpr
      (h _ (ZMod.val_coe_unit_coprime u))
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, Nat.cast_pow, Nat.cast_one,
      ZMod.natCast_zmod_val] using hu
  · intro h a ha
    apply (ZMod.natCast_eq_natCast_iff _ _ n).mp
    have hu := congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) (h (ZMod.unitOfCoprime a ha))
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
      Nat.cast_pow, Nat.cast_one] using hu

lemma square_constraint {n p m : ℕ} (hn : 1 < n) (hs : p ^ 2 ∣ n)
    (hd : carmichaelLambda n ∣ m) : p ∣ m := by
  obtain ⟨k, hk⟩ := hs
  let t := p * k
  have hnt : n = p * t := by rw [hk, pow_two, mul_assoc]
  have ht : 0 < t := by
    by_contra! h
    rw [hnt, Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hn
    exact Nat.not_lt_zero _ hn
  let z : ZMod n := t
  have hz : z ^ 2 = 0 := by
    dsimp only [z]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨k, by rw [hk]; dsimp only [t]; ring⟩
  have hinv : (1 + z) * (1 - z) = 1 := by
    rw [← sq_sub_sq, hz, sub_zero, one_pow]
  let u := Units.mkOfMulEqOne (1 + z) (1 - z) hinv
  have hu : (1 + z) ^ m = 1 := by
    have h := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd u
    exact congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) h
  have hpow (r : ℕ) : (1 + z) ^ r = 1 + (r : ZMod n) * z := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      calc
        _ = 1 + (r + 1 : ZMod n) * z + r * z ^ 2 := by ring
        _ = _ := by rw [hz, mul_zero, add_zero]
  rw [hpow, add_eq_left] at hu
  have hmt : n ∣ m * t := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
    exact hu
  rw [hnt] at hmt
  exact Nat.dvd_of_mul_dvd_mul_right ht hmt

lemma prime_criterion {n m p : ℕ} (hn : 1 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hd : carmichaelLambda n ∣ m) : p - 1 ∣ m := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
  apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
  intro u
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hpn u
  have hv : v ^ m = 1 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd v
  rw [← map_pow, hv, map_one]

lemma no_thirtytwo {n : ℕ} (hn : 1 < n) (hd : carmichaelLambda n ∣ 4 * (n - 1)) :
    ¬ 32 ∣ n := by
  rintro ⟨k, hk⟩
  let z : ZMod n := 4 * (k : ZMod n)
  have h32 : (32 : ZMod n) * k = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (32 * k) n).mpr (dvd_of_eq hk)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hz : 2 * z ^ 2 = 0 := by
    calc
      _ = 32 * (k : ZMod n) * k := by dsimp only [z]; ring
      _ = _ := by rw [h32, zero_mul]
  have h8 : 8 * z = 0 := by
    calc
      _ = 32 * (k : ZMod n) := by dsimp only [z]; ring
      _ = _ := h32
  have h3 : z ^ 3 = 0 := by
    calc
      _ = (2 * z ^ 2) * (2 * k) := by dsimp only [z]; ring
      _ = _ := by rw [hz, zero_mul]
  have h4 : (1 + z) ^ 4 = 1 + 4 * z := by
    calc
      _ = 1 + 4 * z + 3 * (2 * z ^ 2) + (4 + z) * z ^ 3 := by ring
      _ = _ := by rw [hz, h3, mul_zero, mul_zero, add_zero, add_zero]
  have hsq : ((1 + z) ^ 4) ^ 2 = 1 := by
    rw [h4]
    calc
      _ = 1 + 8 * z + 8 * (2 * z ^ 2) := by ring
      _ = _ := by rw [hz, h8, mul_zero, add_zero, add_zero]
  have hinv : (1 + z) * (1 + z) ^ 7 = 1 := by
    rw [← pow_succ']
    simpa only [← pow_mul] using hsq
  let u := Units.mkOfMulEqOne (1 + z) ((1 + z) ^ 7) hinv
  have hu : (1 + z) ^ (4 * (n - 1)) = 1 := by
    have h := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd u
    exact congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) h
  have hodd : n - 1 = 2 * (16 * k - 1) + 1 := by omega
  rw [pow_mul, hodd, pow_succ, pow_mul, hsq, one_pow, one_mul, h4, add_eq_left] at hu
  have h16 : n ∣ 16 * k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 4 * z := by dsimp only [z]; ring
      _ = _ := hu
  have := Nat.le_of_dvd (show 0 < 16 * k by omega) h16
  omega

lemma two_suff {n k a r : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 4) (hn : ¬ 32 ∣ n)
    (hs : ∀ p : ℕ, p^2 ∣ n → p ∣ k) (hdiv : 2^r ∣ n) (ha : Nat.Coprime a n) :
    a ^ (k * (n - 1)) ≡ 1 [MOD 2^r] := by
  by_cases hr : r = 0
  · rw [hr, pow_zero]
    exact Nat.modEq_one
  have h2 : 2 ∣ n := dvd_trans (dvd_pow_self 2 hr) hdiv
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (ha.of_dvd_right h2))
  have hh : ∀ b : Fin 16, b.val % 2 = 1 →
      b.val ^ 2 ≡ 1 [MOD 8] ∧ b.val ^ 4 ≡ 1 [MOD 16] := by decide
  have hb : (a % 16) % 2 = 1 := by omega
  obtain ⟨hsq, hfour⟩ := hh ⟨a % 16, Nat.mod_lt _ (by decide)⟩ hb
  have hmod := (Nat.mod_modEq a 16).symm
  have hpow : a ^ k ≡ 1 [MOD 2^r] := by
    rcases hk with rfl | rfl | rfl
    · have hle : r ≤ 1 := by
        by_contra! h
        exact (by decide : ¬ 2 ∣ 1) (hs 2 ((pow_dvd_pow 2 h).trans hdiv))
      rw [show r = 1 by omega, pow_one, pow_one]
      exact ha2
    · have hle : r ≤ 3 := by
        by_contra! h
        have hd : 2 ^ 4 ∣ n := (pow_dvd_pow 2 h).trans hdiv
        exact (by decide : ¬ 4 ∣ 2) (hs 4 hd)
      exact (((hmod.pow 2).of_dvd (by decide : 8 ∣ 16)).trans hsq).of_dvd
        (pow_dvd_pow 2 hle)
    · have hle : r ≤ 4 := by
        by_contra! h
        exact hn ((pow_dvd_pow 2 h).trans hdiv)
      exact ((hmod.pow 4).trans hfour).of_dvd (pow_dvd_pow 2 hle)
  rw [pow_mul]
  simpa only [one_pow] using hpow.pow (n - 1)

lemma odd_suff {n k a p r : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 4) (hp : p.Prime)
    (hp2 : p ≠ 2) (hs : ∀ q : ℕ, q^2 ∣ n → q ∣ k)
    (hc : ∀ q : ℕ, q.Prime → q ∣ n → q - 1 ∣ k * (n - 1))
    (hdiv : p^r ∣ n) (ha : Nat.Coprime a n) :
    a ^ (k * (n - 1)) ≡ 1 [MOD p^r] := by
  have hr : r < 2 := by
    by_contra! h
    have hpk := hs p ((pow_dvd_pow p h).trans hdiv)
    have hk4 : k ∣ 2^2 := by rcases hk with rfl | rfl | rfl <;> decide
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hpk.trans hk4)))
  interval_cases r
  · rw [pow_zero]
    exact Nat.modEq_one
  · rw [pow_one] at hdiv ⊢
    obtain ⟨d, hd⟩ := hc p hp hdiv
    rw [hd, pow_mul]
    simpa only [one_pow] using
      (Nat.ModEq.pow_card_sub_one_eq_one hp (ha.of_dvd_right hdiv)).pow d

/-- A square root of any square divisor must divide the multiplier. -/
lemma square_divisor {n q k : ℕ} (hn : 1 < n) (hs : q ^ 2 ∣ n)
    (hd : carmichaelLambda n ∣ k * (n - 1)) : q ∣ k := by
  have hqn : q ∣ n := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hs
  have hco : n.Coprime (n - 1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right n)
  exact (hco.of_dvd_left hqn).dvd_of_dvd_mul_right (square_constraint hn hs hd)

/-- Multiplier version of Korselt's criterion for the three stages.
The bound at 32 is essential, since 4² ∣ 32 still allows multiplier 4. -/
lemma korselt {n k : ℕ} (hn : 1 < n) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    carmichaelLambda n ∣ k * (n - 1) ↔
      (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1) := by
  constructor
  · intro hd
    have hk4 : k ∣ 4 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨no_thirtytwo hn (hd.trans (Nat.mul_dvd_mul hk4 (dvd_refl _))),
      fun _ hs ↦ square_divisor hn hs hd, fun _ hp hpn ↦ prime_criterion hn hp hpn hd⟩
  · rintro ⟨ht, hs, hc⟩
    apply (fermat_iff hn).mp
    intro a ha
    have ha0 : 0 < a := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.coprime_zero_left] at ha
      omega
    have hpos : 1 ≤ a ^ (k * (n - 1)) := Nat.one_le_pow _ _ ha0
    symm
    rw [Nat.modEq_iff_dvd' hpos, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hd
    apply (Nat.modEq_iff_dvd' hpos).mp
    symm
    by_cases h : p = 2
    · subst p
      exact two_suff hk ht hs hd ha
    · exact odd_suff hk hp h hs hc hd ha

/-- The extra terms at each stage form disjoint layers. -/
lemma layer_counts (x : ℕ) :
  let K := fun k n : ℕ ↦ (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1)
  let L := fun k x : ℕ ↦ {n : ℕ | n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧
    K k n ∧ (k = 1 ∨ ¬ K (k / 2) n)}
  countCarm x = (L 1 x).ncard ∧
    countSeq x = (L 1 x).ncard + (L 2 x).ncard + (L 4 x).ncard := by
  let K := fun k n : ℕ ↦ (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1)
  let L := fun k x : ℕ ↦ {n : ℕ | n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧
    K k n ∧ (k = 1 ∨ ¬ K (k / 2) n)}
  have test (n k : ℕ) (hn : 1 < n) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
      carmichaelLambda n ∣ k * (n - 1) ↔ K k n := korselt hn hk
  have mono {n : ℕ} (hn : 1 < n) : (K 1 n → K 2 n) ∧ (K 2 n → K 4 n) := by
    rw [← test n 1 hn (by decide), ← test n 2 hn (by decide), ← test n 4 hn (by decide)]
    exact ⟨fun h ↦ h.trans (Nat.mul_dvd_mul (by decide : 1 ∣ 2) (dvd_refl _)),
      fun h ↦ h.trans (Nat.mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl _))⟩
  have mem1 (n : ℕ) : n ∈ L 1 x ↔ n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧ K 1 n := by
    simp [L]
  have mem2 (n : ℕ) : n ∈ L 2 x ↔ n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧ K 2 n ∧ ¬ K 1 n := by
    simp [L]
  have mem4 (n : ℕ) : n ∈ L 4 x ↔ n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧ K 4 n ∧ ¬ K 2 n := by
    simp [L]
  have hC : {n : ℕ | n ≤ x ∧ IsCarmichael n} = L 1 x := by
    ext n
    rw [mem1]
    change n ≤ x ∧ IsCarmichael n ↔ _
    by_cases hn : 1 < n
    · have h₁ := test n 1 hn (by decide)
      rw [one_mul] at h₁
      simp only [IsCarmichael, fermat_iff hn, h₁]
    · simp [IsCarmichael, hn]
  have hS : {n : ℕ | n ≤ x ∧ InSeq n} = (L 1 x ∪ L 2 x) ∪ L 4 x := by
    ext n
    rw [Set.mem_union, Set.mem_union, mem1, mem2, mem4]
    change n ≤ x ∧ InSeq n ↔ _
    by_cases hn : 1 < n
    · obtain ⟨h₁, h₂⟩ := mono hn
      unfold InSeq
      rw [show 4 * n - 4 = 4 * (n - 1) by omega, test n 4 hn (by decide)]
      tauto
    · simp [InSeq, hn]
  have hf (k : ℕ) : (L k x).Finite :=
    (Set.finite_Iic x).subset (fun _ hm ↦ hm.1)
  have hd : Disjoint (L 1 x) (L 2 x) := by
    rw [Set.disjoint_left]
    intro n ha hb
    exact ((mem2 n).mp hb).2.2.2.2 ((mem1 n).mp ha).2.2.2
  have hu : Disjoint (L 1 x ∪ L 2 x) (L 4 x) := by
    rw [Set.disjoint_left]
    intro n ha hb
    apply ((mem4 n).mp hb).2.2.2.2
    rcases ha with ha | ha
    · obtain ⟨_, hn, _, h1⟩ := (mem1 n).mp ha
      exact (mono hn).1 h1
    · exact ((mem2 n).mp ha).2.2.2.1
  change countCarm x = (L 1 x).ncard ∧
    countSeq x = (L 1 x).ncard + (L 2 x).ncard + (L 4 x).ncard
  unfold countCarm countSeq
  rw [hC, hS, Set.ncard_union_eq hu ((hf 1).union (hf 2)) (hf 4),
    Set.ncard_union_eq hd (hf 1) (hf 2)]
  exact ⟨rfl, rfl⟩

lemma growth_limit (A B C : ℕ → ℕ) {b c : ℝ} (hb : 0 < b)
    (hB : Tendsto (fun x ↦ (B x : ℝ) / A x) atTop (nhds b))
    (hC : Tendsto (fun x ↦ (C x : ℝ) / A x) atTop (nhds c)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      Tendsto (fun x ↦ (A x : ℝ) / ((A x + B x + C x : ℕ) : ℝ)) atTop (nhds d) := by
  have hc : 0 ≤ c := ge_of_tendsto hC
    (Eventually.of_forall fun x ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ht : 1 < 1 + b + c := by linarith
  have hp : 0 < 1 + b + c := zero_lt_one.trans ht
  refine ⟨(1 + b + c)⁻¹, inv_pos.mpr hp, inv_lt_one_of_one_lt₀ ht, ?_⟩
  have h : Tendsto (fun x ↦ 1 + (B x : ℝ) / A x + (C x : ℝ) / A x)
      atTop (nhds (1 + b + c)) := (tendsto_const_nhds.add hB).add hC
  apply (h.inv₀ hp.ne').congr'
  filter_upwards [hB.eventually (lt_mem_nhds hb)] with x hx
  have hA : (A x : ℝ) ≠ 0 := by
    intro hzero
    simp [hzero] at hx
  push_cast
  rw [← div_self hA, ← add_div, ← add_div, inv_div]

/-- Extra terms of A231569 relative to the defect-one class. -/
def H1 : Prop :=
  let K := fun k n : ℕ ↦ (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1)
  let L := fun k x : ℕ ↦ {n : ℕ | n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧
    K k n ∧ (k = 1 ∨ ¬ K (k / 2) n)}
  ∃ b : ℝ, 0 < b ∧
    Tendsto (fun x ↦ ((L 2 x).ncard : ℝ) / (L 1 x).ncard) atTop (nhds b)

/-- New terms at four relative to the new terms at two. -/
def H2 : Prop :=
  let K := fun k n : ℕ ↦ (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1)
  let L := fun k x : ℕ ↦ {n : ℕ | n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧
    K k n ∧ (k = 1 ∨ ¬ K (k / 2) n)}
  ∃ c : ℝ, Tendsto (fun x ↦ ((L 4 x).ncard : ℝ) / (L 2 x).ncard) atTop (nhds c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231571.main := by
  intro h₂ h₄
  let K := fun k n : ℕ ↦ (¬ 32 ∣ n) ∧ (∀ q : ℕ, q ^ 2 ∣ n → q ∣ k) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ k * (n - 1)
  let L := fun k x : ℕ ↦ {n : ℕ | n ≤ x ∧ 1 < n ∧ ¬ n.Prime ∧
    K k n ∧ (k = 1 ∨ ¬ K (k / 2) n)}
  obtain ⟨b, hb, hB⟩ := h₂
  obtain ⟨c, hC⟩ := h₄
  have hc : countCarm = fun x ↦ (L 1 x).ncard :=
    funext fun x ↦ (layer_counts x).1
  have hs : countSeq = fun x ↦ (L 1 x).ncard + (L 2 x).ncard + (L 4 x).ncard :=
    funext fun x ↦ (layer_counts x).2
  have hB' : Tendsto (fun x ↦ ((L 2 x).ncard : ℝ) / (L 1 x).ncard) atTop (nhds b) := hB
  have hC' : Tendsto (fun x ↦ ((L 4 x).ncard : ℝ) / (L 2 x).ncard) atTop (nhds c) := hC
  have hprod : Tendsto (fun x ↦ ((L 4 x).ncard : ℝ) / (L 1 x).ncard)
      atTop (nhds (c * b)) := by
    apply (hC'.mul hB').congr'
    filter_upwards [hB'.eventually (lt_mem_nhds hb)] with x hx
    have hne : ((L 2 x).ncard : ℝ) ≠ 0 := by
      intro hz
      simp [hz] at hx
    exact div_mul_div_cancel₀ hne
  rw [hc, hs]
  exact growth_limit (fun x ↦ (L 1 x).ncard) (fun x ↦ (L 2 x).ncard)
    (fun x ↦ (L 4 x).ncard) hb hB' hprod

end OMA.R_oeis_a231571_R1

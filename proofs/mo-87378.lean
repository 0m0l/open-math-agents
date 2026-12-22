import OMAStatements.S_mo_87378
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_87378 Finset

namespace OMA.X87378

theorem sumUpTo_eq (f : ℕ → ℕ) (n : ℕ) : sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumUpTo, ih, sum_range_succ]

theorem noDiv_iff (n : ℕ) : ∀ k : ℕ, noDivUpTo n k = true ↔ ∀ j, 2 ≤ j → j ≤ k → n % j ≠ 0
  | 0 => by simp [noDivUpTo]; intro j h1 h2; omega
  | 1 => by simp [noDivUpTo]; intro j h1 h2; omega
  | k + 2 => by
    rw [show noDivUpTo n (k + 2) = ((n % (k + 2) != 0) && noDivUpTo n (k + 1)) from rfl,
      Bool.and_eq_true, noDiv_iff n (k + 1)]
    simp only [bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      rcases Nat.lt_or_ge j (k + 2) with h | h
      · exact h2 j hj1 (by omega)
      · have : j = k + 2 := by omega
        subst this; exact h1
    · intro h
      exact ⟨h (k + 2) (by omega) le_rfl, fun j hj1 hj2 => h j hj1 (by omega)⟩

theorem isPrimeBool_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  rw [isPrimeBool, Bool.and_eq_true, decide_eq_true_iff, noDiv_iff, Nat.prime_def_lt']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm1 hm2 hd => h2 m hm1 (by omega) (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj1 hj2 hj => h2 j hj1 (by omega) (Nat.dvd_of_mod_eq_zero hj)⟩

theorem isPrime_iff (p : ℕ) : IsPrime p ↔ p.Prime := by
  rw [IsPrime, Nat.prime_def]

theorem countPD_eq (n k : ℕ) :
    countPrimeDivsUpTo n k = ((range (k + 1)).filter (fun p => p.Prime ∧ p ∣ n)).card := by
  induction k with
  | zero =>
    rw [countPrimeDivsUpTo]; symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx; simp at hx; subst hx; simp [Nat.not_prime_zero]
  | succ k ih =>
    rw [countPrimeDivsUpTo, ih, range_add_one (n := k + 1), filter_insert]
    have hk : k + 1 ∉ (range (k + 1)).filter (fun p => p.Prime ∧ p ∣ n) := by simp
    by_cases h : (k + 1).Prime ∧ k + 1 ∣ n
    · have hb : (isPrimeBool (k + 1) && (n % (k + 1) == 0)) = true := by
        rw [Bool.and_eq_true, isPrimeBool_iff, beq_iff_eq]
        exact ⟨h.1, Nat.mod_eq_zero_of_dvd h.2⟩
      rw [if_pos h, if_pos hb, card_insert_of_notMem hk]
    · have hb : ¬ (isPrimeBool (k + 1) && (n % (k + 1) == 0)) = true := by
        rw [Bool.and_eq_true, isPrimeBool_iff, beq_iff_eq]
        rintro ⟨h1, h2⟩; exact h ⟨h1, Nat.dvd_of_mod_eq_zero h2⟩
      rw [if_neg h, if_neg hb]; rfl

theorem omega_eq (n : ℕ) : omega n = n.primeFactors.card := by
  rw [omega, countPD_eq]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h3, ?_⟩
    rintro rfl
    have := h2.two_le; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2), h1, h2⟩

theorem countCop_eq (n k : ℕ) :
    countCoprimeUpTo n k = ((range k).filter (fun j => Nat.Coprime n j)).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countCoprimeUpTo, ih, range_add_one, filter_insert]
    have hk : k ∉ (range k).filter (fun j => Nat.Coprime n j) := by simp
    by_cases h : Nat.Coprime n k
    · have hb : (Nat.gcd k n == 1) = true := by
        rw [beq_iff_eq]; exact Nat.Coprime.symm h
      rw [if_pos h, if_pos hb, card_insert_of_notMem hk]
    · have hb : ¬ (Nat.gcd k n == 1) = true := by
        rw [beq_iff_eq]; intro h'; exact h (Nat.Coprime.symm h')
      rw [if_neg h, if_neg hb]; rfl

theorem totient_eq (n : ℕ) : totient n = Nat.totient n := by
  rw [totient, countCop_eq, Nat.totient]

theorem two_pow_omega (n : ℕ) (_hn : 1 ≤ n) : n ≤ 2 ^ (omega n) * totient n := by
  rw [omega_eq, totient_eq]
  have key := Nat.totient_mul_prod_primeFactors n
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    apply prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hle : ∏ p ∈ n.primeFactors, p ≤ ∏ p ∈ n.primeFactors, (2 * (p - 1)) := by
    apply prod_le_prod' 
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [prod_mul_distrib, prod_const] at hle
  have : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (2 ^ n.primeFactors.card * Nat.totient n) * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← key]
    calc Nat.totient n * ∏ p ∈ n.primeFactors, p
        ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hle
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

theorem omega_prime (p : ℕ) (hp : p.Prime) : omega p = 1 := by
  rw [omega_eq, hp.primeFactors, card_singleton]

theorem totient_prime' (p : ℕ) (hp : p.Prime) : totient p = p - 1 := by
  rw [totient_eq, Nat.totient_prime hp]

theorem spFactorProd_pos (p d : ℕ) (hp : 2 ≤ p) : 1 ≤ spFactorProd p d := by
  induction d with
  | zero => simp [spFactorProd]
  | succ d ih =>
    rw [spFactorProd]
    have : 1 ≤ p ^ (2 * (d + 1)) - 1 := by
      have : 2 ≤ p ^ (2 * (d + 1)) :=
        le_trans hp (Nat.le_self_pow (by omega) p)
      omega
    nlinarith

theorem spFactorProd_mono (p d : ℕ) (hp : 2 ≤ p) : spFactorProd p d ≤ spFactorProd p (d + 1) := by
  show spFactorProd p d ≤ spFactorProd p d * (p ^ (2 * (d + 1)) - 1)
  have : 1 ≤ p ^ (2 * (d + 1)) - 1 := by
    have : 2 ≤ p ^ (2 * (d + 1)) :=
      le_trans hp (Nat.le_self_pow (by omega) p)
    omega
  exact Nat.le_mul_of_pos_right _ this

theorem spFactorProd_ge (p d k : ℕ) (hp : 2 ≤ p) (hk : k ≤ d) : spFactorProd p k ≤ spFactorProd p d := by
  induction d, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact le_trans ih (spFactorProd_mono p d hp)

theorem part1 :
    (∀ p : Nat, IsPrime p → omega p = 1) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → omega (a * b) = omega a + omega b) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → totient (a * b) = totient a * totient b) ∧
     (∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (omega n) * totient n) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → ∃ p : Nat, IsPrime p ∧
       b ^ (omega p) * totient p < a ^ (omega p) * (p * p)) := by
  refine ⟨fun p hp => omega_prime p ((isPrime_iff p).1 hp), ?_, ?_, two_pow_omega, ?_⟩
  · intro a b _ _ h
    have h' : Nat.Coprime a b := h
    rw [omega_eq, omega_eq, omega_eq, Nat.Coprime.primeFactors_mul h',
      card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h')]
  · intro a b _ _ h
    rw [totient_eq, totient_eq, totient_eq]
    exact Nat.totient_mul h
  · intro a b ha hb
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b + 2)
    refine ⟨p, (isPrime_iff p).2 hp2, ?_⟩
    rw [omega_prime p hp2, totient_prime' p hp2, pow_one, pow_one]
    have h1 : b * (p - 1) < p * p := by
      have : b * (p - 1) ≤ b * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have : b * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have h2 : p * p ≤ a * (p * p) := Nat.le_mul_of_pos_left _ ha
    omega

theorem part3 :
    (∀ n : Nat, 1 ≤ n → n * n ≤ 4 ^ (omega n) * (totient n * totient n)) ∧
     (∀ p e : Nat, IsPrime p → 1 ≤ e → p ^ (2 * e) ≤ 4 * (p ^ (2 * e - 2) * (p * p - 1))) ∧
     (∀ (D : Nat → Nat) (M : Nat), 1 ≤ M →
        (∀ n : Nat, 1 ≤ n → totient n * totient n ≤ M ^ (omega n) * D n) →
        ∀ n : Nat, 1 ≤ n → n * n ≤ (4 * M) ^ (omega n) * D n) := by
  have sq : ∀ n : Nat, 1 ≤ n → n * n ≤ 4 ^ (omega n) * (totient n * totient n) := by
    intro n hn
    have h := two_pow_omega n hn
    have : (4 : ℕ) ^ omega n = 2 ^ omega n * 2 ^ omega n := by
      rw [← mul_pow]; norm_num
    rw [this]
    calc n * n ≤ (2 ^ omega n * totient n) * (2 ^ omega n * totient n) := Nat.mul_le_mul h h
      _ = _ := by ring
  refine ⟨sq, ?_, ?_⟩
  · intro p e hp he
    have h2 := ((isPrime_iff p).1 hp).two_le
    have : p ^ (2 * e) = p ^ (2 * e - 2) * (p * p) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [this]
    have hq : p * p ≤ 4 * (p * p - 1) := by
      have : 4 ≤ p * p := by nlinarith
      omega
    calc p ^ (2 * e - 2) * (p * p) ≤ p ^ (2 * e - 2) * (4 * (p * p - 1)) := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
  · intro D M _ hD n hn
    calc n * n ≤ 4 ^ (omega n) * (totient n * totient n) := sq n hn
      _ ≤ 4 ^ (omega n) * (M ^ (omega n) * D n) := Nat.mul_le_mul_left _ (hD n hn)
      _ = _ := by rw [mul_pow]; ring


theorem sum_range_zmod (m : ℕ) [NeZero m] (g : ZMod m → ℕ) :
    ∑ a ∈ range m, g (a : ZMod m) = ∑ x : ZMod m, g x := by
  apply Finset.sum_nbij' (fun a : ℕ => (a : ZMod m)) (fun x : ZMod m => x.val)
  · intro a _; exact mem_univ _
  · intro x _; simp only [mem_range]; exact ZMod.val_lt x
  · intro a ha; simp only [mem_range] at ha; exact ZMod.val_cast_of_lt ha
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl

theorem count4_zmod (m : ℕ) [NeZero m] (P : ℕ → ℕ → ℕ → ℕ → Bool)
    (f : ZMod m → ZMod m → ZMod m → ZMod m → ℕ)
    (h : ∀ a b c d, a < m → b < m → c < m → d < m →
      (if P a b c d = true then 1 else 0) = f a b c d) :
    count4 m P = ∑ x, ∑ y, ∑ z, ∑ w, f x y z w := by
  unfold count4
  simp only [sumUpTo_eq]
  have e : ∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, ∑ d ∈ range m,
      (if P a b c d = true then 1 else 0)
      = ∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, ∑ d ∈ range m,
        f (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) := by
    apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    apply sum_congr rfl; intro c hc; apply sum_congr rfl; intro d hd
    simp only [mem_range] at ha hb hc hd
    exact h a b c d ha hb hc hd
  rw [e]
  have e1 : ∀ a b c : ℕ, ∑ d ∈ range m, f (a : ZMod m) (b : ZMod m) (c : ZMod m) (d : ZMod m) =
      ∑ w, f a b c w := fun a b c => sum_range_zmod m (f a b c)
  simp only [e1]
  have e2 : ∀ a b : ℕ, ∑ c ∈ range m, ∑ w, f (a : ZMod m) (b : ZMod m) (c : ZMod m) w =
      ∑ z, ∑ w, f a b z w := fun a b => sum_range_zmod m (fun z => ∑ w, f a b z w)
  simp only [e2]
  have e3 : ∀ a : ℕ, ∑ b ∈ range m, ∑ z, ∑ w, f (a : ZMod m) (b : ZMod m) z w =
      ∑ y, ∑ z, ∑ w, f a y z w := fun a => sum_range_zmod m (fun y => ∑ z, ∑ w, f a y z w)
  simp only [e3]
  exact sum_range_zmod m (fun x => ∑ y, ∑ z, ∑ w, f x y z w)

theorem det_cast (m a b c d : ℕ) (hm : 0 < m) :
    (((a * d + (m - (b * c) % m) % m) % m : ℕ) : ZMod m) = (a : ZMod m) * d - b * c := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hm).le,
    ZMod.natCast_mod, ZMod.natCast_self]
  push_cast; ring

theorem isGL2Raw_iff (m a b c d : ℕ) (hm : 0 < m) :
    isGL2Raw m a b c d = true ↔ IsUnit ((a : ZMod m) * d - b * c) := by
  rw [isGL2Raw, beq_iff_eq, ← det_cast m a b c d hm, ZMod.isUnit_iff_coprime]

theorem cast_eq_iff (m a b : ℕ) (ha : a < m) (hb : b < m) : a = b ↔ (a : ZMod m) = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem cast_zero_iff (m a : ℕ) (ha : a < m) : a = 0 ↔ (a : ZMod m) = 0 := by
  have := cast_eq_iff m a 0 ha (by omega)
  rw [Nat.cast_zero] at this; exact this

theorem totient_zmod (m : ℕ) [NeZero m] :
    totient m = ∑ x : ZMod m, if IsUnit x then 1 else 0 := by
  rw [← sum_range_zmod m (fun x => if IsUnit x then 1 else 0), totient_eq, Nat.totient,
    Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  apply filter_congr
  intro a _
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.coprime_comm

theorem card_ne_zero_zmod (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, (if x ≠ 0 then 1 else 0) = p - 1 := by
  rw [Finset.sum_boole, Finset.filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  simp

theorem ite_and_mul (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then 1 else 0 : ℕ) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

open Classical in
theorem countSplit (m : ℕ) (hm : 1 ≤ m) : countSplitCartan m = totient m * totient m := by
  have : NeZero m := ⟨by omega⟩
  rw [countSplitCartan, count4_zmod m _
    (fun x y z w => if y = 0 ∧ z = 0 ∧ IsUnit (x * w - y * z) then 1 else 0)]
  · have hx : ∀ x : ZMod m, ∑ y, ∑ z, ∑ w,
        (if y = 0 ∧ z = 0 ∧ IsUnit (x * w - y * z) then 1 else 0) =
        ∑ w : ZMod m, (if IsUnit x ∧ IsUnit w then 1 else 0) := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod m)]
      · rw [Finset.sum_eq_single (0 : ZMod m)]
        · apply sum_congr rfl; intro w _
          simp [IsUnit.mul_iff]
        · intro z _ hz; apply sum_eq_zero; intro w _; simp [hz]
        · simp
      · intro y _ hy; apply sum_eq_zero; intro z _; apply sum_eq_zero; intro w _; simp [hy]
      · simp
    rw [sum_congr rfl (fun x _ => hx x), totient_zmod, Finset.sum_mul_sum]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _
    exact ite_and_mul _ _
  · intro a b c d ha hb hc hd
    apply if_congr _ rfl rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, isGL2Raw_iff m a b c d (by omega),
      cast_zero_iff m b hb, cast_zero_iff m c hc, and_assoc]

open Classical in
theorem countNormSplit (p : ℕ) (hp : p.Prime) : countNormSplitCartan p = 2 * (p - 1) * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [countNormSplitCartan, count4_zmod p _
    (fun x y z w => (if y = 0 ∧ z = 0 ∧ x * w ≠ 0 then 1 else 0) +
      (if x = 0 ∧ w = 0 ∧ y * z ≠ 0 then 1 else 0))]
  · simp only [Finset.sum_add_distrib]
    have h1 : ∀ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ w : ZMod p,
        (if y = 0 ∧ z = 0 ∧ x * w ≠ 0 then 1 else 0) =
        ∑ w : ZMod p, (if x ≠ 0 ∧ w ≠ 0 then 1 else 0) := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · rw [Finset.sum_eq_single (0 : ZMod p)]
        · apply sum_congr rfl; intro w _
          simp
        · intro z _ hz; apply sum_eq_zero; intro w _; simp [hz]
        · simp
      · intro y _ hy; apply sum_eq_zero; intro z _; apply sum_eq_zero; intro w _; simp [hy]
      · simp
    have h2 : ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ w : ZMod p,
        (if x = 0 ∧ w = 0 ∧ y * z ≠ 0 then 1 else 0) =
        ∑ y : ZMod p, ∑ z : ZMod p, (if y ≠ 0 ∧ z ≠ 0 then 1 else 0) := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
        rw [Finset.sum_eq_single (0 : ZMod p)]
        · simp
        · intro w _ hw; simp [hw]
        · simp
      · intro x _ hx; apply sum_eq_zero; intro y _; apply sum_eq_zero; intro z _
        apply sum_eq_zero; intro w _; simp [hx]
      · simp
    have h3 : ∑ y : ZMod p, ∑ z : ZMod p, (if y ≠ 0 ∧ z ≠ 0 then 1 else 0) = (p - 1) * (p - 1) := by
      simp only [ite_and_mul]
      rw [← Finset.sum_mul_sum, card_ne_zero_zmod]
    rw [sum_congr rfl (fun x _ => h1 x), h2, h3]
    ring
  · intro a b c d ha hb hc hd
    have hpos : 0 < p := hp.pos
    have e : ((b == 0 && c == 0 || a == 0 && d == 0) && isGL2Raw p a b c d) = true ↔
        ((((b : ZMod p) = 0 ∧ (c : ZMod p) = 0) ∨ ((a : ZMod p) = 0 ∧ (d : ZMod p) = 0)) ∧
          (a : ZMod p) * d - b * c ≠ 0) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      rw [isGL2Raw_iff p a b c d hpos, isUnit_iff_ne_zero, cast_zero_iff p a ha, cast_zero_iff p b hb,
        cast_zero_iff p c hc, cast_zero_iff p d hd]
    rw [if_congr e rfl rfl]
    generalize (a : ZMod p) = A
    generalize (b : ZMod p) = B
    generalize (c : ZMod p) = C
    generalize (d : ZMod p) = D
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> by_cases hC : C = 0 <;> by_cases hD : D = 0 <;>
      simp [hA, hB, hC, hD]

open Classical in
theorem countNonsplit (p u : ℕ) (hp : p.Prime) (hu : IsNonSquareMod p u) :
    countNonsplitCartan p u = p * p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p := hp.pos
  rw [countNonsplitCartan, count4_zmod p _
    (fun x y z w => if w = x ∧ z = (u : ZMod p) * y ∧ x * w - y * z ≠ 0 then 1 else 0)]
  · have hx : ∀ x y : ZMod p, ∑ z : ZMod p, ∑ w : ZMod p,
        (if w = x ∧ z = (u : ZMod p) * y ∧ x * w - y * z ≠ 0 then 1 else 0) =
        (if ¬ (x = 0 ∧ y = 0) then 1 else 0) := by
      intro x y
      rw [Finset.sum_eq_single ((u : ZMod p) * y)]
      · rw [Finset.sum_eq_single x]
        · apply if_congr _ rfl rfl
          simp only [true_and]
          constructor
          · intro h hxy; apply h; rw [hxy.1, hxy.2]; ring
          · intro h he
            apply h
            by_cases hy : y = 0
            · subst hy
              refine ⟨?_, rfl⟩
              have : x * x = 0 := by rw [← he]; ring
              exact mul_self_eq_zero.1 this
            · exfalso
              set t := x * y⁻¹ with ht
              have htt : t * t = (u : ZMod p) := by
                have h1 : x * x = (u : ZMod p) * y * y := by
                  have := sub_eq_zero.1 he; rw [this]; ring
                rw [ht]
                field_simp
                linear_combination h1
              apply hu t.val
              rw [← ZMod.natCast_eq_natCast_iff']
              push_cast
              rw [ZMod.natCast_zmod_val, htt]
        · intro w _ hw; simp [hw]
        · simp
      · intro z _ hz; apply sum_eq_zero; intro w _; simp [hz]
      · simp
    rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hx x y))]
    rw [← Fintype.sum_prod_type' (fun x y => if ¬ (x = 0 ∧ y = 0) then 1 else 0)]
    have : ∀ q : ZMod p × ZMod p, (if ¬ (q.1 = 0 ∧ q.2 = 0) then 1 else 0) =
        (if q ≠ 0 then 1 else 0) := by
      intro q
      apply if_congr _ rfl rfl
      rw [Ne, Prod.ext_iff]; rfl
    rw [sum_congr rfl (fun q _ => this q), Finset.sum_boole, Finset.filter_ne',
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, ZMod.card]
    simp
  · intro a b c d ha hb hc hd
    apply if_congr _ rfl rfl
    have hm : u * b % p < p := Nat.mod_lt _ hpos
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [isGL2Raw_iff p a b c d hpos, isUnit_iff_ne_zero, cast_eq_iff p d a hd ha,
      cast_eq_iff p c _ hc hm, ZMod.natCast_mod, and_assoc]
    push_cast; exact Iff.rfl

theorem sum_matrix (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∑ x : K, ∑ y : K, ∑ z : K, ∑ w : K, (if x * w - y * z ≠ 0 then 1 else 0) =
      Nat.card (GL (Fin 2) K) := by
  let e : Matrix (Fin 2) (Fin 2) K ≃ (K × K) × (K × K) :=
    (finTwoArrowEquiv (Fin 2 → K)).trans (Equiv.prodCongr (finTwoArrowEquiv K) (finTwoArrowEquiv K))
  have h1 : ∑ M : Matrix (Fin 2) (Fin 2) K, (if M.det ≠ 0 then 1 else 0) =
      ∑ q : (K × K) × (K × K), (if q.1.1 * q.2.2 - q.1.2 * q.2.1 ≠ 0 then 1 else 0) := by
    apply Fintype.sum_equiv e
    intro M
    simp only [Matrix.det_fin_two]
    rfl
  have h2 : Nat.card (GL (Fin 2) K) = Nat.card {M : Matrix (Fin 2) (Fin 2) K // M.det ≠ 0} := by
    apply Nat.card_congr
    exact
      { toFun := fun u => ⟨u.1, ((Matrix.isUnit_iff_isUnit_det u.1).1 u.isUnit).ne_zero⟩
        invFun := fun M => ((Matrix.isUnit_iff_isUnit_det M.1).2 (Ne.isUnit M.2)).unit
        left_inv := fun u => Units.ext (IsUnit.unit_spec _)
        right_inv := fun M => Subtype.ext
          (IsUnit.unit_spec ((Matrix.isUnit_iff_isUnit_det M.1).2 (Ne.isUnit M.2))) }
  rw [h2, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, h1]
  simp only [Fintype.sum_prod_type]

theorem countGL2_eq (p : ℕ) (hp : p.Prime) : countGL2 p = p * (p - 1) * (p * p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p := hp.pos
  rw [countGL2, count4_zmod p _ (fun x y z w => if x * w - y * z ≠ 0 then 1 else 0)]
  · rw [sum_matrix, Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have h2 : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_one, sq]
    rw [h2, sq]; ring
  · intro a b c d _ _ _ _
    apply if_congr _ rfl rfl
    rw [isGL2Raw_iff p a b c d hpos, isUnit_iff_ne_zero]

theorem gsp_one (p : ℕ) : gspOrderPrime 1 p = p * (p - 1) * (p * p - 1) := by
  show (p - 1) * p ^ (1 * 1) * (1 * (p ^ (2 * (0 + 1)) - 1)) = _
  rw [show p ^ (2 * (0 + 1)) = p * p by ring]
  ring

theorem part2 :
    ((∀ (m u : Nat) (M : Mat2 m),
        (IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true) ∧
        (IsSplitCartan m M ↔
          ((M.b.val == 0) && (M.c.val == 0) && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
        (IsNormSplitCartan m M ↔
          ((((M.b.val == 0) && (M.c.val == 0)) || ((M.a.val == 0) && (M.d.val == 0))) &&
            isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
        (IsNonsplitCartan m u M ↔
          ((M.d.val == M.a.val) && (M.c.val == (u * M.b.val) % m) &&
            isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true)) ∧
     (∀ m : Nat, 1 ≤ m → countSplitCartan m = totient m * totient m) ∧
     (∀ p : Nat, IsPrime p →
        countNormSplitCartan p = 2 * (p - 1) * (p - 1) ∧
        countGL2 p = p * (p - 1) * (p * p - 1) ∧
        gspOrderPrime 1 p = countGL2 p) ∧
     (∀ p u : Nat, IsPrime p → 3 ≤ p → IsNonSquareMod p u →
        countNonsplitCartan p u = p * p - 1)) := by
  refine ⟨?_, countSplit, ?_, ?_⟩
  · intro m u M
    simp [IsGL2, isGL2Raw, mat2Det, IsSplitCartan, IsNormSplitCartan, IsNonsplitCartan, and_assoc]
  · intro p hp
    have hp' := (isPrime_iff p).1 hp
    exact ⟨countNormSplit p hp', countGL2_eq p hp', by rw [gsp_one, countGL2_eq p hp']⟩
  · intro p u hp _ hu
    exact countNonsplit p u ((isPrime_iff p).1 hp) hu

theorem part4 :
    ((∀ d a b : Nat, 1 ≤ d → 1 ≤ a → 1 ≤ b →
        ∃ p : Nat, IsPrime p ∧
          b ^ (omega p) * (2 * (p * p - 1)) < a ^ (omega p) * gspOrderPrime d p) ∧
     (∀ d a b : Nat, 2 ≤ d → 1 ≤ a → 1 ≤ b →
        ∃ p : Nat, IsPrime p ∧
          b ^ (omega p) * countGL2 p < a ^ (omega p) * gspOrderPrime d p)) := by
  constructor
  · intro d a b hd ha hb
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (2 * b + 3)
    refine ⟨p, (isPrime_iff p).2 hp2, ?_⟩
    rw [omega_prime p hp2, pow_one, pow_one, gspOrderPrime]
    have hS : spFactorProd p 1 ≤ spFactorProd p d := spFactorProd_ge p d 1 (by omega) hd
    have hS1 : spFactorProd p 1 = p * p - 1 := by
      show 1 * (p ^ (2 * (0 + 1)) - 1) = _
      rw [show p ^ (2 * (0 + 1)) = p * p by ring, one_mul]
    rw [hS1] at hS
    have hq : 0 < p * p - 1 := by
      have : 4 ≤ p * p := by nlinarith
      omega
    have hpow : p ≤ p ^ (d * d) := Nat.le_self_pow (by nlinarith) p
    have h2b : 2 * b < (p - 1) * p := by
      have : p - 1 ≤ (p - 1) * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc b * (2 * (p * p - 1)) = (2 * b) * (p * p - 1) := by ring
      _ < ((p - 1) * p) * (p * p - 1) := Nat.mul_lt_mul_of_pos_right h2b hq
      _ ≤ (p - 1) * p ^ (d * d) * spFactorProd p d :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hS
      _ ≤ a * ((p - 1) * p ^ (d * d) * spFactorProd p d) := Nat.le_mul_of_pos_left _ ha
  · intro d a b hd ha hb
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b + 2)
    refine ⟨p, (isPrime_iff p).2 hp2, ?_⟩
    rw [omega_prime p hp2, pow_one, pow_one, gspOrderPrime, countGL2_eq p hp2]
    have hS : spFactorProd p 2 ≤ spFactorProd p d := spFactorProd_ge p d 2 (by omega) hd
    have hS2 : spFactorProd p 2 = (p * p - 1) * (p ^ 4 - 1) := by
      show 1 * (p ^ (2 * (0 + 1)) - 1) * (p ^ (2 * (1 + 1)) - 1) = _
      rw [show p ^ (2 * (0 + 1)) = p * p by ring, show 2 * (1 + 1) = 4 by rfl, one_mul]
    rw [hS2] at hS
    have hq : 0 < (p - 1) * (p * p - 1) := by
      have : 4 ≤ p * p := by nlinarith
      apply Nat.mul_pos <;> omega
    have hpow : p ^ 4 ≤ p ^ (d * d) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h4 : 1 ≤ p ^ 4 - 1 := by
      have : 2 ≤ p ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) p)
      omega
    have hbp : b * p < p ^ 4 * (p ^ 4 - 1) := by
      have e1 : b * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have e2 : p * p ≤ p ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have e3 : p ^ 4 ≤ p ^ 4 * (p ^ 4 - 1) := Nat.le_mul_of_pos_right _ h4
      omega
    calc b * (p * (p - 1) * (p * p - 1)) = (b * p) * ((p - 1) * (p * p - 1)) := by ring
      _ < (p ^ 4 * (p ^ 4 - 1)) * ((p - 1) * (p * p - 1)) := Nat.mul_lt_mul_of_pos_right hbp hq
      _ = (p - 1) * p ^ 4 * ((p * p - 1) * (p ^ 4 - 1)) := by ring
      _ ≤ (p - 1) * p ^ (d * d) * spFactorProd p d :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hS
      _ ≤ a * ((p - 1) * p ^ (d * d) * spFactorProd p d) := Nat.le_mul_of_pos_left _ ha

end OMA.X87378

theorem OMA.solution : type_of% @OMA.S_mo_87378.main :=
  ⟨OMA.X87378.part1, OMA.X87378.part2, OMA.X87378.part3, OMA.X87378.part4⟩

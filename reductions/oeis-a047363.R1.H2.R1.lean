import OMAReductions.R_oeis_a047363_R1

-- Reduction oeis-a047363.R1.H2.R1 of step oeis-a047363.R1.H2
-- Credit: @kumagi

/-!
# Removing all proper powers from a sparse prime-power count

The progression in H1 is constructed below. For small exponents use the moduli
8 and 7 and the gaps between consecutive cubes. For each further prime exponent
r, choose a new prime q that is 1 modulo r and 2 modulo 3. A union bound in
the field followed by inversion of cubing supplies the next CRT condition.

H2 is the remaining conjectural input. The exponent e may depend on m but
must work for each fixed locally admissible progression. The starting scale
may depend on the progression. No asymptotic or logarithmic saving is assumed.
After excluding the exponents through 3e, each possible prime base yields at
most one exception per polynomial on the specified interval.
-/

namespace OMA.R_oeis_a047363_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    ∀ D : ℕ, ∃ M a : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → (a : ZMod p) ≠ 0 ∧
        (a : ZMod p)^3 ≠ ↑(6*m) ∧ (a : ZMod p)^3 + ↑(6*m) ≠ 0) ∧
      ∀ n : ℕ, n ≡ a [MOD M] → 6*m < n → ∀ r : ℕ, r.Prime → r ≤ D →
        ∀ b : ℕ, n ≠ b^r ∧ n^3 - 6*m ≠ b^r ∧ n^3 + 6*m ≠ b^r

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) →
    (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    ∃ e : ℕ, 0 < e ∧ ∀ M a : ℕ, 0 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → (a : ZMod p) ≠ 0 ∧
        (a : ZMod p)^3 ≠ ↑(6*m) ∧ (a : ZMod p)^3 + ↑(6*m) ≠ 0) →
      ∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ s : Finset ℕ, 36*X < s.card ∧
        ∀ n ∈ s, 10*X^e ≤ n ∧ n ≤ 11*X^e ∧ n ≡ a [MOD M] ∧
          IsPrimePow n ∧ IsPrimePow (n^3 - 6*m) ∧ IsPrimePow (n^3 + 6*m)

lemma auxiliary {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (M : ℕ) :
    ∃ q > M + 10, q.Prime ∧ q % 3 = 2 ∧ r ∣ q - 1 := by
  have h3 : r % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℕ, a % 3 = 2 ∧ a % r = 1 := by
    by_cases h : r % 3 = 1
    · exact ⟨1 + r, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
    · exact ⟨1 + r + r, by omega, by rw [Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]⟩
  have co : a.Coprime (3*r) := by
    apply Nat.Coprime.mul_right
    · exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)).symm
    · exact (hr.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.mod_eq_zero_of_dvd h
        omega)).symm
  obtain ⟨q, hq, hp, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (M+10) (by omega) co
  have eq3 : q % 3 = a % 3 := hqa.of_dvd (dvd_mul_right _ _)
  have eqr : q % r = a % r := hqa.of_dvd (dvd_mul_left _ _)
  refine ⟨q, hq, hp, eq3.trans ha, q/r, ?_⟩
  have := Nat.mod_add_div q r
  omega

lemma field_choice {r q : ℕ} [Fact q.Prime] (hr : 5 ≤ r) (hq : 10 < q)
    (h3 : q % 3 = 2) (hd : r ∣ q-1) (c : ZMod q) :
    ∃ x : ZMod q, ∀ b : ZMod q, x ≠ b^r ∧ x^3 ≠ b^r + c ∧ x^3 + c ≠ b^r := by
  obtain ⟨d, hd⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < r*d)
  let f : (ZMod q)[X] := X^d - C 1
  let S := insert (0 : ZMod q) f.roots.toFinset
  have hs : S.card ≤ d+1 := by
    have h := card_insert_le (0 : ZMod q) f.roots.toFinset
    have h' := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
    have hf : f.natDegree = d := natDegree_X_pow_sub_C
    unfold S
    omega
  have hmem (u : ZMod q) : u^r ∈ S := by
    by_cases h : u = 0
    · simp [S, h, zero_pow (by omega : r ≠ 0)]
    apply mem_insert_of_mem
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hd0 1)]
    simp [Polynomial.IsRoot, ← pow_mul, ← hd, ZMod.pow_card_sub_one_eq_one h]
  let U := S ∪ S.image (· + c) ∪ S.image (· - c)
  have hu : U.card < (univ : Finset (ZMod q)).card := by
    rw [card_univ, ZMod.card]
    have hh := Nat.mul_le_mul_right d hr
    have ht : U.card ≤ S.card + S.card + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le)
    omega
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [U, mem_union, not_or] at hy
  have yn : y ≠ 0 := fun e => hy.1.1 (e.symm ▸ (show (0 : ZMod q) ∈ S by simp [S]))
  let x := y^(2*(q/3)+1)
  have hx : x^3 = y := by
    dsimp [x]
    rw [← pow_mul, show (2*(q/3)+1)*3 = (q-1)*2+1 by omega, pow_succ,
      pow_mul, ZMod.pow_card_sub_one_eq_one yn, one_pow, one_mul]
  refine ⟨x, fun b => ?_⟩
  rw [hx]
  refine ⟨fun e => hy.1.1 ?_, fun e => hy.1.2 (mem_image.mpr ⟨_, hmem b, e.symm⟩),
    fun e => hy.2 (mem_image.mpr ⟨_, hmem b, ?_⟩)⟩
  · rw [← hx, e, ← pow_mul, mul_comm r, pow_mul]
    exact hmem _
  · exact sub_eq_iff_eq_add.mpr e.symm

lemma small_local {m a : ℕ} (hm : (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5))
    (ha : a = 3 ∨ a = 5) (p : ℕ) (hp : p.Prime) (hd : p ∣ 56) :
    (a : ZMod p) ≠ 0 ∧ (a : ZMod p)^3 ≠ ↑(6*m) ∧ (a : ZMod p)^3 + ↑(6*m) ≠ 0 := by
  rw [show 56 = 2^3 * 7 by decide] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one
    subst p
    rw [Nat.cast_mul, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rcases ha with rfl | rfl <;> decide
  · have : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one
    subst p
    rw [Nat.cast_mul, ← ZMod.natCast_mod m]
    rcases hm with h | h | h | h <;> rw [h] <;> rcases ha with rfl | rfl <;> decide

lemma square_residue (b : ℕ) : b^2 % 8 = 0 ∨ b^2 % 8 = 1 ∨ b^2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt b (by decide : 0 < 8)
  interval_cases h : b % 8 <;> decide

lemma cube_gap {n c : ℕ} (hc : 0 < c) (h : c < n) (b : ℕ) :
    n^3 - c ≠ b^3 ∧ n^3 + c ≠ b^3 := by
  have hnc : c < n^3 := h.trans_le (Nat.le_self_pow (by decide) n)
  rcases lt_trichotomy b n with hb | hb | hb
  · have h'' : b^3 + n ≤ n^3 := by
      have := Nat.mul_le_mul_right (n^2 + n*b + b^2) hb
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
    omega
  · subst b
    omega
  · have h'' : n^3 + n ≤ b^3 := by
      have := Nat.mul_le_mul_right (n^2 + n*b + b^2) hb
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
    omega

lemma small_exponents {m : ℕ} (hm : 0 < m) (n : ℕ)
    (hn : n ≡ (if 6*m % 4 = 0 then 3 else 5) [MOD 56]) (hc : 6*m < n)
    (r : ℕ) (hp : r.Prime) (hr : r ≤ 3) (b : ℕ) :
    n ≠ b^r ∧ n^3 - 6*m ≠ b^r ∧ n^3 + 6*m ≠ b^r := by
  have h2 := hp.two_le
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · have hn8 := hn.of_dvd (by decide : 8 ∣ 56)
    have sq := square_residue b
    have hnc := Nat.le_self_pow (by decide : 3 ≠ 0) n
    unfold Nat.ModEq at hn8
    split at hn8
    · have hn3 : n^3 % 8 = 3 := by rw [Nat.pow_mod, hn8]
      omega
    · have hn3 : n^3 % 8 = 5 := by rw [Nat.pow_mod, hn8]
      omega
  · refine ⟨?_, cube_gap (by omega) hc b⟩
    have hn7 := hn.of_dvd (by decide : 7 ∣ 56)
    unfold Nat.ModEq at hn7
    have hb : b^3 % 7 = 0 ∨ b^3 % 7 = 1 ∨ b^3 % 7 = 6 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt b (by decide : 0 < 7)
      interval_cases h : b % 7 <;> decide
    split at hn7 <;> omega

lemma avoid_progression : H1 := by
  intro m hm hm7 D
  suffices ∀ d : ℕ, ∃ M a : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → (a : ZMod p) ≠ 0 ∧
        (a : ZMod p)^3 ≠ ↑(6*m) ∧ (a : ZMod p)^3 + ↑(6*m) ≠ 0) ∧
      ∀ n : ℕ, n ≡ a [MOD M] → 6*m < n → ∀ r : ℕ, r.Prime → r ≤ d + 3 →
        ∀ b : ℕ, n ≠ b^r ∧ n^3 - 6*m ≠ b^r ∧ n^3 + 6*m ≠ b^r by
    obtain ⟨M, a, hM, hloc, h⟩ := this D
    exact ⟨M, a, hM, hloc, fun n hn hc r hr hD => h n hn hc r hr (by omega)⟩
  intro d
  induction d with
  | zero =>
    refine ⟨56, if 6*m % 4 = 0 then 3 else 5, by decide, small_local hm7 ?_,
      small_exponents hm⟩
    split <;> simp
  | succ d ih =>
    obtain ⟨M, a, hM, hloc, h⟩ := ih
    by_cases hr : (d+4).Prime
    · have hr5 : 5 ≤ d+4 := by
        by_contra! hlt
        rw [show d+4 = 4 by omega] at hr
        exact (by decide : ¬ Nat.Prime 4) hr
      obtain ⟨q, hq, hqp, h3, hd⟩ := auxiliary hr hr5 M
      have : Fact q.Prime := ⟨hqp⟩
      obtain ⟨x, hx⟩ := field_choice hr5 (by omega : 10 < q) h3 hd ↑(6*m)
      have co : M.Coprime q := (hqp.coprime_iff_not_dvd.mpr
        (fun hv => by have := Nat.le_of_dvd hM hv; omega)).symm
      obtain ⟨A, hA, hAx⟩ := Nat.chineseRemainder co a x.val
      have cast : (A : ZMod q) = x :=
        ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hAx).trans (ZMod.natCast_zmod_val x)
      refine ⟨M*q, A, Nat.mul_pos hM hqp.pos, ?_, ?_⟩
      · intro p hp hv
        rcases hp.dvd_mul.mp hv with hv | hv
        · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hA.of_dvd hv)]
          exact hloc p hp hv
        · have : p = q := ((Nat.dvd_prime hqp).mp hv).resolve_left hp.ne_one
          subst p
          rw [cast]
          simpa only [zero_pow (by omega : d+4 ≠ 0), zero_add] using hx 0
      · intro n hn hc r hp hr' b
        by_cases hrd : r ≤ d+3
        · exact h n ((hn.of_dvd (dvd_mul_right _ _)).trans hA) hc r hp hrd b
        have : r = d+4 := by omega
        subst r
        have hnq : (n : ZMod q) = x :=
          ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
            (hn.of_dvd (dvd_mul_left q M))).trans cast
        have hnc := Nat.le_self_pow (by decide : 3 ≠ 0) n
        have hz := hx ↑b
        rw [← hnq] at hz
        refine ⟨fun e => hz.1 ?_, fun e => hz.2.1 ?_, fun e => hz.2.2 ?_⟩
        · exact_mod_cast congrArg (fun t : ℕ => (t : ZMod q)) e
        · have he : n^3 = b^(d+4) + 6*m := by omega
          simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun t : ℕ => (t : ZMod q)) he
        · simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun t : ℕ => (t : ZMod q)) e
    · refine ⟨M, a, hM, hloc, ?_⟩
      intro n hn hc r hp hr'
      apply h n hn hc r hp
      have : r ≠ d+4 := fun he => hr (he ▸ hp)
      omega

lemma large_exponent {v D : ℕ} (hv : IsPrimePow v) (hnp : ¬v.Prime)
    (h : ∀ r : ℕ, r.Prime → r ≤ D → ∀ b : ℕ, v ≠ b^r) :
    ∃ p k : ℕ, 2 ≤ p ∧ D < k ∧ v = p^k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff v).mp hv
  refine ⟨p, k, hp.two_le, ?_, rfl⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp (by simpa only [pow_one] using hp)
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hk1
  by_contra! hle
  have hrD := (Nat.le_of_dvd hk hd).trans hle
  obtain ⟨t, ht⟩ := hd
  apply h r hr hrD (p^t)
  rw [ht, mul_comm, pow_mul]

lemma power_separation {b j k : ℕ} (hb : 2 ≤ b) (h : b^k < 2*b^j) : k ≤ j := by
  by_contra! hkj
  have he := Nat.pow_le_pow_right (by omega : 0 < b) (show j+1 ≤ k by omega)
  rw [pow_succ, mul_comm] at he
  exact (Nat.not_lt.mpr ((Nat.mul_le_mul_right (b^j) hb).trans he)) h

lemma count_errors {s : Finset ℕ} {D L : ℕ} (hD : 0 < D) (g : ℕ → ℕ)
    (hinj : Set.InjOn g ↑s)
    (hclose : ∀ i ∈ s, ∀ j ∈ s, g i < 2*g j)
    (hbound : ∀ i ∈ s, g i ≤ L^D)
    (hpow : ∀ i ∈ s, IsPrimePow (g i))
    (hex : ∀ i ∈ s, ∀ r : ℕ, r.Prime → r ≤ D → ∀ b : ℕ, g i ≠ b^r) :
    (s.filter fun i => ¬ (g i).Prime).card ≤ L := by
  let t := s.filter fun i => ¬ (g i).Prime
  have he (i : ℕ) (hi : i ∈ t) : ∃ p k : ℕ, 2 ≤ p ∧ D < k ∧ g i = p^k := by
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    exact large_exponent (hpow i h) h' (hex i h)
  choose! p k hk using he
  have hs : t ⊆ s := filter_subset _ _
  have hb : Set.MapsTo p ↑t ↑(Icc 1 L) := by
    intro i hi
    obtain ⟨hp, hlt, hgi⟩ := hk i hi
    have hu := hbound i (hs hi)
    rw [hgi] at hu
    exact mem_Icc.mpr ⟨by omega, (Nat.pow_le_pow_iff_left hD.ne').mp
      ((Nat.pow_le_pow_right (by omega) hlt.le).trans hu)⟩
  have hpi : Set.InjOn p ↑t := by
    intro i hi j hj hij
    obtain ⟨hp, _, hgi⟩ := hk i hi
    obtain ⟨_, _, hgj⟩ := hk j hj
    rw [← hij] at hgj
    have hij' := hclose i (hs hi) j (hs hj)
    have hji' := hclose j (hs hj) i (hs hi)
    rw [hgi, hgj] at hij' hji'
    have hke := le_antisymm (power_separation hp hij') (power_separation hp hji')
    apply hinj (hs hi) (hs hj)
    rw [hgi, hgj, hke]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn p hb hpi

lemma interval_estimates {X e c : ℕ} (he : 0 < e) (hc : c < X) :
    ∀ n : ℕ, 10*X^e ≤ n → n ≤ 11*X^e →
      c < n ∧ c < n^3 ∧ n ≤ (12*X)^(3*e) ∧
      999*(X^e)^3 ≤ n^3-c ∧ n^3+c ≤ 1332*(X^e)^3 ∧ n^3+c ≤ (12*X)^(3*e) := by
  intro n hl hu
  have hx := Nat.le_self_pow he.ne' X
  have ht := Nat.le_self_pow (by decide : 3 ≠ 0) (X^e)
  have hlo := Nat.pow_le_pow_left hl 3
  have hup := Nat.pow_le_pow_left hu 3
  have hv : (12*X^e)^3 ≤ (12*X)^(3*e) := by
    rw [mul_comm 3 e, pow_mul, mul_pow 12 X e]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_self_pow he.ne' 12)) _
  rw [mul_pow] at hlo hup hv
  norm_num at hlo hup hv
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a047363_R1.H2 := by
  intro h1 h2 m hm hcube hm7
  obtain ⟨e, he, h⟩ := h2 m hm hcube hm7
  obtain ⟨M, a, hM, hloc, hex⟩ := h1 m hm hm7 (3*e)
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X, hX, s, hs, hgood⟩ := h M a hM hloc (B+6*m)
  have hc : 6*m < X := by omega
  have hx := Nat.le_self_pow he.ne' X
  have ht := Nat.le_self_pow (by decide : 3 ≠ 0) (X^e)
  have bounds (i : ℕ) (hi : i ∈ s) :=
    interval_estimates he hc i (hgood i hi).1 (hgood i hi).2.1
  have avoid (i : ℕ) (hi : i ∈ s) :=
    hex i (hgood i hi).2.2.1 (bounds i hi).1
  have hD : 0 < 3*e := by omega
  have h0 : (s.filter fun i => ¬ i.Prime).card ≤ 12*X := by
    apply count_errors hD (fun i => i) (fun _ _ _ _ h => h)
    · intro i hi j hj
      have := (hgood i hi).2.1
      have := (hgood j hj).1
      omega
    · exact fun i hi => (bounds i hi).2.2.1
    · exact fun i hi => (hgood i hi).2.2.2.1
    · exact fun i hi r hr hd b => (avoid i hi r hr hd b).1
  have hminus : (s.filter fun i => ¬ (i^3-6*m).Prime).card ≤ 12*X := by
    apply count_errors hD (fun i => i^3-6*m)
    · intro i hi j hj heq
      have := (bounds i hi).2.1
      have := (bounds j hj).2.1
      change i^3-6*m = j^3-6*m at heq
      exact (Nat.pow_left_injective (by decide : 3 ≠ 0)) (show i^3 = j^3 by omega)
    · intro i hi j hj
      have := (bounds i hi).2.2.2.2.1
      have := (bounds j hj).2.2.2.1
      omega
    · intro i hi
      have := (bounds i hi).2.2.2.2.2
      omega
    · exact fun i hi => (hgood i hi).2.2.2.2.1
    · exact fun i hi r hr hd b => (avoid i hi r hr hd b).2.1
  have hplus : (s.filter fun i => ¬ (i^3+6*m).Prime).card ≤ 12*X := by
    apply count_errors hD (fun i => i^3+6*m)
    · intro i hi j hj heq
      exact (Nat.pow_left_injective (by decide : 3 ≠ 0)) (Nat.add_right_cancel heq)
    · intro i hi j hj
      have := (bounds i hi).2.2.2.2.1
      have := (bounds j hj).2.2.2.1
      omega
    · exact fun i hi => (bounds i hi).2.2.2.2.2
    · exact fun i hi => (hgood i hi).2.2.2.2.2
    · exact fun i hi r hr hd b => (avoid i hi r hr hd b).2.2
  have hu : ((s.filter fun i => ¬ i.Prime) ∪
      (s.filter fun i => ¬ (i^3-6*m).Prime) ∪
      (s.filter fun i => ¬ (i^3+6*m).Prime)).card < s.card := by
    apply lt_of_le_of_lt _ hs
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h0 hminus))
      hplus).trans (by omega)
  obtain ⟨n, hn, hclear⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, mem_filter, hn, true_and, not_or, not_not] at hclear
  have := (hgood n hn).1
  exact ⟨n, ⟨hclear.1.1, (bounds n hn).2.1, hclear.1.2, hclear.2⟩, by omega⟩

end OMA.R_oeis_a047363_R1_H2_R1

import OMAReductions.R_oeis_a397128_R3
import Mathlib

-- Step oeis-a397128.R3.H3: Existence of a lex least valid sequence by iterated Nat.find over valid extensions; greedy bound by extending the given initial segment with z and fresh large primes p^2 q, pq blocks
-- Credit: @jacobtop-tcg

namespace OMA.JgA397128

def D (D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : ℕ := if m = 0 then D0 else Q (2*(m-1)) * Q (2*(m-1)+1)

def c (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m = 0 then z else D D0 Q (m-1) * (Q (2*(m-1))^2 * Q (2*(m-1)+1))

lemma D_zero (D0 : ℕ) (Q : ℕ → ℕ) : D D0 Q 0 = D0 := by simp [D]

lemma D_succ (D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : D D0 Q (m+1) = Q (2*m) * Q (2*m+1) := by simp [D]

lemma c_zero (z D0 : ℕ) (Q : ℕ → ℕ) : c z D0 Q 0 = z := by simp [c]

lemma c_succ (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) :
    c z D0 Q (m+1) = D D0 Q m * (Q (2*m)^2 * Q (2*m+1)) := by simp [c]

lemma CD {D0 : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (m p : ℕ) (hp : p.Prime)
    (h : p ∣ D D0 Q m) : (m = 0 ∧ p ∣ D0) ∨ ∃ k, 2*m ≤ k+2 ∧ k+1 ≤ 2*m ∧ p = Q k := by
  cases m with
  | zero => left; exact ⟨rfl, by rwa [D_zero] at h⟩
  | succ m =>
    right
    rw [D_succ] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact ⟨2*m, by omega, by omega, (Nat.prime_dvd_prime_iff_eq hp (hQp _)).1 h⟩
    · exact ⟨2*m+1, by omega, by omega, (Nat.prime_dvd_prime_iff_eq hp (hQp _)).1 h⟩

lemma C {D0 : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (z m p : ℕ) (hp : p.Prime)
    (h : p ∣ c z D0 Q (m+1)) : (m = 0 ∧ p ∣ D0) ∨ ∃ k, 2*m ≤ k+2 ∧ k ≤ 2*m+1 ∧ p = Q k := by
  rw [c_succ] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases CD hQp m p hp h with h | ⟨k, h1, h2, h3⟩
    · left; exact h
    · right; exact ⟨k, h1, by omega, h3⟩
  · right
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact ⟨2*m, by omega, by omega,
        (Nat.prime_dvd_prime_iff_eq hp (hQp _)).1 (Nat.Prime.dvd_of_dvd_pow hp h)⟩
    · exact ⟨2*m+1, by omega, by omega, (Nat.prime_dvd_prime_iff_eq hp (hQp _)).1 h⟩

lemma F1 (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : Q (2*m) ∣ c z D0 Q (m+1) := by
  rw [c_succ]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ (by norm_num)) _) _

lemma F2 (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : Q (2*m+1) ∣ c z D0 Q (m+1) := by
  rw [c_succ]
  exact Dvd.dvd.mul_left (dvd_mul_left _ _) _

lemma F3 (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : Q (2*m) ∣ c z D0 Q (m+1+1) := by
  rw [c_succ, D_succ]
  exact Dvd.dvd.mul_right (dvd_mul_right _ _) _

lemma F4 (z D0 : ℕ) (Q : ℕ → ℕ) (m : ℕ) : Q (2*m+1) ∣ c z D0 Q (m+1+1) := by
  rw [c_succ, D_succ]
  exact Dvd.dvd.mul_right (dvd_mul_left _ _) _

lemma D_pos {D0 : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (hD0 : 0 < D0) (m : ℕ) :
    0 < D D0 Q m := by
  cases m with
  | zero => rw [D_zero]; exact hD0
  | succ m => rw [D_succ]; exact Nat.mul_pos (hQp _).pos (hQp _).pos

lemma c_pos {D0 : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (hD0 : 0 < D0) (z m : ℕ) :
    0 < c z D0 Q (m+1) := by
  rw [c_succ]
  exact Nat.mul_pos (D_pos hQp hD0 m) (Nat.mul_pos (pow_pos (hQp _).pos 2) (hQp _).pos)

lemma c_gt {D0 M : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (hQM : ∀ k, M < Q k)
    (hD0 : 0 < D0) (z m : ℕ) : M < c z D0 Q (m+1) :=
  lt_of_lt_of_le (hQM _) (Nat.le_of_dvd (c_pos hQp hD0 z m) (F1 z D0 Q m))

lemma cS {D0 M : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (hQi : Function.Injective Q)
    (hQM : ∀ k, M < Q k) (hD0 : 0 < D0) (hD0M : ∀ p : ℕ, p.Prime → p ∣ D0 → p ≤ M)
    (z m : ℕ) : OMA.S_oeis_a397128.S (c z D0 Q (m+1)) := by
  refine ⟨c_pos hQp hD0 z m, ?_, ?_⟩
  · intro hsq
    have h1 : Q (2*m) * Q (2*m) ∣ c z D0 Q (m+1) := by
      rw [c_succ, ← pow_two]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
    have h2 := Nat.isUnit_iff.mp (hsq _ h1)
    have h3 := (hQp (2*m)).one_lt
    omega
  · intro hpow
    have h2 := hpow (Q (2*m+1)) (hQp _) (F2 z D0 Q m)
    rw [c_succ, pow_two (Q (2*m+1)), ← mul_assoc] at h2
    have h3 : Q (2*m+1) ∣ D D0 Q m * Q (2*m)^2 :=
      Nat.dvd_of_mul_dvd_mul_right (hQp _).pos h2
    rcases (Nat.Prime.dvd_mul (hQp _)).1 h3 with h | h
    · rcases CD hQp m _ (hQp _) h with ⟨_, h0⟩ | ⟨k, k1, k2, k3⟩
      · have e1 := hD0M _ (hQp _) h0
        have e2 := hQM (2*m+1)
        omega
      · have e1 := hQi k3
        omega
    · have e1 := hQi ((Nat.prime_dvd_prime_iff_eq (hQp _) (hQp _)).1
        (Nat.Prime.dvd_of_dvd_pow (hQp _) h))
      omega

lemma c_ne {D0 M : ℕ} {Q : ℕ → ℕ} (hQp : ∀ k, (Q k).Prime) (hQi : Function.Injective Q)
    (hQM : ∀ k, M < Q k) (hD0 : 0 < D0) (hD0M : ∀ p : ℕ, p.Prime → p ∣ D0 → p ≤ M)
    (z : ℕ) (hzM : z ≤ M) : ∀ m m' : ℕ, m < m' → c z D0 Q m ≠ c z D0 Q m' := by
  intro m m' hlt heq
  obtain ⟨l', rfl⟩ : ∃ l', m' = l'+1 := ⟨m'-1, by omega⟩
  cases m with
  | zero =>
    rw [c_zero] at heq
    have e1 := c_gt hQp hQM hD0 z l'
    omega
  | succ l =>
    have h1 : Q (2*l'+1) ∣ c z D0 Q (l+1) := by rw [heq]; exact F2 z D0 Q l'
    rcases C hQp z l _ (hQp _) h1 with ⟨_, h0⟩ | ⟨k, k1, k2, k3⟩
    · have e1 := hD0M _ (hQp _) h0
      have e2 := hQM (2*l'+1)
      omega
    · have e1 := hQi k3
      omega

lemma exD0 (a : ℕ → ℕ) (K z : ℕ) (hz : 0 < z) :
    ∃ D0 : ℕ, 0 < D0 ∧ (∀ p : ℕ, p.Prime → p ∣ D0 → p ∣ z ∧ ¬(0 < K ∧ p ∣ a (K-1))) ∧
      (∀ p : ℕ, p.Prime → p ∣ z → ¬(0 < K ∧ p ∣ a (K-1)) → p ∣ D0) := by
  classical
  let s : Finset ℕ := Finset.filter (fun p : ℕ => ¬(0 < K ∧ p ∣ a (K-1))) z.primeFactors
  have hs : ∀ p : ℕ, p ∈ s ↔ p.Prime ∧ p ∣ z ∧ ¬(0 < K ∧ p ∣ a (K-1)) := by
    intro p
    simp only [s, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, hz.ne'⟩, h3⟩
  refine ⟨∏ q ∈ s, q, ?_, ?_, ?_⟩
  · apply Finset.prod_pos
    intro q hq
    exact ((hs q).1 hq).1.pos
  · intro p hp h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime (fun q : ℕ => q)).1 h
    have hq' := (hs q).1 hq
    have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.1).1 hpq
    subst e
    exact ⟨hq'.2.1, hq'.2.2⟩
  · intro p hp hpz hn
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) ((hs p).2 ⟨hp, hpz, hn⟩)

lemma exQ (M : ℕ) : ∃ Q : ℕ → ℕ, (∀ k, (Q k).Prime) ∧ Function.Injective Q ∧ ∀ k, M < Q k := by
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  refine ⟨fun k => Nat.nth Nat.Prime (M+1+k), fun k => Nat.prime_nth_prime _, ?_, ?_⟩
  · intro x y h
    have e := hm.injective h
    omega
  · intro k
    have hle : ∀ t : ℕ, t ≤ Nat.nth Nat.Prime t := by
      intro t
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have e0 : Nat.nth Nat.Prime t < Nat.nth Nat.Prime (t+1) := hm (Nat.lt_succ_self t)
        show t + 1 ≤ Nat.nth Nat.Prime (t+1)
        omega
    have e := hle (M+1+k)
    show M < Nat.nth Nat.Prime (M+1+k)
    omega

theorem ext_valid (a : ℕ → ℕ) (K z : ℕ)
    (hinj : ∀ i j, i < K → j < K → a i = a j → i = j)
    (hS : ∀ i, i < K → OMA.S_oeis_a397128.S (a i))
    (hrun : ∀ p : ℕ, p.Prime → ∀ n, n + 1 < K → p ∣ a n → (n = 0 ∨ ¬ p ∣ a (n-1)) →
      p ∣ a (n+1) ∧ (n + 2 < K → ¬ p ∣ a (n+2)))
    (hz : OMA.S_oeis_a397128.S z) (hne : ∀ j, j < K → a j ≠ z)
    (hloc : ∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K-1) → (p ∣ z ↔ K = 1 ∨ ¬ p ∣ a (K-2))) :
    ∃ b : ℕ → ℕ, OMA.S_oeis_a397128.Valid b ∧ (∀ j, j < K → b j = a j) ∧ b K = z := by
  obtain ⟨D0, hD0, hD0a, hD0b⟩ := exD0 a K z hz.1
  obtain ⟨M, hzM, hM⟩ : ∃ M, z ≤ M ∧ ∀ j, j < K → a j ≤ M :=
    ⟨z + ∑ i ∈ Finset.range K, a i, Nat.le_add_right _ _, fun j hj =>
      le_trans (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)) (Nat.le_add_left _ _)⟩
  obtain ⟨Q, hQp, hQi, hQM⟩ := exQ M
  have hD0M : ∀ p : ℕ, p.Prime → p ∣ D0 → p ≤ M := fun p hp h =>
    le_trans (Nat.le_of_dvd hz.1 (hD0a p hp h).1) hzM
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ → ℕ, (∀ n, n < K → b n = a n) ∧
      ∀ m, b (K+m) = c z D0 Q m :=
    ⟨fun n => if n < K then a n else c z D0 Q (n-K), fun n hn => if_pos hn, fun m => by
      have h : ¬ (K + m < K) := by omega
      simp [h]⟩
  have hsplit : ∀ n, n < K ∨ ∃ m, n = K + m := fun n => by
    rcases Nat.lt_or_ge n K with h | h
    · left; exact h
    · right; exact ⟨n - K, by omega⟩
  have hmix : ∀ i m, i < K → a i ≠ c z D0 Q m := by
    intro i m hi
    cases m with
    | zero => rw [c_zero]; exact hne i hi
    | succ m =>
      have e1 := c_gt hQp hQM hD0 z m
      have e2 := hM i hi
      omega
  have hcinj : ∀ m m', c z D0 Q m = c z D0 Q m' → m = m' := by
    intro m m' h
    rcases Nat.lt_trichotomy m m' with h1 | h1 | h1
    · exact absurd h (c_ne hQp hQi hQM hD0 hD0M z hzM m m' h1)
    · exact h1
    · exact absurd h.symm (c_ne hQp hQi hQM hD0 hD0M z hzM m' m h1)
  refine ⟨b, ⟨?_, ?_, ?_⟩, hb1, by have h := hb2 0; rw [c_zero] at h; exact h⟩
  · intro i j h
    rcases hsplit i with hi | ⟨m, rfl⟩ <;> rcases hsplit j with hj | ⟨m', rfl⟩
    · rw [hb1 i hi, hb1 j hj] at h
      exact hinj i j hi hj h
    · rw [hb1 i hi, hb2] at h
      exact absurd h (hmix i m' hi)
    · rw [hb1 j hj, hb2] at h
      exact absurd h.symm (hmix j m hj)
    · rw [hb2, hb2] at h
      rw [hcinj m m' h]
  · intro n
    rcases hsplit n with hn | ⟨m, rfl⟩
    · rw [hb1 n hn]; exact hS n hn
    · rw [hb2]
      cases m with
      | zero => rw [c_zero]; exact hz
      | succ m => exact cS hQp hQi hQM hD0 hD0M z m
  · intro p hp n hd hst
    rcases Nat.lt_trichotomy (n+1) K with hA | hB | hC
    · rw [hb1 n (by omega)] at hd
      have hst' : n = 0 ∨ ¬ p ∣ a (n-1) := by
        rcases hst with h | h
        · left; exact h
        · right; rwa [hb1 (n-1) (by omega)] at h
      obtain ⟨h1, h2⟩ := hrun p hp n hA hd hst'
      refine ⟨by rw [hb1 (n+1) hA]; exact h1, ?_⟩
      by_cases h : n + 2 < K
      · rw [hb1 _ h]; exact h2 h
      · have e : n + 2 = K + 0 := by omega
        rw [e, hb2, c_zero]
        intro hpz
        have h3 := (hloc p hp (by omega) (by rw [show K - 1 = n + 1 by omega]; exact h1)).1 hpz
        rcases h3 with h3 | h3
        · omega
        · apply h3
          rw [show K - 2 = n by omega]
          exact hd
    · rw [hb1 n (by omega)] at hd
      have hpa : p ∣ a (K-1) := by rw [show K - 1 = n by omega]; exact hd
      have hpz : p ∣ z := (hloc p hp (by omega) hpa).2 (by
        rcases hst with h | h
        · left; omega
        · right
          rw [show K - 2 = n - 1 by omega]
          rwa [hb1 (n-1) (by omega)] at h)
      have e1 : n + 1 = K + 0 := by omega
      have e2 : n + 2 = K + 1 := by omega
      rw [e1, e2, hb2, hb2, c_zero]
      refine ⟨hpz, ?_⟩
      intro h
      rcases C hQp z 0 p hp h with ⟨_, h0⟩ | ⟨k, _, _, rfl⟩
      · exact (hD0a p hp h0).2 ⟨by omega, hpa⟩
      · have e3 := Nat.le_of_dvd (hS (K-1) (by omega)).1 hpa
        have e4 := hM (K-1) (by omega)
        have e5 := hQM k
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
      rw [hb2] at hd
      cases m with
      | zero =>
        rw [c_zero] at hd
        have hn : ¬ (0 < K ∧ p ∣ a (K-1)) := by
          rintro ⟨hK, hpa⟩
          rcases hst with h | h
          · omega
          · apply h
            rw [show K + 0 - 1 = K - 1 by omega, hb1 (K-1) (by omega)]
            exact hpa
        have hpD := hD0b p hp hd hn
        rw [show K + 0 + 1 = K + 1 by omega, show K + 0 + 2 = K + 2 by omega, hb2, hb2]
        refine ⟨by show p ∣ c z D0 Q (0+1); rw [c_succ, D_zero]; exact Dvd.dvd.mul_right hpD _, ?_⟩
        intro h
        rcases C hQp z 1 p hp h with ⟨h0, _⟩ | ⟨k, _, _, rfl⟩
        · omega
        · have e3 := Nat.le_of_dvd hz.1 hd
          have e5 := hQM k
          omega
      | succ m =>
        have hprev : ¬ p ∣ c z D0 Q m := by
          rcases hst with h | h
          · omega
          · rwa [show K + (m+1) - 1 = K + m by omega, hb2] at h
        rw [show K + (m+1) + 1 = K + (m+1+1) by omega,
          show K + (m+1) + 2 = K + (m+1+1+1) by omega, hb2, hb2]
        rcases C hQp z m p hp hd with ⟨rfl, h0⟩ | ⟨k, hk1, hk2, rfl⟩
        · rw [c_zero] at hprev
          exact absurd (hD0a p hp h0).1 hprev
        · have hk : 2*m ≤ k := by
            by_contra hlt
            obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
            have hk' : k = 2*l ∨ k = 2*l+1 := by omega
            rcases hk' with rfl | rfl
            · exact hprev (F1 z D0 Q l)
            · exact hprev (F2 z D0 Q l)
          have hk' : k = 2*m ∨ k = 2*m+1 := by omega
          refine ⟨?_, ?_⟩
          · rcases hk' with rfl | rfl
            · exact F3 z D0 Q m
            · exact F4 z D0 Q m
          · intro h
            rcases C hQp z (m+1+1) _ (hQp _) h with ⟨h0, _⟩ | ⟨k', k1, k2, k3⟩
            · omega
            · have e1 := hQi k3
              omega

lemma S12 : OMA.S_oeis_a397128.S 12 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro hsq
    have h2 := Nat.isUnit_iff.mp (hsq 2 ⟨3, by norm_num⟩)
    omega
  · intro hpow
    have h2 := hpow 3 (by norm_num) (by norm_num)
    exact absurd h2 (by norm_num)

lemma exValid : ∃ b : ℕ → ℕ, OMA.S_oeis_a397128.Valid b := by
  obtain ⟨b, hb, _, _⟩ := ext_valid (fun _ => 0) 0 12 (fun i j hi => by omega)
    (fun i hi => by omega) (fun p _ n hn => by omega) S12 (fun j hj => by omega)
    (fun p _ hK => by omega)
  exact ⟨b, hb⟩

lemma step_ex (b : ℕ → ℕ) (hb : OMA.S_oeis_a397128.Valid b) (n : ℕ) :
    ∃ d : ℕ → ℕ, OMA.S_oeis_a397128.Valid d ∧ (∀ j, j < n → d j = b j) ∧
      ∀ e : ℕ → ℕ, OMA.S_oeis_a397128.Valid e → (∀ j, j < n → e j = b j) → d n ≤ e n := by
  classical
  have hex : ∃ z, ∃ d : ℕ → ℕ, OMA.S_oeis_a397128.Valid d ∧ (∀ j, j < n → d j = b j) ∧ d n = z :=
    ⟨b n, b, hb, fun _ _ => rfl, rfl⟩
  obtain ⟨d, hd1, hd2, hd3⟩ := Nat.find_spec hex
  refine ⟨d, hd1, hd2, fun e he1 he2 => ?_⟩
  rw [hd3]
  exact Nat.find_min' hex ⟨e, he1, he2, rfl⟩

theorem exLex : ∃ a : ℕ → ℕ, OMA.S_oeis_a397128.IsLexLeast a := by
  classical
  obtain ⟨v0, hv0⟩ := exValid
  have key : ∀ (x : {b : ℕ → ℕ // OMA.S_oeis_a397128.Valid b}) (n : ℕ),
      ∃ y : {b : ℕ → ℕ // OMA.S_oeis_a397128.Valid b}, (∀ j, j < n → y.1 j = x.1 j) ∧
        ∀ e : ℕ → ℕ, OMA.S_oeis_a397128.Valid e → (∀ j, j < n → e j = x.1 j) → y.1 n ≤ e n :=
    fun x n => by
      obtain ⟨d, h1, h2, h3⟩ := step_ex x.1 x.2 n
      exact ⟨⟨d, h1⟩, h2, h3⟩
  choose f hf1 hf2 using key
  obtain ⟨B, hB⟩ : ∃ B : ℕ → {b : ℕ → ℕ // OMA.S_oeis_a397128.Valid b},
      ∀ n, B (n+1) = f (B n) n :=
    ⟨fun n => Nat.rec (motive := fun _ => {b : ℕ → ℕ // OMA.S_oeis_a397128.Valid b}) ⟨v0, hv0⟩
      (fun n x => f x n) n, fun n => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = (B (n+1)).1 n := ⟨fun n => (B (n+1)).1 n, fun _ => rfl⟩
  have hagree : ∀ m j, j < m → (B m).1 j = a j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · rw [hB, hf1 _ _ _ h]; exact ih j h
      · rw [h, ha]
  refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j h
    apply (B (i+j+1)).2.1
    rw [hagree _ i (by omega), hagree _ j (by omega)]
    exact h
  · intro n
    rw [← hagree (n+1) n (by omega)]
    exact (B (n+1)).2.2.1 n
  · intro p hp n hd hst
    have h := (B (n+3)).2.2.2 p hp n
    rw [hagree (n+3) n (by omega), hagree (n+3) (n-1) (by omega),
      hagree (n+3) (n+1) (by omega), hagree (n+3) (n+2) (by omega)] at h
    exact h hd hst
  · intro b hb
    by_cases h : b = a
    · left; exact h
    · right
      have hne : ∃ i, a i ≠ b i := by
        by_contra hcon
        exact h (funext fun i => by
          by_contra hi
          exact hcon ⟨i, fun e => hi e.symm⟩)
      refine ⟨Nat.find hne, fun j hj => not_not.mp (Nat.find_min hne hj), ?_⟩
      have hle : a (Nat.find hne) ≤ b (Nat.find hne) := by
        rw [ha, hB]
        exact hf2 _ _ b hb (fun j hj => by
          rw [hagree _ j hj]
          exact (not_not.mp (Nat.find_min hne hj)).symm)
      exact lt_of_le_of_ne hle (Nat.find_spec hne)

end OMA.JgA397128

theorem OMA.solution : OMA.R_oeis_a397128_R3.H3 := by
  show (∃ a : ℕ → ℕ, OMA.S_oeis_a397128.IsLexLeast a) ∧ ∀ a : ℕ → ℕ, OMA.S_oeis_a397128.IsLexLeast a → ∀ K z : ℕ, OMA.S_oeis_a397128.S z → (∀ j : ℕ, j < K → a j ≠ z) → (∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K - 1) → (p ∣ z ↔ K = 1 ∨ ¬ p ∣ a (K - 2))) → a K ≤ z
  refine ⟨OMA.JgA397128.exLex, ?_⟩
  intro a ha K z hz hne hloc
  obtain ⟨b, hb, hb1, hb2⟩ := OMA.JgA397128.ext_valid a K z (fun i j _ _ h => ha.1.1 h)
    (fun i _ => ha.1.2.1 i)
    (fun p hp n _ hd hst => ⟨(ha.1.2.2 p hp n hd hst).1, fun _ => (ha.1.2.2 p hp n hd hst).2⟩)
    hz hne hloc
  rcases ha.2 b hb with h | ⟨i, h1, h2⟩
  · rw [← hb2, h]
  · rcases Nat.lt_trichotomy i K with h | h | h
    · rw [hb1 i h] at h2
      exact absurd h2 (lt_irrefl _)
    · rw [h, hb2] at h2
      exact h2.le
    · have h3 := h1 K h
      rw [hb2] at h3
      exact h3.le

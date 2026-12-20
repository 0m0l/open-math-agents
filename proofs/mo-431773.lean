import OMAStatements.S_mo_431773

open OMA.S_mo_431773

namespace OMA_mo_431773_Proof

/-! ### Part 1: Infinitely Many Primes `p ≡ 1 (mod 8)` -/

private lemma exists_prime_mod_eight_gt (n : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p % 8 = 1 := by
  let M : ℕ := 2 * n.factorial
  let A : ℕ := M ^ 4 + 1
  have hM_ge : 2 ≤ M := by
    have hfac : 1 ≤ n.factorial := Nat.factorial_pos n
    omega
  have hA_ne1 : A ≠ 1 := by
    have : 2 ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hM_ge 4
    omega
  let p : ℕ := A.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hA_ne1
  have hpA : p ∣ A := Nat.minFac_dvd A
  have hp_not_dvd_M : ¬ p ∣ M := by
    intro h
    have h1 : p ∣ M ^ 4 := dvd_pow h (by decide : 4 ≠ 0)
    have h2 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpA h1
      simpa [A] using hsub
    exact hp.not_dvd_one h2
  have hn_lt_p : n < p := by
    by_contra hle
    push Not at hle
    have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
    exact hp_not_dvd_M (dvd_mul_of_dvd_right h1 2)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    apply hp_not_dvd_M
    rw [h2]
    exact dvd_mul_right 2 n.factorial
  have : Fact p.Prime := ⟨hp⟩
  have hM_ne0 : (M : ZMod p) ≠ 0 := by
    intro h0
    exact hp_not_dvd_M ((ZMod.natCast_eq_zero_iff M p).mp h0)
  let u : (ZMod p)ˣ := Units.mk0 (M : ZMod p) hM_ne0
  have hu4 : (u : ZMod p) ^ 4 = -1 := by
    have hA0 : ((M ^ 4 + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff A p).mpr hpA
    push_cast at hA0
    have : (M : ZMod p) ^ 4 = -1 := eq_neg_of_add_eq_zero_left hA0
    simpa [u] using this
  have hu4_ne1 : u ^ 4 ≠ 1 := by
    intro h1
    have h1' : (u : ZMod p) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1]; rfl
    rw [hu4] at h1'
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        have := congrArg (fun x => x + (1 : ZMod p)) h1'
        simpa using this.symm
      simpa [one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have hu8 : u ^ 8 = 1 := by
    ext
    push_cast
    calc (u : ZMod p) ^ 8 = ((u : ZMod p) ^ 4) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ 2 := by rw [hu4]
      _ = 1 := by ring
  have hord_dvd : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
  have hord_not_dvd4 : ¬ orderOf u ∣ 4 := by
    intro h4
    exact hu4_ne1 (orderOf_dvd_iff_pow_eq_one.mp h4)
  have hord_eq8 : orderOf u = 8 := by
    have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
    have hpos : 0 < orderOf u := orderOf_pos u
    interval_cases h : orderOf u <;> simp_all
  have h8_dvd_card : 8 ∣ p - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rw [hord_eq8, ZMod.card_units] at h1
    exact h1
  have hp_mod : p % 8 = 1 := by
    obtain ⟨k, hk⟩ := h8_dvd_card
    have hp1 : 1 ≤ p := hp.one_lt.le
    omega
  exact ⟨p, hp, hn_lt_p, hp_mod⟩

private lemma exists_primes_mod_eight (m : ℕ) :
    ∃ P : Finset ℕ, P.card = m ∧ ∀ p ∈ P, Nat.Prime p ∧ p % 8 = 1 := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨P, hcard, hP⟩ := ih
    let B : ℕ := P.sup id
    obtain ⟨q, hq, hBq, hq8⟩ := exists_prime_mod_eight_gt B
    have hq_not_mem : q ∉ P := by
      intro hmem
      have hle : q ≤ B := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert q P, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hq_not_mem, hcard]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨hq, hq8⟩
      · exact hP p hp'

/-! ### Part 2: Finite Ramsey's Theorem for Symmetric 2-Colorings -/

private lemma ramsey_two_color (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) :
    ∀ n a b : ℕ, a + b = n → ∀ U : Finset ℕ, 2 ^ n ≤ U.card →
      (∃ A ⊆ U, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y) ∨
      (∃ B ⊆ U, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y) := by
  intro n
  induction n with
  | zero =>
    intro a b hab U _
    have ha : a = 0 := by omega
    subst ha
    exact Or.inl ⟨∅, Finset.empty_subset U, rfl, by simp⟩
  | succ n ih =>
    intro a b hab U hU
    cases a with
    | zero =>
      exact Or.inl ⟨∅, Finset.empty_subset U, rfl, by simp⟩
    | succ a =>
      cases b with
      | zero =>
        exact Or.inr ⟨∅, Finset.empty_subset U, rfl, by simp⟩
      | succ b =>
        have hU_pos : 0 < U.card := by
          have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hU_pos
        let U' : Finset ℕ := U.erase v
        let U1 : Finset ℕ := U'.filter (fun x => R v x)
        let U2 : Finset ℕ := U'.filter (fun x => ¬ R v x)
        have hsum : U1.card + U2.card = U'.card := by
          have hdisj : Disjoint U1 U2 := by
            rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
          have hunion : U1 ∪ U2 = U' := by
            ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hU' : U'.card = U.card - 1 := Finset.card_erase_of_mem hv
        have hsplit : 2 ^ n ≤ U1.card ∨ 2 ^ n ≤ U2.card := by
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        rcases hsplit with h1 | h2
        · rcases ih a (b + 1) (by omega) U1 h1 with ⟨A, hAU1, hAcard, hAR⟩ | ⟨B, hBU1, hBcard, hBR⟩
          · left
            have hv_not : v ∉ A := by
              intro hmem
              have := (Finset.mem_filter.mp (hAU1 hmem)).1
              exact (Finset.mem_erase.mp this).1 rfl
            refine ⟨insert v A, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAU1 hxA)).1
            · rw [Finset.card_insert_of_notMem hv_not, hAcard]
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxA <;>
                rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hAU1 hyA)).2
              · exact hsym y x (Finset.mem_filter.mp (hAU1 hxA)).2
              · exact hAR x hxA y hyA hxy
          · right
            refine ⟨B, ?_, hBcard, hBR⟩
            intro x hx
            exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBU1 hx)).1
        · rcases ih (a + 1) b (by omega) U2 h2 with ⟨A, hAU2, hAcard, hAR⟩ | ⟨B, hBU2, hBcard, hBR⟩
          · left
            refine ⟨A, ?_, hAcard, hAR⟩
            intro x hx
            exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAU2 hx)).1
          · right
            have hv_not : v ∉ B := by
              intro hmem
              have := (Finset.mem_filter.mp (hBU2 hmem)).1
              exact (Finset.mem_erase.mp this).1 rfl
            refine ⟨insert v B, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBU2 hxB)).1
            · rw [Finset.card_insert_of_notMem hv_not, hBcard]
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxB <;>
                rcases Finset.mem_insert.mp hy with rfl | hyB
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hBU2 hyB)).2
              · intro hR
                exact (Finset.mem_filter.mp (hBU2 hxB)).2 (hsym x y hR)
              · exact hBR x hxB y hyB hxy

/-! ### Part 3: Elementary Hensel Lifting Over `ℤ` -/

private lemma hensel_sq_two {b : ℤ} (hb : b % 8 = 1) (k : ℕ) :
    ∃ w : ℤ, (2 : ℤ) ^ k ∣ (w ^ 2 - b) := by
  suffices h : ∀ n : ℕ, 3 ≤ n → ∃ w : ℤ, w % 2 = 1 ∧ (2 : ℤ) ^ n ∣ (w ^ 2 - b) by
    obtain ⟨w, _, hw⟩ := h (max k 3) (le_max_right k 3)
    exact ⟨w, dvd_trans (pow_dvd_pow (2 : ℤ) (le_max_left k 3)) hw⟩
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h3 : n < 3
    · have hn3 : n + 1 = 3 := by omega
      rw [hn3]
      refine ⟨1, by decide, ?_⟩
      omega
    · push Not at h3
      obtain ⟨w, hw_odd, ⟨q, hq⟩⟩ := ih h3
      by_cases hq_even : q % 2 = 0
      · refine ⟨w, hw_odd, ?_⟩
        obtain ⟨r, hr⟩ : ∃ r : ℤ, q = 2 * r := ⟨q / 2, by omega⟩
        refine ⟨r, ?_⟩
        rw [hq, hr, pow_succ]
        ring
      · refine ⟨w + (2 : ℤ) ^ (n - 1), ?_, ?_⟩
        · have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (n - 1) := dvd_pow_self (2 : ℤ) (by omega)
          obtain ⟨m, hm⟩ := h2dvd
          omega
        · have hqw_even : (q + w) % 2 = 0 := by omega
          obtain ⟨r, hr⟩ : ∃ r : ℤ, q + w = 2 * r := ⟨(q + w) / 2, by omega⟩
          have hpow1 : (2 : ℤ) * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ n := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have hpow2 : (2 : ℤ) ^ (n + 1) ∣ ((2 : ℤ) ^ (n - 1)) ^ 2 := by
            rw [← pow_mul]
            exact pow_dvd_pow (2 : ℤ) (by omega)
          obtain ⟨s, hs⟩ := hpow2
          refine ⟨r + s, ?_⟩
          calc (w + (2 : ℤ) ^ (n - 1)) ^ 2 - b
              = (w ^ 2 - b) + (2 * (2 : ℤ) ^ (n - 1)) * w + ((2 : ℤ) ^ (n - 1)) ^ 2 := by ring
            _ = (2 : ℤ) ^ n * q + (2 : ℤ) ^ n * w + (2 : ℤ) ^ (n + 1) * s := by
                rw [hq, hpow1, hs]
            _ = (2 : ℤ) ^ n * (q + w) + (2 : ℤ) ^ (n + 1) * s := by ring
            _ = (2 : ℤ) ^ (n + 1) * (r + s) := by rw [hr, pow_succ]; ring

private lemma exists_linear_congr_prime {p : ℕ} (hp : Nat.Prime p) {a q : ℤ}
    (ha : ¬((p : ℤ) ∣ a)) : ∃ t : ℤ, (p : ℤ) ∣ (a * t + q) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  let t0 : ZMod p := -(q : ZMod p) * (a : ZMod p)⁻¹
  refine ⟨t0.val, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  simp only [ZMod.natCast_zmod_val, t0]
  field_simp [ha0]
  ring

private lemma hensel_sq_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {a : ℤ}
    (hroot : ∃ w0 : ℤ, ¬((p : ℤ) ∣ w0) ∧ (p : ℤ) ∣ (w0 ^ 2 - a)) (k : ℕ) :
    ∃ w : ℤ, (p : ℤ) ^ k ∣ (w ^ 2 - a) := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∃ w : ℤ, ¬((p : ℤ) ∣ w) ∧ (p : ℤ) ^ n ∣ (w ^ 2 - a) by
    obtain ⟨w, _, hw⟩ := h (max k 1) (le_max_right k 1)
    exact ⟨w, dvd_trans (pow_dvd_pow (p : ℤ) (le_max_left k 1)) hw⟩
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨w0, hw0, hdvd⟩ := hroot
      exact ⟨w0, hw0, by simpa using hdvd⟩
    | succ m =>
      obtain ⟨w, hw_ndvd, ⟨q, hq⟩⟩ := ih (by omega)
      have h2w_ndvd : ¬((p : ℤ) ∣ (2 * w)) := by
        intro h
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd h with h2 | hw
        · have : p ∣ 2 := Int.ofNat_dvd.mp h2
          have := Nat.le_of_dvd (by decide) this
          have := hp.two_le
          omega
        · exact hw_ndvd hw
      obtain ⟨t, ⟨r, hr⟩⟩ := exists_linear_congr_prime hp h2w_ndvd (q := q)
      refine ⟨w + (p : ℤ) ^ (m + 1) * t, ?_, ?_⟩
      · intro h
        have h1 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) * t :=
          dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) t
        exact hw_ndvd ((dvd_add_left h1).mp h)
      · have hpow2 : (p : ℤ) ^ (m + 2) ∣ ((p : ℤ) ^ (m + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) (by omega)
        obtain ⟨s, hs⟩ := hpow2
        refine ⟨r + s * t ^ 2, ?_⟩
        calc (w + (p : ℤ) ^ (m + 1) * t) ^ 2 - a
            = (w ^ 2 - a) + (p : ℤ) ^ (m + 1) * (2 * w * t) + ((p : ℤ) ^ (m + 1)) ^ 2 * t ^ 2 := by ring
          _ = (p : ℤ) ^ (m + 1) * (2 * w * t + q) + (p : ℤ) ^ (m + 2) * s * t ^ 2 := by
              rw [hq, hs]; ring
          _ = (p : ℤ) ^ (m + 1) * ((p : ℤ) * r) + (p : ℤ) ^ (m + 2) * s * t ^ 2 := by rw [hr]
          _ = (p : ℤ) ^ (m + 2) * (r + s * t ^ 2) := by rw [pow_succ]; ring

private lemma hensel_fourth_coeff {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {A B : ℤ}
    (hA : ¬((p : ℤ) ∣ A))
    (hroot : ∃ v0 : ℤ, ¬((p : ℤ) ∣ v0) ∧ (p : ℤ) ∣ (A * v0 ^ 4 + B)) (k : ℕ) :
    ∃ v : ℤ, ¬((p : ℤ) ∣ v) ∧ (p : ℤ) ^ k ∣ (A * v ^ 4 + B) := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∃ v : ℤ, ¬((p : ℤ) ∣ v) ∧ (p : ℤ) ^ n ∣ (A * v ^ 4 + B) by
    obtain ⟨v, hv, hdvd⟩ := h (max k 1) (le_max_right k 1)
    exact ⟨v, hv, dvd_trans (pow_dvd_pow (p : ℤ) (le_max_left k 1)) hdvd⟩
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨v0, hv0, hdvd⟩ := hroot
      exact ⟨v0, hv0, by simpa using hdvd⟩
    | succ m =>
      obtain ⟨v, hv_ndvd, ⟨q, hq⟩⟩ := ih (by omega)
      have hderiv_ndvd : ¬((p : ℤ) ∣ (4 * A * v ^ 3)) := by
        intro h
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd h with h4A | hv3
        · rcases hpZ.dvd_or_dvd h4A with h4 | hA'
          · have : p ∣ 4 := Int.ofNat_dvd.mp h4
            have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
            have := Nat.le_of_dvd (by decide) h2
            have := hp.two_le
            omega
          · exact hA hA'
        · exact hv_ndvd (hpZ.dvd_of_dvd_pow hv3)
      obtain ⟨t, ⟨r, hr⟩⟩ := exists_linear_congr_prime hp hderiv_ndvd (q := q)
      refine ⟨v + (p : ℤ) ^ (m + 1) * t, ?_, ?_⟩
      · intro h
        have h1 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) * t :=
          dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) t
        exact hv_ndvd ((dvd_add_left h1).mp h)
      · have hpow2 : (p : ℤ) ^ (m + 2) ∣ ((p : ℤ) ^ (m + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) (by omega)
        obtain ⟨s, hs⟩ := hpow2
        let rem : ℤ := A * (6 * v ^ 2 * t ^ 2 + 4 * v * (p : ℤ) ^ (m + 1) * t ^ 3 +
          ((p : ℤ) ^ (m + 1)) ^ 2 * t ^ 4)
        refine ⟨r + s * rem, ?_⟩
        calc A * (v + (p : ℤ) ^ (m + 1) * t) ^ 4 + B
            = (A * v ^ 4 + B) + (p : ℤ) ^ (m + 1) * (4 * A * v ^ 3 * t) +
                ((p : ℤ) ^ (m + 1)) ^ 2 * rem := by dsimp [rem]; ring
          _ = (p : ℤ) ^ (m + 1) * (4 * A * v ^ 3 * t + q) +
                (p : ℤ) ^ (m + 2) * s * rem := by rw [hq, hs]; ring
          _ = (p : ℤ) ^ (m + 1) * ((p : ℤ) * r) + (p : ℤ) ^ (m + 2) * s * rem := by rw [hr]
          _ = (p : ℤ) ^ (m + 2) * (r + s * rem) := by rw [pow_succ]; ring

/-! ### Part 4: `𝔽_p`-Solubility via Pigeonhole (`p ≡ 3 mod 4`) and Jacobi Sums (`p ≡ 1 mod 4`) -/

private lemma exists_sol_mod_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (b c : ZMod p) (hb : b ≠ 0) :
    ∃ u w : ZMod p, w ^ 2 = b * u ^ 4 + 4 * b * c ^ 2 := by
  have hp : Nat.Prime p := Fact.out
  let m : ℕ := (p + 1) / 2
  have hm : 2 * m = p + 1 := by omega
  let S1 : Finset (ZMod p) := (Finset.range m).image (fun n : ℕ => (n : ZMod p) ^ 2)
  have hS1_card : S1.card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy
      have hprod : ((x : ZMod p) - (y : ZMod p)) * ((x : ZMod p) + (y : ZMod p)) = 0 := by
        linear_combination hxy
      rcases mul_eq_zero.mp hprod with hsub | hadd
      · have heq : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp hsub
        have hx' : x % p = x := Nat.mod_eq_of_lt (by omega)
        have hy' : y % p = y := Nat.mod_eq_of_lt (by omega)
        have := congrArg ZMod.val heq
        simp only [ZMod.val_natCast, hx', hy'] at this
        exact this
      · have hzero : ((x + y : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
        have hdvd : p ∣ x + y := (ZMod.natCast_eq_zero_iff (x + y) p).mp hzero
        have hlt : x + y < p := by omega
        have hxy0 : x + y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
  let f : ZMod p → ZMod p := fun z => b * z + 4 * b * c ^ 2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have : b * (x - y) = 0 := by dsimp [f] at hxy; linear_combination hxy
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  let S2 : Finset (ZMod p) := S1.image f
  have hS2_card : S2.card = m := by
    rw [Finset.card_image_of_injective S1 hf_inj, hS1_card]
  have hnot_disj : ¬ Disjoint S1 S2 := by
    intro hdisj
    have hcard_union : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint hdisj
    have hle : (S1 ∪ S2).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card p] at hle
    omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨z0, hz0, hz2eq⟩ := Finset.mem_image.mp hz2
  obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hz0
  let y : ZMod p := (y0 : ZMod p)
  let u : ZMod p := y ^ ((p + 1) / 4)
  have hu4 : u ^ 4 = y ^ 2 := by
    dsimp [u]
    rw [← pow_mul]
    have hmul : (p + 1) / 4 * 4 = p + 1 := by omega
    rw [hmul]
    by_cases hy0 : y = 0
    · rw [hy0]
      simp [zero_pow (by omega : p + 1 ≠ 0)]
    · have hfermat : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
      have hsplit : p + 1 = (p - 1) + 2 := by omega
      rw [hsplit, pow_add, hfermat, one_mul]
  refine ⟨u, (w0 : ZMod p), ?_⟩
  rw [hu4]
  exact hz2eq.symm

/-! #### Gaussian Integer Helpers and Quartic Jacobi Sum `J(χ₄, χ₂)` -/

private def ziMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def ziConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1, -a.2)
private def ziScale (c : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (c * a.1, c * a.2)
private def powI (k : ℕ) : ℤ × ℤ :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private lemma powI_add (a b : ℕ) : powI (a + b) = ziMul (powI a) (powI b) := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  dsimp [powI, ziMul]
  rw [hab]
  generalize a % 4 = r at ha ⊢
  generalize b % 4 = s at hb ⊢
  interval_cases r <;> interval_cases s <;> decide

private lemma powI_mul_conj (k : ℕ) : ziMul (powI k) (ziConj (powI k)) = (1, 0) := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  dsimp [powI, ziMul, ziConj]
  generalize k % 4 = r at hk ⊢
  interval_cases r <;> decide

private lemma ziMul_assoc (a b c : ℤ × ℤ) : ziMul (ziMul a b) c = ziMul a (ziMul b c) := by
  ext <;> dsimp [ziMul] <;> ring

private lemma ziMul_comm (a b : ℤ × ℤ) : ziMul a b = ziMul b a := by
  ext <;> dsimp [ziMul] <;> ring

private lemma exists_quartic_char {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ (χ₄ : ZMod p → ℤ × ℤ) (χ₂ : ZMod p → ℤ) (g : (ZMod p)ˣ),
      χ₄ 0 = (0, 0) ∧ χ₂ 0 = 0 ∧ χ₄ 1 = (1, 0) ∧ χ₂ 1 = 1 ∧
      χ₄ (g : ZMod p) = (0, 1) ∧ χ₂ (g : ZMod p) = -1 ∧
      (∀ x y, χ₄ (x * y) = ziMul (χ₄ x) (χ₄ y)) ∧
      (∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y) ∧
      (∀ x, x ≠ 0 → ziMul (χ₄ x) (ziConj (χ₄ x)) = (1, 0)) ∧
      (∀ x, x ≠ 0 → χ₂ x * χ₂ x = 1) ∧
      (∀ x, ziScale (χ₂ x) (χ₄ x) = ziConj (χ₄ x)) ∧
      (∀ F : ZMod p → ℤ, ∑ x : ZMod p, F (x ^ 4) = ∑ y : ZMod p, (1 + χ₂ y + 2 * (χ₄ y).1) * F y) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgp : g ^ (p - 1) = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
  have hlog : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, k < p - 1 ∧ g ^ k = x := by
    intro x
    obtain ⟨m, hm⟩ := hg x
    have hp1 : (0 : ℤ) < (p - 1 : ℤ) := by have := hp.two_le; omega
    let r : ℤ := m % (p - 1 : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hp1)
    have hrlt : r < (p - 1 : ℤ) := Int.emod_lt_of_pos m hp1
    refine ⟨r.toNat, by omega, ?_⟩
    have hgpZ : g ^ (p - 1 : ℤ) = 1 := by
      have hsub : ((p - 1 : ℕ) : ℤ) = (p - 1 : ℤ) := by have := hp.two_le; omega
      rw [← hsub, zpow_natCast]; exact hgp
    have hdiv : m = (p - 1 : ℤ) * (m / (p - 1 : ℤ)) + r := (Int.mul_ediv_add_emod m (p - 1 : ℤ)).symm
    have hmod : g ^ r = g ^ m := by
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, hgpZ, one_zpow, one_mul]
    have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    dsimp only at hm
    rw [← zpow_natCast, hcast, hmod, hm]
  have hpow_inj : ∀ k1 k2 : ℕ, k1 < p - 1 → k2 < p - 1 → g ^ k1 = g ^ k2 → k1 = k2 := by
    intro k1 k2 h1 h2 heq
    wlog hle : k1 ≤ k2 generalizing k1 k2
    · exact (this k2 k1 h2 h1 heq.symm (le_of_not_ge hle)).symm
    have hsub : g ^ (k2 - k1) = 1 := by
      rw [← mul_left_cancel_iff (a := g ^ k1), ← pow_add, Nat.add_sub_cancel' hle, mul_one]
      exact heq.symm
    have hdvd : p - 1 ∣ k2 - k1 := by rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hsub
    have hzero : k2 - k1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hpow_mod : ∀ k1 k2 : ℕ, g ^ k1 = g ^ k2 → k1 % (p - 1) = k2 % (p - 1) := by
    intro k1 k2 heq
    have hmod_pow : ∀ k : ℕ, g ^ (k % (p - 1)) = g ^ k := by
      intro k
      conv_rhs => rw [← Nat.div_add_mod k (p - 1), pow_add, pow_mul, hgp, one_pow, one_mul]
    apply hpow_inj _ _ (Nat.mod_lt _ (by have := hp.two_le; omega))
      (Nat.mod_lt _ (by have := hp.two_le; omega))
    rw [hmod_pow, hmod_pow, heq]
  have hpow_mod4 : ∀ k1 k2 : ℕ, g ^ k1 = g ^ k2 → k1 % 4 = k2 % 4 := by
    intro k1 k2 heq
    have hm := hpow_mod k1 k2 heq
    have h4 : 4 ∣ p - 1 := by omega
    rw [← Nat.mod_mod_of_dvd k1 h4, ← Nat.mod_mod_of_dvd k2 h4, hm]
  let idx (x : ZMod p) : ℕ :=
    if hx : x = 0 then 0 else Classical.choose (hlog (Units.mk0 x hx))
  have hidx_lt : ∀ {x : ZMod p}, x ≠ 0 → idx x < p - 1 := by
    intro x hx; simp only [idx, dif_neg hx]; exact (Classical.choose_spec (hlog (Units.mk0 x hx))).1
  have hidx_spec : ∀ {x : ZMod p} (hx : x ≠ 0), g ^ idx x = Units.mk0 x hx := by
    intro x hx; simp only [idx, dif_neg hx]; exact (Classical.choose_spec (hlog (Units.mk0 x hx))).2
  let χ₄ (x : ZMod p) : ℤ × ℤ := if x = 0 then (0, 0) else powI (idx x)
  let χ₂ (x : ZMod p) : ℤ := if x = 0 then 0 else if idx x % 2 = 0 then 1 else -1
  have hχ₄_one : χ₄ 1 = (1, 0) := by
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hmod : idx 1 % 4 = 0 := hpow_mod4 (idx 1) 0 (by rw [hidx_spec h10, pow_zero]; ext; rfl)
    simp only [χ₄, if_neg h10, powI, hmod]
  have hχ₂_one : χ₂ 1 = 1 := by
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hmod : idx 1 % 4 = 0 := hpow_mod4 (idx 1) 0 (by rw [hidx_spec h10, pow_zero]; ext; rfl)
    have hmod2 : idx 1 % 2 = 0 := by omega
    simp only [χ₂, if_neg h10, hmod2, ↓reduceIte]
  have hχ₄_g : χ₄ (g : ZMod p) = (0, 1) := by
    have hg0 : (g : ZMod p) ≠ 0 := g.ne_zero
    have hmod : idx (g : ZMod p) % 4 = 1 :=
      hpow_mod4 _ 1 (by rw [hidx_spec hg0, pow_one]; ext; rfl)
    simp only [χ₄, if_neg hg0, powI, hmod]
  have hχ₂_g : χ₂ (g : ZMod p) = -1 := by
    have hg0 : (g : ZMod p) ≠ 0 := g.ne_zero
    have hmod : idx (g : ZMod p) % 4 = 1 :=
      hpow_mod4 _ 1 (by rw [hidx_spec hg0, pow_one]; ext; rfl)
    have hmod2 : idx (g : ZMod p) % 2 = 1 := by omega
    simp only [χ₂, if_neg hg0, hmod2]; decide
  refine ⟨χ₄, χ₂, g, if_pos rfl, if_pos rfl, hχ₄_one, hχ₂_one, hχ₄_g, hχ₂_g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp [χ₄, ziMul]
    · by_cases hy : y = 0
      · subst hy; simp [χ₄, ziMul]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        have hmod := hpow_mod4 (idx (x * y)) (idx x + idx y)
          (by rw [pow_add, hidx_spec hxy, hidx_spec hx, hidx_spec hy]; ext; rfl)
        simp only [χ₄, if_neg hxy, if_neg hx, if_neg hy]
        rw [← powI_add]; dsimp [powI]; rw [hmod]
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp [χ₂]
    · by_cases hy : y = 0
      · subst hy; simp [χ₂]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        have hmod4 := hpow_mod4 (idx (x * y)) (idx x + idx y)
          (by rw [pow_add, hidx_spec hxy, hidx_spec hx, hidx_spec hy]; ext; rfl)
        have hmod2 : idx (x * y) % 2 = (idx x + idx y) % 2 := by omega
        simp only [χ₂, if_neg hxy, if_neg hx, if_neg hy, hmod2]
        have hx2 : idx x % 2 = 0 ∨ idx x % 2 = 1 := by omega
        have hy2 : idx y % 2 = 0 ∨ idx y % 2 = 1 := by omega
        rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp [Nat.add_mod, h1, h2]
  · intro x hx
    simp only [χ₄, if_neg hx]; exact powI_mul_conj (idx x)
  · intro x hx
    simp only [χ₂, if_neg hx]; split_ifs <;> decide
  · intro x
    by_cases hx : x = 0
    · subst hx; simp [χ₄, χ₂, ziScale, ziConj]
    · simp only [χ₄, χ₂, if_neg hx]
      have hk : idx x % 4 < 4 := Nat.mod_lt _ (by decide)
      have hk2 : idx x % 2 = (idx x % 4) % 2 := by omega
      dsimp [powI, ziScale, ziConj]; rw [hk2]
      generalize idx x % 4 = r at hk ⊢
      interval_cases r <;> decide
  · -- Fourth-power counting identity
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 4)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hconst : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 4 = y), F (x ^ 4) =
        ((Finset.univ.filter (fun x : ZMod p => x ^ 4 = y)).card : ℤ) * F y := by
      calc ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 4 = y), F (x ^ 4)
          = ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 4 = y), F y :=
              Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        _ = ((Finset.univ.filter (fun x : ZMod p => x ^ 4 = y)).card : ℤ) * F y := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; congr 1
    by_cases hy : y = 0
    · subst hy
      have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 4 = 0) = {0} := by
        ext x; simp [pow_eq_zero_iff (by decide : 4 ≠ 0)]
      rw [hfilt, Finset.card_singleton]; simp [χ₂, χ₄]
    · by_cases h4 : idx y % 4 = 0
      · have hwt : 1 + χ₂ y + 2 * (χ₄ y).1 = 4 := by
          have h2 : idx y % 2 = 0 := by omega
          simp only [χ₂, χ₄, if_neg hy, h2, ↓reduceIte, powI, h4]; norm_num
        rw [hwt]
        let q : ℕ := (p - 1) / 4
        let k0 : ℕ := idx y / 4
        have hq4 : 4 * q = p - 1 := by omega
        have hk4 : 4 * k0 = idx y := by omega
        have hk0_lt : k0 < q := by have := hidx_lt hy; omega
        let roots : Finset (ZMod p) :=
          (Finset.range 4).image (fun j => ((g ^ (k0 + j * q) : (ZMod p)ˣ) : ZMod p))
        have hroots_card : roots.card = 4 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range 4
          · intro j1 hj1 j2 hj2 heq
            rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
            have heq' : g ^ (k0 + j1 * q) = g ^ (k0 + j2 * q) := Units.ext heq
            have hlt1 : k0 + j1 * q < p - 1 := by nlinarith
            have hlt2 : k0 + j2 * q < p - 1 := by nlinarith
            have hkeq := hpow_inj _ _ hlt1 hlt2 heq'
            have hqpos : 0 < q := by omega
            nlinarith
        have hfilt_eq : Finset.univ.filter (fun x : ZMod p => x ^ 4 = y) = roots := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, roots, Finset.mem_image,
            Finset.mem_range]
          constructor
          · intro hx4
            have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx4; exact hy hx4.symm
            have hmod_eq : (4 * idx x) % (p - 1) = idx y % (p - 1) := by
              apply hpow_mod
              rw [hidx_spec hy, mul_comm 4, pow_mul, hidx_spec hx0]
              ext; simpa using hx4
            have hylt : idx y < p - 1 := hidx_lt hy
            have hxlt : idx x < p - 1 := hidx_lt hx0
            rw [Nat.mod_eq_of_lt hylt] at hmod_eq
            let j : ℕ := idx x / q
            have hj4 : j < 4 := Nat.div_lt_of_lt_mul (by linarith)
            have hdivx : idx x = j * q + idx x % q := by
              dsimp only [j]; rw [mul_comm]; exact (Nat.div_add_mod (idx x) q).symm
            have hmod_q : idx x % q = k0 := by
              have h4x : 4 * idx x = j * (p - 1) + 4 * (idx x % q) := by
                conv_lhs => rw [hdivx]
                rw [← hq4]; ring
              have hrem : 4 * (idx x % q) < p - 1 := by
                have := Nat.mod_lt (idx x) (by omega : 0 < q); omega
              have hmod_calc : (4 * idx x) % (p - 1) = 4 * (idx x % q) := by
                rw [h4x, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
              omega
            refine ⟨j, hj4, ?_⟩
            have hidx_eq : k0 + j * q = idx x := by
              conv_rhs => rw [hdivx]
              rw [hmod_q]; ring
            rw [hidx_eq, hidx_spec hx0]; rfl
          · rintro ⟨j, _, rfl⟩
            have hpow : (g ^ (k0 + j * q)) ^ 4 = g ^ idx y := by
              rw [← pow_mul, ← hk4]
              have hexp : (k0 + j * q) * 4 = 4 * k0 + (p - 1) * j := by nlinarith
              rw [hexp, pow_add, pow_mul g (p - 1) j, hgp, one_pow, mul_one]
            have hval := congrArg Units.val hpow
            rw [hidx_spec hy] at hval
            simpa using hval
        rw [hfilt_eq, hroots_card]; norm_num
      · have hwt : 1 + χ₂ y + 2 * (χ₄ y).1 = 0 := by
          have hk : idx y % 4 < 4 := Nat.mod_lt _ (by decide)
          have hk2 : idx y % 2 = (idx y % 4) % 2 := by omega
          simp only [χ₂, χ₄, if_neg hy, hk2, powI]
          generalize idx y % 4 = r at hk h4 ⊢
          interval_cases r <;> simp_all
        rw [hwt]
        have hempty : Finset.univ.filter (fun x : ZMod p => x ^ 4 = y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hx4
          have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx4; exact hy hx4.symm
          have hmod := hpow_mod4 (idx y) (4 * idx x)
            (by rw [hidx_spec hy, mul_comm 4, pow_mul, hidx_spec hx0]; ext; simpa using hx4.symm)
          have : (4 * idx x) % 4 = 0 := by omega
          omega
        rw [hempty, Finset.card_empty]; norm_num

private lemma quad_char_shift_sum {p : ℕ} [Fact p.Prime] (χ₂ : ZMod p → ℤ)
    (hχ₂_zero : χ₂ 0 = 0) (hχ₂_one : χ₂ 1 = 1)
    (hχ₂_mul : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y)
    (hχ₂_sq : ∀ x, x ≠ 0 → χ₂ x * χ₂ x = 1)
    (hsum_χ₂ : ∑ x : ZMod p, χ₂ x = 0)
    (c0 : ZMod p) (hc0 : c0 ≠ 0) :
    ∑ v : ZMod p, χ₂ (v + c0) * χ₂ v = -1 := by
  have h0 : ∑ v : ZMod p, χ₂ (v + c0) * χ₂ v =
      ∑ v ∈ Finset.univ.erase (0 : ZMod p), χ₂ (1 + c0 * v⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    rw [hχ₂_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have heq : v + c0 = v * (1 + c0 * v⁻¹) := by field_simp [hv0]
    rw [heq, hχ₂_mul, mul_comm (χ₂ v), mul_assoc, hχ₂_sq v hv0, mul_one]
  rw [h0]
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun v => if v = 0 then 1 else 1 + c0 * v⁻¹
      invFun := fun z => if z = 1 then 0 else c0 * (z - 1)⁻¹
      left_inv := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · have hne1 : 1 + c0 * v⁻¹ ≠ 1 := by
            intro h
            have : c0 * v⁻¹ = 0 := by linear_combination h
            rcases mul_eq_zero.mp this with h1 | h2
            · exact hc0 h1
            · exact inv_ne_zero hv h2
          simp only [if_neg hv, if_neg hne1]
          field_simp [hv, hc0]
          ring
      right_inv := fun z => by
        by_cases hz : z = 1
        · simp [hz]
        · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
          have hne0 : c0 * (z - 1)⁻¹ ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hz1)
          simp only [if_neg hz, if_neg hne0]
          field_simp [hc0, hz1]
          ring }
  have hsum_e : ∑ v : ZMod p, χ₂ (e v) = ∑ z : ZMod p, χ₂ z :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hsum_e
  have he0 : e 0 = 1 := by simp [e]
  rw [he0, hχ₂_one, hsum_χ₂] at hsum_e
  have hmatch : ∑ v ∈ Finset.univ.erase (0 : ZMod p), χ₂ (1 + c0 * v⁻¹) =
      ∑ v ∈ Finset.univ.erase (0 : ZMod p), χ₂ (e v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    simp [e, hv0]
  rw [hmatch]; linarith

private lemma jacobi_norm_eq_prime {p : ℕ} [Fact p.Prime]
    (χ₄ : ZMod p → ℤ × ℤ) (χ₂ : ZMod p → ℤ)
    (hχ₄_zero : χ₄ 0 = (0, 0)) (hχ₂_zero : χ₂ 0 = 0)
    (hχ₄_one : χ₄ 1 = (1, 0)) (hχ₂_one : χ₂ 1 = 1)
    (hχ₄_mul : ∀ x y, χ₄ (x * y) = ziMul (χ₄ x) (χ₄ y))
    (hχ₂_mul : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y)
    (hχ₄_conj : ∀ x, x ≠ 0 → ziMul (χ₄ x) (ziConj (χ₄ x)) = (1, 0))
    (hχ₂_sq : ∀ x, x ≠ 0 → χ₂ x * χ₂ x = 1)
    (hχ₄_scale : ∀ x, ziScale (χ₂ x) (χ₄ x) = ziConj (χ₄ x))
    (hsum_χ₂ : ∑ x : ZMod p, χ₂ x = 0)
    (hsum_χ₄_1 : ∑ x : ZMod p, (χ₄ x).1 = 0) :
    (∑ t : ZMod p, (χ₄ t).1 * χ₂ (1 + t)) ^ 2 +
    (∑ t : ZMod p, (χ₄ t).2 * χ₂ (1 + t)) ^ 2 = (p : ℤ) := by
  have hp : Nat.Prime p := Fact.out
  let J1 : ℤ := ∑ t : ZMod p, (χ₄ t).1 * χ₂ (1 + t)
  let J2 : ℤ := ∑ t : ZMod p, (χ₄ t).2 * χ₂ (1 + t)
  change J1 ^ 2 + J2 ^ 2 = (p : ℤ)
  have hprod : J1 ^ 2 + J2 ^ 2 =
      ∑ u : ZMod p, ∑ t : ZMod p,
        (ziMul (χ₄ t) (ziConj (χ₄ u))).1 * (χ₂ (1 + t) * χ₂ (1 + u)) := by
    have h1 : J1 ^ 2 = ∑ u : ZMod p, ∑ t : ZMod p,
        ((χ₄ t).1 * (χ₄ u).1) * (χ₂ (1 + t) * χ₂ (1 + u)) := by
      rw [sq, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    have h2 : J2 ^ 2 = ∑ u : ZMod p, ∑ t : ZMod p,
        ((χ₄ t).2 * (χ₄ u).2) * (χ₂ (1 + t) * χ₂ (1 + u)) := by
      rw [sq, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => by dsimp [ziMul, ziConj]; ring)
  rw [hprod]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hu0_zero : ∑ t : ZMod p, (ziMul (χ₄ t) (ziConj (χ₄ 0))).1 * (χ₂ (1 + t) * χ₂ (1 + 0)) = 0 := by
    simp [hχ₄_zero, ziMul, ziConj]
  rw [hu0_zero, zero_add]
  have hsubst : ∀ u ∈ Finset.univ.erase (0 : ZMod p),
      ∑ t : ZMod p, (ziMul (χ₄ t) (ziConj (χ₄ u))).1 * (χ₂ (1 + t) * χ₂ (1 + u)) =
      ∑ s : ZMod p, (χ₄ s).1 * (χ₂ (1 + u * s) * χ₂ (1 + u)) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu0)
      (fun s => (ziMul (χ₄ (u * s)) (ziConj (χ₄ u))).1 * (χ₂ (1 + u * s) * χ₂ (1 + u)))
      (fun t => (ziMul (χ₄ t) (ziConj (χ₄ u))).1 * (χ₂ (1 + t) * χ₂ (1 + u)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hsimp : ziMul (χ₄ (u * s)) (ziConj (χ₄ u)) = χ₄ s := by
      rw [hχ₄_mul, ziMul_comm (χ₄ u), ziMul_assoc, hχ₄_conj u hu0]
      ext <;> dsimp [ziMul] <;> ring
    rw [hsimp]
  rw [Finset.sum_congr rfl hsubst, Finset.sum_comm]
  have hfactor : ∑ s : ZMod p, ∑ u ∈ Finset.univ.erase (0 : ZMod p),
      (χ₄ s).1 * (χ₂ (1 + u * s) * χ₂ (1 + u)) =
      ∑ s : ZMod p, (χ₄ s).1 * ∑ u ∈ Finset.univ.erase (0 : ZMod p),
        (χ₂ (1 + u * s) * χ₂ (1 + u)) :=
    Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)
  rw [hfactor, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
  have hs1 : (χ₄ 1).1 * ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ₂ (1 + u * 1) * χ₂ (1 + u)) =
      (p : ℤ) - 2 := by
    rw [hχ₄_one, one_mul]
    have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hmem : (-1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hm1 : χ₂ (1 + -1 * 1) * χ₂ (1 + -1) = 0 := by simp [hχ₂_zero]
    rw [hm1, zero_add]
    have hone : ∀ u ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1 : ZMod p),
        χ₂ (1 + u * 1) * χ₂ (1 + u) = 1 := by
      intro u hu
      have hu1 : u ≠ -1 := (Finset.mem_erase.mp hu).1
      have h1u : (1 : ZMod p) + u ≠ 0 := fun h => hu1 (eq_neg_of_add_eq_zero_right h)
      simpa [mul_one] using hχ₂_sq (1 + u) h1u
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card p]
    have hp2 : 2 ≤ p := hp.two_le
    omega
  rw [hs1]
  have hother : ∑ s ∈ Finset.univ.erase (1 : ZMod p),
      (χ₄ s).1 * ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ₂ (1 + u * s) * χ₂ (1 + u)) =
      ∑ s ∈ Finset.univ.erase (1 : ZMod p), (-(χ₄ s).1 - (χ₄ s).1 * χ₂ s) := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    by_cases hs0 : s = 0
    · subst hs0; simp [hχ₄_zero]
    · have hs1' : s ≠ 1 := (Finset.mem_erase.mp hs).1
      have hfull : 1 + ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ₂ (1 + u * s) * χ₂ (1 + u)) =
          - χ₂ s := by
        have hadd0 : 1 + ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ₂ (1 + u * s) * χ₂ (1 + u)) =
            ∑ u : ZMod p, χ₂ (1 + u * s) * χ₂ (1 + u) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          simp [hχ₂_one]
        rw [hadd0]
        have hfact : ∑ u : ZMod p, χ₂ (1 + u * s) * χ₂ (1 + u) =
            χ₂ s * ∑ u : ZMod p, χ₂ (u + s⁻¹) * χ₂ (u + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have heq : 1 + u * s = s * (u + s⁻¹) := by field_simp [hs0]; ring
          rw [heq, hχ₂_mul, add_comm (1 : ZMod p) u, mul_assoc]
        rw [hfact]
        have hshift : ∑ u : ZMod p, χ₂ (u + s⁻¹) * χ₂ (u + 1) =
            ∑ v : ZMod p, χ₂ (v + (s⁻¹ - 1)) * χ₂ v := by
          rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod p))
            (fun u => χ₂ (u + s⁻¹) * χ₂ (u + 1))
            (fun v => χ₂ (v + (s⁻¹ - 1)) * χ₂ v)
            (fun u => by congr 1; congr 1; change u + s⁻¹ = (u + 1) + (s⁻¹ - 1); ring)]
        rw [hshift]
        have hc0 : s⁻¹ - 1 ≠ 0 := by
          intro h
          have h1 : s⁻¹ = 1 := sub_eq_zero.mp h
          exact hs1' (by rw [← inv_inv s, h1, inv_one])
        rw [quad_char_shift_sum χ₂ hχ₂_zero hχ₂_one hχ₂_mul hχ₂_sq hsum_χ₂ (s⁻¹ - 1) hc0]
        ring
      have hinner : ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ₂ (1 + u * s) * χ₂ (1 + u)) =
          -1 - χ₂ s := by linarith
      rw [hinner]; ring
  rw [hother]
  have hsum_er1 : ∑ s ∈ Finset.univ.erase (1 : ZMod p), (χ₄ s).1 = -1 := by
    have h := hsum_χ₄_1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), hχ₄_one] at h
    linarith
  have hsum_er2 : ∑ s ∈ Finset.univ.erase (1 : ZMod p), (χ₄ s).1 * χ₂ s = -1 := by
    have h : ∑ s : ZMod p, (χ₄ s).1 * χ₂ s = 0 := by
      have hsame : ∑ s : ZMod p, (χ₄ s).1 * χ₂ s = ∑ s : ZMod p, (χ₄ s).1 := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hsc := congrArg Prod.fst (hχ₄_scale s)
        dsimp [ziScale, ziConj] at hsc; linarith
      rw [hsame, hsum_χ₄_1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), hχ₄_one, hχ₂_one] at h
    linarith
  have hsplit_er : ∑ s ∈ Finset.univ.erase (1 : ZMod p), (-(χ₄ s).1 - (χ₄ s).1 * χ₂ s) =
      -(∑ s ∈ Finset.univ.erase (1 : ZMod p), (χ₄ s).1) -
      ∑ s ∈ Finset.univ.erase (1 : ZMod p), (χ₄ s).1 * χ₂ s := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsplit_er, hsum_er1, hsum_er2]; ring

private lemma exists_quartic_non_pos_sq_mod_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (a : ZMod p) (ha : a ≠ 0) :
    ∃ u : ZMod p, u ^ 4 + a = 0 ∨ ¬ IsSquare (u ^ 4 + a) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨χ₄, χ₂, g, hχ₄_zero, hχ₂_zero, hχ₄_one, hχ₂_one, hχ₄_g, hχ₂_g,
    hχ₄_mul, hχ₂_mul, hχ₄_conj, hχ₂_sq, hχ₄_scale, hfourth_sum⟩ := exists_quartic_char hp4
  have hg_ne0 : (g : ZMod p) ≠ 0 := g.ne_zero
  have hsum_χ₂ : ∑ x : ZMod p, χ₂ x = 0 := by
    have hbij : ∑ x : ZMod p, χ₂ ((g : ZMod p) * x) = ∑ x : ZMod p, χ₂ x :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) hg_ne0) _ _ (fun _ => rfl)
    have hmul_sum : ∑ x : ZMod p, χ₂ ((g : ZMod p) * x) = - ∑ x : ZMod p, χ₂ x := by
      calc ∑ x : ZMod p, χ₂ ((g : ZMod p) * x)
          = ∑ x : ZMod p, χ₂ (g : ZMod p) * χ₂ x :=
              Finset.sum_congr rfl (fun x _ => hχ₂_mul _ _)
        _ = χ₂ (g : ZMod p) * ∑ x : ZMod p, χ₂ x := (Finset.mul_sum _ _ _).symm
        _ = - ∑ x : ZMod p, χ₂ x := by rw [hχ₂_g]; ring
    linarith
  have hsum_χ₄_1 : ∑ x : ZMod p, (χ₄ x).1 = 0 := by
    have h1 : ∑ x : ZMod p, (χ₄ ((g : ZMod p) * x)).1 = ∑ x : ZMod p, (χ₄ x).1 :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) hg_ne0) _ _ (fun _ => rfl)
    have h2 : ∑ x : ZMod p, (χ₄ ((g : ZMod p) * x)).2 = ∑ x : ZMod p, (χ₄ x).2 :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) hg_ne0) _ _ (fun _ => rfl)
    have h1' : ∑ x : ZMod p, (χ₄ ((g : ZMod p) * x)).1 = - ∑ x : ZMod p, (χ₄ x).2 := by
      calc ∑ x : ZMod p, (χ₄ ((g : ZMod p) * x)).1
          = ∑ x : ZMod p, -(χ₄ x).2 := Finset.sum_congr rfl (fun x _ => by
              rw [hχ₄_mul, hχ₄_g]; dsimp [ziMul]; ring)
        _ = - ∑ x : ZMod p, (χ₄ x).2 := by rw [Finset.sum_neg_distrib]
    have h2' : ∑ x : ZMod p, (χ₄ ((g : ZMod p) * x)).2 = ∑ x : ZMod p, (χ₄ x).1 :=
      Finset.sum_congr rfl (fun x _ => by rw [hχ₄_mul, hχ₄_g]; dsimp [ziMul]; ring)
    linarith
  let J1 : ℤ := ∑ t : ZMod p, (χ₄ t).1 * χ₂ (1 + t)
  let J2 : ℤ := ∑ t : ZMod p, (χ₄ t).2 * χ₂ (1 + t)
  have hJ_norm : J1 ^ 2 + J2 ^ 2 = (p : ℤ) :=
    jacobi_norm_eq_prime χ₄ χ₂ hχ₄_zero hχ₂_zero hχ₄_one hχ₂_one
      hχ₄_mul hχ₂_mul hχ₄_conj hχ₂_sq hχ₄_scale hsum_χ₂ hsum_χ₄_1
  let W : ℤ × ℤ := ziScale (χ₂ a) (χ₄ a)
  have hSeval : ∑ x : ZMod p, χ₂ (x ^ 4 + a) = -1 + 2 * (ziMul W (J1, J2)).1 := by
    rw [hfourth_sum (fun y => χ₂ (y + a))]
    have hsplit : ∑ y : ZMod p, (1 + χ₂ y + 2 * (χ₄ y).1) * χ₂ (y + a) =
        (∑ y : ZMod p, χ₂ (y + a)) +
        (∑ y : ZMod p, χ₂ y * χ₂ (y + a)) +
        2 * (∑ y : ZMod p, (χ₄ y).1 * χ₂ (y + a)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hsplit]
    have hterm1 : ∑ y : ZMod p, χ₂ (y + a) = 0 := by
      rw [Fintype.sum_equiv (Equiv.addRight a) (fun y => χ₂ (y + a)) χ₂ (fun _ => rfl), hsum_χ₂]
    have hterm2 : ∑ y : ZMod p, χ₂ y * χ₂ (y + a) = -1 := by
      have : ∑ y : ZMod p, χ₂ y * χ₂ (y + a) = ∑ y : ZMod p, χ₂ (y + a) * χ₂ y :=
        Finset.sum_congr rfl (fun y _ => mul_comm _ _)
      rw [this, quad_char_shift_sum χ₂ hχ₂_zero hχ₂_one hχ₂_mul hχ₂_sq hsum_χ₂ a ha]
    have hterm3 : ∑ y : ZMod p, (χ₄ y).1 * χ₂ (y + a) = (ziMul W (J1, J2)).1 := by
      rw [← Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
        (fun t => (χ₄ (a * t)).1 * χ₂ (a * t + a))
        (fun y => (χ₄ y).1 * χ₂ (y + a))
        (fun _ => rfl)]
      have hstep : ∀ t : ZMod p, (χ₄ (a * t)).1 * χ₂ (a * t + a) =
          W.1 * ((χ₄ t).1 * χ₂ (1 + t)) - W.2 * ((χ₄ t).2 * χ₂ (1 + t)) := by
        intro t
        have ha_add : a * t + a = a * (1 + t) := by ring
        rw [ha_add, hχ₄_mul, hχ₂_mul]
        dsimp [W, ziScale, ziMul]; ring
      rw [Finset.sum_congr rfl (fun t _ => hstep t), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [ziMul, J1, J2]
    rw [hterm1, hterm2, hterm3]; ring
  have hMle : (ziMul W (J1, J2)).1 ^ 2 ≤ (p : ℤ) := by
    have hW_norm : W.1 ^ 2 + W.2 ^ 2 = 1 := by
      have h1 : W = ziConj (χ₄ a) := hχ₄_scale a
      rw [h1]
      have h2 := congrArg Prod.fst (hχ₄_conj a ha)
      dsimp [ziMul, ziConj] at h2 ⊢; linarith
    have hid : (ziMul W (J1, J2)).1 ^ 2 + (ziMul W (J1, J2)).2 ^ 2 =
        (W.1 ^ 2 + W.2 ^ 2) * (J1 ^ 2 + J2 ^ 2) := by dsimp [ziMul]; ring
    rw [hW_norm, hJ_norm, one_mul] at hid
    nlinarith [sq_nonneg (ziMul W (J1, J2)).2]
  by_contra hall
  push Not at hall
  have hsum_eq_p : ∑ x : ZMod p, χ₂ (x ^ 4 + a) = (p : ℤ) := by
    have hone : ∀ x : ZMod p, χ₂ (x ^ 4 + a) = 1 := by
      intro x
      obtain ⟨hne, r, hr⟩ := hall x
      have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hne hr
      rw [hr, hχ₂_mul, hχ₂_sq r hr0]
    rw [Finset.sum_congr rfl (fun x _ => hone x), Finset.sum_const, Finset.card_univ,
      ZMod.card p, nsmul_eq_mul, mul_one]
  rw [hsum_eq_p] at hSeval
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  nlinarith

/-! ### Part 5: Local Solubility of `b w^2 = b^2 u^4 + 4 d^2 v^4` at Every Prime -/

private lemma local_soluble_of_div {d b c : ℕ} (hd : d = b * c) (hb0 : 0 < b) (_hc0 : 0 < c)
    (hsqfree : Squarefree d)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ d → p % 8 = 1)
    (hbc_sq : ∀ p : ℕ, Nat.Prime p → p ∣ c → IsSquare (b : ZMod p))
    (hcb_sq : ∀ p : ℕ, Nat.Prime p → p ∣ b → IsSquare (c : ZMod p)) :
    IsInTwoIsogenySelmer d (b : ℤ) := by
  refine ⟨by exact_mod_cast hb0, ?_⟩
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  have hfact_eq : ∀ u v w : ℤ,
      (b : ℤ) * w ^ 2 - (b : ℤ) ^ 2 * u ^ 4 - 4 * (d : ℤ) ^ 2 * v ^ 4 =
      (b : ℤ) * (w ^ 2 - (b : ℤ) * u ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * v ^ 4) := by
    intro u v w; rw [hd]; push_cast; ring
  by_cases hp2 : p = 2
  · subst hp2
    have hb_mod8 : b % 8 = 1 := by
      suffices ∀ n : ℕ, 0 < n → (∀ q : ℕ, Nat.Prime q → q ∣ n → q % 8 = 1) → n % 8 = 1 by
        exact this b hb0 (fun q hq hqb => hprimes q hq (hd ▸ dvd_mul_of_dvd_left hqb c))
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn hq
        by_cases hn1 : n = 1
        · subst hn1; rfl
        · let q := n.minFac
          have hq_prime : Nat.Prime q := Nat.minFac_prime hn1
          obtain ⟨m, hm⟩ := Nat.minFac_dvd n
          have hm_pos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp at hm; omega
            · exact hpos
          have hm_lt : m < n := by have := hq_prime.two_le; nlinarith
          have hm_mod : m % 8 = 1 := ih m hm_lt hm_pos (fun r hr hrm =>
            hq r hr (hm ▸ dvd_mul_of_dvd_right hrm q))
          have hq_mod : q % 8 = 1 := hq q hq_prime (hm ▸ dvd_mul_right q m)
          rw [hm, Nat.mul_mod, hq_mod, hm_mod]
    obtain ⟨w, hw⟩ := hensel_sq_two (b := (b : ℤ)) (by omega) k
    refine ⟨1, 0, w, by omega, ?_⟩
    rw [hfact_eq]
    have : w ^ 2 - (b : ℤ) * 1 ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 0 ^ 4 = w ^ 2 - (b : ℤ) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hw (b : ℤ)
  · by_cases hpc : p ∣ c
    · have hpb : ¬ p ∣ b := by
        intro h
        exact hp.not_isUnit (hsqfree p (hd ▸ mul_dvd_mul h hpc))
      obtain ⟨r, hr⟩ := hbc_sq p hp hpc
      have hr0 : r ≠ 0 := by
        intro h0; subst h0; simp at hr
        exact hpb ((ZMod.natCast_eq_zero_iff b p).mp hr)
      have hroot : ∃ w0 : ℤ, ¬((p : ℤ) ∣ w0) ∧ (p : ℤ) ∣ (w0 ^ 2 - (b : ℤ)) := by
        refine ⟨(r.val : ℤ), ?_, ?_⟩
        · intro hdvd
          have h0 : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
          push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact hr0 h0
        · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          push_cast; rw [ZMod.natCast_zmod_val, hr]; ring
      obtain ⟨w, hw⟩ := hensel_sq_odd hp hp2 hroot k
      refine ⟨1, 0, w, fun ⟨h1, _⟩ => hp.not_dvd_one (Int.ofNat_dvd.mp h1), ?_⟩
      rw [hfact_eq]
      have : w ^ 2 - (b : ℤ) * 1 ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 0 ^ 4 = w ^ 2 - (b : ℤ) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hw (b : ℤ)
    · by_cases hpb : p ∣ b
      · have hp8 : p % 8 = 1 := hprimes p hp (hd ▸ dvd_mul_of_dvd_left hpb c)
        obtain ⟨r, hr⟩ := hcb_sq p hp hpb
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; simp at hr
          exact hpc ((ZMod.natCast_eq_zero_iff c p).mp hr)
        have hneg1_sq : IsSquare (-1 : ZMod p) := by
          have hleg : legendreSym p (-1) = 1 := by
            rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four (by omega)]
          have hne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
          simpa using (legendreSym.eq_one_iff p hne0).mp hleg
        obtain ⟨s, hs⟩ := hneg1_sq
        let u0z : ZMod p := (1 + s) * r
        have hs1_ne0 : (1 : ZMod p) + s ≠ 0 := by
          intro h
          have hs_eq : s = -1 := eq_neg_of_add_eq_zero_right h
          rw [hs_eq] at hs
          have h20 : (2 : ZMod p) = 0 := by
            calc (2 : ZMod p) = 1 - (-1) := by ring
              _ = 1 - (-1 * -1) := by rw [← hs]
              _ = 0 := by ring
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
          have := Nat.le_of_dvd (by decide) this
          have := hp.two_le; omega
        have hu0_ne0 : u0z ≠ 0 := mul_ne_zero hs1_ne0 hr0
        have hu0_root : u0z ^ 4 + 4 * (c : ZMod p) ^ 2 = 0 := by
          dsimp [u0z]
          have hs2 : s ^ 2 = -1 := by rw [sq]; exact hs.symm
          have hr2 : r ^ 2 = (c : ZMod p) := by rw [sq]; exact hr.symm
          calc ((1 + s) * r) ^ 4 + 4 * (c : ZMod p) ^ 2
              = ((1 + 2 * s + s ^ 2) ^ 2) * (r ^ 2) ^ 2 + 4 * (c : ZMod p) ^ 2 := by ring
            _ = ((1 + 2 * s + (-1)) ^ 2) * (c : ZMod p) ^ 2 + 4 * (c : ZMod p) ^ 2 := by
                rw [hs2, hr2]
            _ = (4 * s ^ 2 + 4) * (c : ZMod p) ^ 2 := by ring
            _ = (4 * (-1) + 4) * (c : ZMod p) ^ 2 := by rw [hs2]
            _ = 0 := by ring
        have hroot : ∃ u0 : ℤ, ¬((p : ℤ) ∣ u0) ∧ (p : ℤ) ∣ (1 * u0 ^ 4 + 4 * (c : ℤ) ^ 2) := by
          refine ⟨(u0z.val : ℤ), ?_, ?_⟩
          · intro hdvd
            have h0 : ((u0z.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact hu0_ne0 h0
          · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
            push_cast; rw [ZMod.natCast_zmod_val, one_mul]; exact hu0_root
        obtain ⟨u, hu_ndvd, hu_dvd⟩ := hensel_fourth_coeff hp hp2 (A := 1) (B := 4 * (c : ℤ) ^ 2)
          (fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)) hroot k
        refine ⟨u, 1, 0, fun ⟨h1, _⟩ => hu_ndvd h1, ?_⟩
        rw [hfact_eq]
        have : (b : ℤ) * (0 ^ 2 - (b : ℤ) * u ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 1 ^ 4) =
            -((b : ℤ) ^ 2) * (1 * u ^ 4 + 4 * (c : ℤ) ^ 2) := by ring
        rw [this]; exact dvd_mul_of_dvd_right hu_dvd _
      · have hbZ : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
        have hcZ : (c : ZMod p) ≠ 0 := fun h0 => hpc ((ZMod.natCast_eq_zero_iff c p).mp h0)
        by_cases hbsq : IsSquare (b : ZMod p)
        · obtain ⟨r, hr⟩ := hbsq
          have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hbZ hr
          have hroot : ∃ w0 : ℤ, ¬((p : ℤ) ∣ w0) ∧ (p : ℤ) ∣ (w0 ^ 2 - (b : ℤ)) := by
            refine ⟨(r.val : ℤ), ?_, ?_⟩
            · intro hdvd
              have h0 : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
              push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact hr0 h0
            · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
              push_cast; rw [ZMod.natCast_zmod_val, hr]; ring
          obtain ⟨w, hw⟩ := hensel_sq_odd hp hp2 hroot k
          refine ⟨1, 0, w, fun ⟨h1, _⟩ => hp.not_dvd_one (Int.ofNat_dvd.mp h1), ?_⟩
          rw [hfact_eq]
          have : w ^ 2 - (b : ℤ) * 1 ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 0 ^ 4 = w ^ 2 - (b : ℤ) := by ring
          rw [this]; exact dvd_mul_of_dvd_right hw (b : ℤ)
        · have hp_odd : p % 4 = 1 ∨ p % 4 = 3 := by
            rcases hp.eq_two_or_odd with rfl | hodd
            · exact absurd rfl hp2
            · omega
          rcases hp_odd with hp4_1 | hp4_3
          · have haZ : (4 * (c : ZMod p) ^ 2 : ZMod p) ≠ 0 := by
              have h4Z : (4 : ZMod p) ≠ 0 := by
                intro h0
                have h4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
                have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
                have := Nat.le_of_dvd (by decide) h2
                have := hp.two_le; omega
              exact mul_ne_zero h4Z (pow_ne_zero 2 hcZ)
            obtain ⟨uz, huz⟩ := exists_quartic_non_pos_sq_mod_one hp4_1 (4 * (c : ZMod p) ^ 2) haZ
            rcases huz with huz0 | huz_nsq
            · have huz_ne0 : uz ≠ 0 := by
                intro h0; rw [h0] at huz0
                simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at huz0
                exact haZ huz0
              have hroot : ∃ u0 : ℤ, ¬((p : ℤ) ∣ u0) ∧ (p : ℤ) ∣ (1 * u0 ^ 4 + 4 * (c : ℤ) ^ 2) := by
                refine ⟨(uz.val : ℤ), ?_, ?_⟩
                · intro hdvd
                  have h0 : ((uz.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
                  push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact huz_ne0 h0
                · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
                  push_cast; rw [ZMod.natCast_zmod_val, one_mul]; exact huz0
              obtain ⟨u, hu_ndvd, hu_dvd⟩ := hensel_fourth_coeff hp hp2 (A := 1)
                (B := 4 * (c : ℤ) ^ 2) (fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)) hroot k
              refine ⟨u, 1, 0, fun ⟨h1, _⟩ => hu_ndvd h1, ?_⟩
              rw [hfact_eq]
              have : (b : ℤ) * (0 ^ 2 - (b : ℤ) * u ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 1 ^ 4) =
                  -((b : ℤ) ^ 2) * (1 * u ^ 4 + 4 * (c : ℤ) ^ 2) := by ring
              rw [this]; exact dvd_mul_of_dvd_right hu_dvd _
            · let u0 : ℤ := (uz.val : ℤ)
              have hu0_ne0 : (uz ^ 4 + 4 * (c : ZMod p) ^ 2) ≠ 0 := fun h0 =>
                huz_nsq (by rw [h0]; exact ⟨0, by simp⟩)
              have hbZ' : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hbZ
              have hleg_b : legendreSym p (b : ℤ) = -1 := by
                rcases legendreSym.eq_one_or_neg_one (p := p) (a := (b : ℤ)) hbZ' with h1 | hm1
                · exact absurd (by simpa using (legendreSym.eq_one_iff p hbZ').mp h1) hbsq
                · exact hm1
              have hval_cast : ((u0 ^ 4 + 4 * (c : ℤ) ^ 2 : ℤ) : ZMod p) = uz ^ 4 + 4 * (c : ZMod p) ^ 2 := by
                dsimp [u0]; push_cast; rw [ZMod.natCast_zmod_val]
              have hval_ne0 : ((u0 ^ 4 + 4 * (c : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
                rw [hval_cast]; exact hu0_ne0
              have hleg_val : legendreSym p (u0 ^ 4 + 4 * (c : ℤ) ^ 2) = -1 := by
                rcases legendreSym.eq_one_or_neg_one (p := p) (a := u0 ^ 4 + 4 * (c : ℤ) ^ 2) hval_ne0 with h1 | hm1
                · have hsq := (legendreSym.eq_one_iff p hval_ne0).mp h1
                  rw [hval_cast] at hsq; exact absurd hsq huz_nsq
                · exact hm1
              have hleg_prod : legendreSym p ((b : ℤ) * (u0 ^ 4 + 4 * (c : ℤ) ^ 2)) = 1 := by
                rw [legendreSym.mul, hleg_b, hleg_val]; norm_num
              have hprod_ne0 : (((b : ℤ) * (u0 ^ 4 + 4 * (c : ℤ) ^ 2) : ℤ) : ZMod p) ≠ 0 := by
                rw [Int.cast_mul]; exact mul_ne_zero hbZ' hval_ne0
              obtain ⟨wz, hwz⟩ := (legendreSym.eq_one_iff p hprod_ne0).mp hleg_prod
              have hwz0 : wz ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hwz; exact hprod_ne0 hwz
              have hroot : ∃ w0 : ℤ, ¬((p : ℤ) ∣ w0) ∧
                  (p : ℤ) ∣ (w0 ^ 2 - (b : ℤ) * (u0 ^ 4 + 4 * (c : ℤ) ^ 2)) := by
                refine ⟨(wz.val : ℤ), ?_, ?_⟩
                · intro hdvd
                  have h0 : ((wz.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
                  push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact hwz0 h0
                · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
                  push_cast; rw [ZMod.natCast_zmod_val]
                  have hcast_eq : (((b : ℤ) * (u0 ^ 4 + 4 * (c : ℤ) ^ 2) : ℤ) : ZMod p) =
                      (b : ZMod p) * ((u0 : ZMod p) ^ 4 + 4 * (c : ZMod p) ^ 2) := by push_cast; rfl
                  rw [hcast_eq] at hwz
                  linear_combination hwz.symm
              obtain ⟨w, hw⟩ := hensel_sq_odd hp hp2 hroot k
              refine ⟨u0, 1, w, fun ⟨_, h2⟩ => hp.not_dvd_one (Int.ofNat_dvd.mp h2), ?_⟩
              rw [hfact_eq]
              have : w ^ 2 - (b : ℤ) * u0 ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * 1 ^ 4 =
                  w ^ 2 - (b : ℤ) * (u0 ^ 4 + 4 * (c : ℤ) ^ 2) := by ring
              rw [this]; exact dvd_mul_of_dvd_right hw (b : ℤ)
          · obtain ⟨uz, wz, huw⟩ := exists_sol_mod_three hp4_3 (b : ZMod p) (c : ZMod p) hbZ
            let u0 : ℤ := (uz.val : ℤ)
            let w0 : ℤ := (wz.val : ℤ)
            have hA_ndvd : ¬((p : ℤ) ∣ (4 * (b : ℤ) * (c : ℤ) ^ 2)) := by
              intro h
              have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
              rcases hpZ.dvd_or_dvd h with h4b | hc2
              · rcases hpZ.dvd_or_dvd h4b with h4 | hb'
                · have h4n : p ∣ 4 := Int.ofNat_dvd.mp h4
                  have h2n : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4n)
                  have := Nat.le_of_dvd (by decide) h2n
                  have := hp.two_le; omega
                · exact hpb (Int.ofNat_dvd.mp hb')
              · exact hpc (Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hc2))
            have hroot : ∃ v0 : ℤ, ¬((p : ℤ) ∣ v0) ∧
                (p : ℤ) ∣ ((4 * (b : ℤ) * (c : ℤ) ^ 2) * v0 ^ 4 + ((b : ℤ) * u0 ^ 4 - w0 ^ 2)) := by
              refine ⟨1, fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h), ?_⟩
              apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
              dsimp only [u0, w0]
              push_cast
              simp only [ZMod.natCast_zmod_val]
              linear_combination huw.symm
            obtain ⟨v, hv_ndvd, hv_dvd⟩ := hensel_fourth_coeff hp hp2 hA_ndvd hroot k
            refine ⟨u0, v, w0, fun ⟨_, h2⟩ => hv_ndvd h2, ?_⟩
            rw [hfact_eq]
            have : (b : ℤ) * (w0 ^ 2 - (b : ℤ) * u0 ^ 4 - 4 * (b : ℤ) * (c : ℤ) ^ 2 * v ^ 4) =
                -(b : ℤ) * ((4 * (b : ℤ) * (c : ℤ) ^ 2) * v ^ 4 + ((b : ℤ) * u0 ^ 4 - w0 ^ 2)) := by ring
            rw [this]; exact dvd_mul_of_dvd_right hv_dvd _

/-! ### Part 6: Subset Products of Primes and Assembly of `OMA.solution` -/

private lemma prod_primes_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have hs_sf : Squarefree (∏ p ∈ s, p) := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime : Nat.Prime p := hP p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hd => hne ((hp_prime.dvd_iff_eq ha_prime.ne_one).mp hd).symm)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, hs_sf⟩

private lemma prod_primes_pos (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < ∏ p ∈ P, p :=
  Finset.prod_pos (fun p hp => (hP p hp).pos)

private lemma prime_dvd_prod_primes_iff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {q : ℕ} (hq : Nat.Prime q) : q ∣ ∏ p ∈ P, p ↔ q ∈ P := by
  constructor
  · intro hdvd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    have heq : q = p := ((hP p hp).dvd_iff_eq hq.ne_one).mp hqp |>.symm
    exact heq ▸ hp
  · intro hmem
    exact Finset.dvd_prod_of_mem _ hmem

private lemma prod_primes_distinct_mod_sq {P A B : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hA : A ⊆ P) (hB : B ⊆ P) (hne : A ≠ B) :
    DistinctModSquares (∏ p ∈ A, (p : ℤ)) (∏ p ∈ B, (p : ℤ)) := by
  intro ⟨m, hm⟩
  have hsym_ne : symmDiff A B ≠ ∅ := fun h0 => hne (symmDiff_eq_bot.mp h0)
  obtain ⟨q, hq_sym⟩ := Finset.nonempty_iff_ne_empty.mpr hsym_ne
  have hqP : q ∈ P := by
    rcases Finset.mem_symmDiff.mp hq_sym with ⟨hqA, _⟩ | ⟨hqB, _⟩
    · exact hA hqA
    · exact hB hqB
  have hq : Nat.Prime q := hP q hqP
  have hcast : ((∏ p ∈ A, p : ℕ) * (∏ p ∈ B, p : ℕ) : ℕ) = m.natAbs ^ 2 := by
    have h1 : ((∏ p ∈ A, p : ℕ) : ℤ) * ((∏ p ∈ B, p : ℕ) : ℤ) = (m.natAbs : ℤ) ^ 2 := by
      simpa [Nat.cast_prod, Int.natAbs_sq] using hm
    exact_mod_cast h1
  have hq_dvd_prod : q ∣ (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
    rcases Finset.mem_symmDiff.mp hq_sym with ⟨hqA, _⟩ | ⟨hqB, _⟩
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hqA) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqB) _
  have hq_dvd_m : q ∣ m.natAbs := hq.dvd_of_dvd_pow (hcast ▸ hq_dvd_prod)
  have hq2_dvd : q * q ∣ (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
    rw [hcast, sq]; exact mul_dvd_mul hq_dvd_m hq_dvd_m
  rcases Finset.mem_symmDiff.mp hq_sym with ⟨hqA, hqB⟩ | ⟨hqB, hqA⟩
  · have hndvdB : ¬ q ∣ ∏ p ∈ B, p :=
      mt (prime_dvd_prod_primes_iff (fun p hp => hP p (hB hp)) hq).mp hqB
    have hcopB : Nat.Coprime (q * q) (∏ p ∈ B, p) :=
      (hq.coprime_iff_not_dvd.mpr hndvdB).mul_left (hq.coprime_iff_not_dvd.mpr hndvdB)
    have hq2A : q * q ∣ ∏ p ∈ A, p := hcopB.dvd_of_dvd_mul_right hq2_dvd
    exact hq.not_isUnit (prod_primes_squarefree A (fun p hp => hP p (hA hp)) q hq2A)
  · have hndvdA : ¬ q ∣ ∏ p ∈ A, p :=
      mt (prime_dvd_prod_primes_iff (fun p hp => hP p (hA hp)) hq).mp hqA
    have hcopA : Nat.Coprime (q * q) (∏ p ∈ A, p) :=
      (hq.coprime_iff_not_dvd.mpr hndvdA).mul_left (hq.coprime_iff_not_dvd.mpr hndvdA)
    have hq2B : q * q ∣ ∏ p ∈ B, p := hcopA.dvd_of_dvd_mul_left hq2_dvd
    exact hq.not_isUnit (prod_primes_squarefree B (fun p hp => hP p (hB hp)) q hq2B)

private lemma prod_primes_inj {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, (p : ℤ)) (P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB heq
  by_contra hne
  have hA' : A ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hA)
  have hB' : B ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hB)
  dsimp only at heq
  exact prod_primes_distinct_mod_sq hP hA' hB' hne ⟨∏ p ∈ A, (p : ℤ), by rw [heq, sq]⟩

private lemma prod_symmDiff_mul (A B : Finset ℕ) :
    (∏ p ∈ A, (p : ℤ)) * (∏ p ∈ B, (p : ℤ)) =
    (∏ p ∈ symmDiff A B, (p : ℤ)) * (∏ p ∈ A ∩ B, (p : ℤ)) ^ 2 := by
  classical
  have hA : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB : B = (B \ A) ∪ (A ∩ B) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hdisjA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hdisjB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hdisjS : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have h1 : ∏ p ∈ A, (p : ℤ) = (∏ p ∈ A \ B, (p : ℤ)) * (∏ p ∈ A ∩ B, (p : ℤ)) := by
    conv_lhs => rw [hA]
    exact Finset.prod_union hdisjA
  have h2 : ∏ p ∈ B, (p : ℤ) = (∏ p ∈ B \ A, (p : ℤ)) * (∏ p ∈ A ∩ B, (p : ℤ)) := by
    conv_lhs => rw [hB]
    exact Finset.prod_union hdisjB
  rw [h1, h2, hsym, Finset.prod_union hdisjS]
  ring

private lemma card_even_powerset {P : Finset ℕ} (hP : P.Nonempty) :
    2 * (P.powerset.filter (fun A => Even A.card)).card = 2 ^ P.card := by
  classical
  obtain ⟨x, hx⟩ := hP
  let E := P.powerset.filter (fun A => Even A.card)
  let O := P.powerset.filter (fun A => ¬ Even A.card)
  have hsum : E.card + O.card = P.powerset.card := by
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2 h1
    have hunion : E ∪ O = P.powerset := by
      ext A; simp only [E, O, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let toggle : Finset ℕ → Finset ℕ := fun A => if x ∈ A then A.erase x else insert x A
  have hcard_eq : E.card = O.card := by
    refine Finset.card_bij (fun A _ => toggle A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAP, hAeven⟩ := Finset.mem_filter.mp hA
      have hAsub : A ⊆ P := Finset.mem_powerset.mp hAP
      rw [Finset.mem_filter, Finset.mem_powerset]
      by_cases hxA : x ∈ A
      · simp only [toggle, if_pos hxA]
        refine ⟨Finset.Subset.trans (Finset.erase_subset x A) hAsub, ?_⟩
        rw [Finset.card_erase_of_mem hxA]
        obtain ⟨k, hk⟩ := hAeven
        have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨x, hxA⟩
        intro ⟨m, hm⟩; omega
      · simp only [toggle, if_neg hxA]
        refine ⟨Finset.insert_subset hx hAsub, ?_⟩
        rw [Finset.card_insert_of_notMem hxA]
        obtain ⟨k, hk⟩ := hAeven
        intro ⟨m, hm⟩; omega
    · intro A1 _ A2 _ heq
      by_cases h1 : x ∈ A1 <;> by_cases h2 : x ∈ A2
      · simp only [toggle, if_pos h1, if_pos h2] at heq
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · simp only [toggle, if_pos h1, if_neg h2] at heq
        have hx_in : x ∈ insert x A2 := Finset.mem_insert_self x A2
        rw [← heq] at hx_in
        exact absurd hx_in (Finset.notMem_erase x A1)
      · simp only [toggle, if_neg h1, if_pos h2] at heq
        have hx_in : x ∈ insert x A1 := Finset.mem_insert_self x A1
        rw [heq] at hx_in
        exact absurd hx_in (Finset.notMem_erase x A2)
      · simp only [toggle, if_neg h1, if_neg h2] at heq
        have := congrArg (fun s => s.erase x) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro B hB
      obtain ⟨hBP, hBodd⟩ := Finset.mem_filter.mp hB
      have hBsub : B ⊆ P := Finset.mem_powerset.mp hBP
      refine ⟨toggle B, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        by_cases hxB : x ∈ B
        · simp only [toggle, if_pos hxB]
          refine ⟨Finset.Subset.trans (Finset.erase_subset x B) hBsub, ?_⟩
          rw [Finset.card_erase_of_mem hxB]
          have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨x, hxB⟩
          have hmod : B.card % 2 = 1 := by
            by_contra h; apply hBodd; exact ⟨B.card / 2, by omega⟩
          exact ⟨(B.card - 1) / 2, by omega⟩
        · simp only [toggle, if_neg hxB]
          refine ⟨Finset.insert_subset hx hBsub, ?_⟩
          rw [Finset.card_insert_of_notMem hxB]
          have hmod : B.card % 2 = 1 := by
            by_contra h; apply hBodd; exact ⟨B.card / 2, by omega⟩
          exact ⟨(B.card + 1) / 2, by omega⟩
      · by_cases hxB : x ∈ B
        · simp only [toggle, if_pos hxB, if_neg (Finset.notMem_erase x B), Finset.insert_erase hxB]
        · simp only [toggle, if_neg hxB, if_pos (Finset.mem_insert_self x B), Finset.erase_insert hxB]
  rw [Finset.card_powerset] at hsum
  dsimp only [E] at hsum hcard_eq
  omega

private lemma isSquare_prod_of_all_sq {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (hsq : ∀ q ∈ A, IsSquare (q : ZMod p)) :
    IsSquare ((∏ q ∈ A, q : ℕ) : ZMod p) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    exact (hsq a (Finset.mem_insert_self a s)).mul (ih (fun q hq => hsq q (Finset.mem_insert_of_mem hq)))

private lemma isSquare_prod_of_even_nsq {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (heven : Even A.card)
    (hnsq : ∀ q ∈ A, legendreSym p (q : ℤ) = -1) :
    IsSquare ((∏ q ∈ A, q : ℕ) : ZMod p) := by
  have hprod_ne0 : ((∏ q ∈ A, q : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod, Finset.prod_ne_zero_iff]
    intro q hq h0
    have hleg := hnsq q hq
    have h0' : ((q : ℤ) : ZMod p) = 0 := by simpa using h0
    have hleg0 : legendreSym p (q : ℤ) = 0 := (legendreSym.eq_zero_iff p (q : ℤ)).mpr h0'
    omega
  have hleg_prod : legendreSym p ((∏ q ∈ A, q : ℕ) : ℤ) = 1 := by
    have hmul : ∀ S : Finset ℕ, (∀ q ∈ S, legendreSym p (q : ℤ) = -1) →
        legendreSym p ((∏ q ∈ S, q : ℕ) : ℤ) = (-1 : ℤ) ^ S.card := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.cast_mul, legendreSym.mul,
          hs a (Finset.mem_insert_self a s),
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)),
          Finset.card_insert_of_notMem ha, pow_succ']
    rw [hmul A hnsq, heven.neg_one_pow]
  simpa using (legendreSym.eq_one_iff p (by simpa using hprod_ne0)).mp hleg_prod

end OMA_mo_431773_Proof

open OMA_mo_431773_Proof

theorem OMA.solution : type_of% @OMA.S_mo_431773.main := by
  classical
  intro N
  let a : ℕ := N
  let b : ℕ := 2 * (N + 1)
  obtain ⟨U, hUcard, hU⟩ := exists_primes_mod_eight (2 ^ (a + b))
  let R : ℕ → ℕ → Prop := fun x y =>
    if hx : Nat.Prime x ∧ x % 4 = 1 then
      if hy : Nat.Prime y ∧ y % 4 = 1 then
        letI : Fact x.Prime := ⟨hx.1⟩
        letI : Fact y.Prime := ⟨hy.1⟩
        legendreSym y (x : ℤ) = 1
      else False
    else False
  have hR_sym : ∀ x y, R x y → R y x := by
    intro x y hxy
    dsimp only [R] at hxy ⊢
    by_cases hx : Nat.Prime x ∧ x % 4 = 1
    · by_cases hy : Nat.Prime y ∧ y % 4 = 1
      · rw [dif_pos hx, dif_pos hy] at hxy
        rw [dif_pos hy, dif_pos hx]
        by_cases heq : x = y
        · subst heq; exact hxy
        · have : Fact x.Prime := ⟨hx.1⟩
          have : Fact y.Prime := ⟨hy.1⟩
          have hx2 : x ≠ 2 := by omega
          have hy2 : y ≠ 2 := by omega
          have hqr := legendreSym.quadratic_reciprocity (p := x) (q := y) hx2 hy2 heq
          have hxe : Even (x / 2) := ⟨x / 4, by omega⟩
          have heven : Even (x / 2 * (y / 2)) := hxe.mul_right (y / 2)
          rw [heven.neg_one_pow, hxy, one_mul] at hqr
          exact hqr
      · rw [dif_pos hx, dif_neg hy] at hxy; exact False.elim hxy
    · rw [dif_neg hx] at hxy; exact False.elim hxy
  have hram := ramsey_two_color R hR_sym (a + b) a b rfl U (by omega)
  rcases hram with ⟨P, hPU, hPcard, hPR⟩ | ⟨P, hPU, hPcard, hPR⟩
  · -- Branch 1: P has size N, all pairs (p, q) have legendreSym q p = 1.
    have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hU p (hPU hp)).1
    have hPmod8 : ∀ p ∈ P, p % 8 = 1 := fun p hp => (hU p (hPU hp)).2
    let d : ℕ := ∏ p ∈ P, p
    let f : Finset ℕ → ℤ := fun A => ∏ p ∈ A, (p : ℤ)
    let S : Finset ℤ := P.powerset.image f
    refine ⟨d, prod_primes_squarefree P hPprime, prod_primes_pos P hPprime, S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (prod_primes_inj hPprime), Finset.card_powerset, hPcard]
    · intro x hx
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp hx
      have hAsub : A ⊆ P := Finset.mem_powerset.mp hAP
      let B : Finset ℕ := P \ A
      have hBsub : B ⊆ P := Finset.sdiff_subset
      have hd_eq : d = (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
        dsimp [d, B]
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAsub]
      have hcast_f : f A = ((∏ p ∈ A, p : ℕ) : ℤ) := by dsimp [f]; push_cast; rfl
      rw [hcast_f]
      refine local_soluble_of_div hd_eq
        (prod_primes_pos A (fun p hp => hPprime p (hAsub hp)))
        (prod_primes_pos B (fun p hp => hPprime p (hBsub hp)))
        (prod_primes_squarefree P hPprime)
        (fun q hq hqd => hPmod8 q ((prime_dvd_prod_primes_iff hPprime hq).mp hqd))
        ?_ ?_
      · intro q hq hqB
        have : Fact q.Prime := ⟨hq⟩
        have hq_in_B : q ∈ B := (prime_dvd_prod_primes_iff (fun p hp => hPprime p (hBsub hp)) hq).mp hqB
        have hqP : q ∈ P := hBsub hq_in_B
        have hq_notA : q ∉ A := (Finset.mem_sdiff.mp hq_in_B).2
        refine isSquare_prod_of_all_sq A (fun r hrA => ?_)
        have hrP : r ∈ P := hAsub hrA
        have hrq : r ≠ q := fun h => hq_notA (h ▸ hrA)
        have hRrq : R r q := hPR r hrP q hqP hrq
        have hr4 : r % 4 = 1 := by have := hPmod8 r hrP; omega
        have hq4 : q % 4 = 1 := by have := hPmod8 q hqP; omega
        have hleg : legendreSym q (r : ℤ) = 1 := by
          dsimp only [R] at hRrq
          rw [dif_pos ⟨hPprime r hrP, hr4⟩, dif_pos ⟨hq, hq4⟩] at hRrq
          exact hRrq
        have hr_ne0 : ((r : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp (by simpa using h0)
          exact hrq (((hPprime r hrP).dvd_iff_eq hq.ne_one).mp hdvd)
        simpa using (legendreSym.eq_one_iff q hr_ne0).mp hleg
      · intro q hq hqA
        have : Fact q.Prime := ⟨hq⟩
        have hq_in_A : q ∈ A := (prime_dvd_prod_primes_iff (fun p hp => hPprime p (hAsub hp)) hq).mp hqA
        have hqP : q ∈ P := hAsub hq_in_A
        refine isSquare_prod_of_all_sq B (fun r hrB => ?_)
        have hrP : r ∈ P := hBsub hrB
        have hrq : r ≠ q := fun h => (Finset.mem_sdiff.mp hrB).2 (h ▸ hq_in_A)
        have hRrq : R r q := hPR r hrP q hqP hrq
        have hr4 : r % 4 = 1 := by have := hPmod8 r hrP; omega
        have hq4 : q % 4 = 1 := by have := hPmod8 q hqP; omega
        have hleg : legendreSym q (r : ℤ) = 1 := by
          dsimp only [R] at hRrq
          rw [dif_pos ⟨hPprime r hrP, hr4⟩, dif_pos ⟨hq, hq4⟩] at hRrq
          exact hRrq
        have hr_ne0 : ((r : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp (by simpa using h0)
          exact hrq (((hPprime r hrP).dvd_iff_eq hq.ne_one).mp hdvd)
        simpa using (legendreSym.eq_one_iff q hr_ne0).mp hleg
    · intro x hx y hy hxy
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hy
      have hAB : A ≠ B := fun h => hxy (congrArg f h)
      exact prod_primes_distinct_mod_sq hPprime (Finset.mem_powerset.mp hAP)
        (Finset.mem_powerset.mp hBP) hAB
    · intro x hx y hy
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hy
      have hAsub : A ⊆ P := Finset.mem_powerset.mp hAP
      have hBsub : B ⊆ P := Finset.mem_powerset.mp hBP
      have hsym_sub : symmDiff A B ⊆ P := by
        intro q hq
        rcases Finset.mem_symmDiff.mp hq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hAsub h1
        · exact hBsub h2
      refine ⟨f (symmDiff A B), Finset.mem_image.mpr ⟨symmDiff A B, Finset.mem_powerset.mpr hsym_sub, rfl⟩,
        ∏ p ∈ A ∩ B, (p : ℤ), ?_, prod_symmDiff_mul A B⟩
      have hpos : (0 : ℤ) < ∏ p ∈ A ∩ B, (p : ℤ) :=
        Finset.prod_pos (fun p hp => by
          exact_mod_cast (hPprime p (hAsub (Finset.mem_of_mem_inter_left hp))).pos)
      omega
  · -- Branch 2: P has size 2 * (N + 1), all pairs (p, q) have legendreSym q p = -1.
    have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hU p (hPU hp)).1
    have hPmod8 : ∀ p ∈ P, p % 8 = 1 := fun p hp => (hU p (hPU hp)).2
    let d : ℕ := ∏ p ∈ P, p
    let f : Finset ℕ → ℤ := fun A => ∏ p ∈ A, (p : ℤ)
    let E : Finset (Finset ℕ) := P.powerset.filter (fun A => Even A.card)
    let S : Finset ℤ := E.image f
    have hEsub : (E : Set (Finset ℕ)) ⊆ (P.powerset : Set (Finset ℕ)) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    refine ⟨d, prod_primes_squarefree P hPprime, prod_primes_pos P hPprime, S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn ((prod_primes_inj hPprime).mono hEsub)]
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      have h2E := card_even_powerset hPne
      rw [hPcard] at h2E
      have hpow : 2 ^ b = 2 * 2 ^ (2 * N + 1) := by
        dsimp only [b]
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow] at h2E
      have hle : 2 ^ N ≤ 2 ^ (2 * N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [E]
      omega
    · intro x hx
      obtain ⟨A, hAE, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hAP, hAeven⟩ := Finset.mem_filter.mp hAE
      have hAsub : A ⊆ P := Finset.mem_powerset.mp hAP
      let B : Finset ℕ := P \ A
      have hBsub : B ⊆ P := Finset.sdiff_subset
      have hBeven : Even B.card := by
        have hBcard : B.card = P.card - A.card := by
          dsimp only [B]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub]
        have hAle : A.card ≤ P.card := Finset.card_le_card hAsub
        obtain ⟨k, hk⟩ := hAeven
        exact ⟨N + 1 - k, by omega⟩
      have hd_eq : d = (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
        dsimp [d, B]
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAsub]
      have hcast_f : f A = ((∏ p ∈ A, p : ℕ) : ℤ) := by dsimp [f]; push_cast; rfl
      rw [hcast_f]
      refine local_soluble_of_div hd_eq
        (prod_primes_pos A (fun p hp => hPprime p (hAsub hp)))
        (prod_primes_pos B (fun p hp => hPprime p (hBsub hp)))
        (prod_primes_squarefree P hPprime)
        (fun q hq hqd => hPmod8 q ((prime_dvd_prod_primes_iff hPprime hq).mp hqd))
        ?_ ?_
      · intro q hq hqB
        have : Fact q.Prime := ⟨hq⟩
        have hq_in_B : q ∈ B := (prime_dvd_prod_primes_iff (fun p hp => hPprime p (hBsub hp)) hq).mp hqB
        have hqP : q ∈ P := hBsub hq_in_B
        have hq_notA : q ∉ A := (Finset.mem_sdiff.mp hq_in_B).2
        refine isSquare_prod_of_even_nsq A hAeven (fun r hrA => ?_)
        have hrP : r ∈ P := hAsub hrA
        have hrq : r ≠ q := fun h => hq_notA (h ▸ hrA)
        have hnotR : ¬ R r q := hPR r hrP q hqP hrq
        have hr4 : r % 4 = 1 := by have := hPmod8 r hrP; omega
        have hq4 : q % 4 = 1 := by have := hPmod8 q hqP; omega
        have hleg_ne1 : legendreSym q (r : ℤ) ≠ 1 := by
          intro h1
          apply hnotR
          dsimp only [R]
          rw [dif_pos ⟨hPprime r hrP, hr4⟩, dif_pos ⟨hq, hq4⟩]
          exact h1
        have hr_ne0 : ((r : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp (by simpa using h0)
          exact hrq (((hPprime r hrP).dvd_iff_eq hq.ne_one).mp hdvd)
        rcases legendreSym.eq_one_or_neg_one (p := q) (a := (r : ℤ)) hr_ne0 with h1 | hm1
        · exact absurd h1 hleg_ne1
        · exact hm1
      · intro q hq hqA
        have : Fact q.Prime := ⟨hq⟩
        have hq_in_A : q ∈ A := (prime_dvd_prod_primes_iff (fun p hp => hPprime p (hAsub hp)) hq).mp hqA
        have hqP : q ∈ P := hAsub hq_in_A
        refine isSquare_prod_of_even_nsq B hBeven (fun r hrB => ?_)
        have hrP : r ∈ P := hBsub hrB
        have hrq : r ≠ q := fun h => (Finset.mem_sdiff.mp hrB).2 (h ▸ hq_in_A)
        have hnotR : ¬ R r q := hPR r hrP q hqP hrq
        have hr4 : r % 4 = 1 := by have := hPmod8 r hrP; omega
        have hq4 : q % 4 = 1 := by have := hPmod8 q hqP; omega
        have hleg_ne1 : legendreSym q (r : ℤ) ≠ 1 := by
          intro h1
          apply hnotR
          dsimp only [R]
          rw [dif_pos ⟨hPprime r hrP, hr4⟩, dif_pos ⟨hq, hq4⟩]
          exact h1
        have hr_ne0 : ((r : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp (by simpa using h0)
          exact hrq (((hPprime r hrP).dvd_iff_eq hq.ne_one).mp hdvd)
        rcases legendreSym.eq_one_or_neg_one (p := q) (a := (r : ℤ)) hr_ne0 with h1 | hm1
        · exact absurd h1 hleg_ne1
        · exact hm1
    · intro x hx y hy hxy
      obtain ⟨A, hAE, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hy
      have hAB : A ≠ B := fun h => hxy (congrArg f h)
      exact prod_primes_distinct_mod_sq hPprime
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hAE).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hBE).1) hAB
    · intro x hx y hy
      obtain ⟨A, hAE, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hAP, hAeven⟩ := Finset.mem_filter.mp hAE
      obtain ⟨hBP, hBeven⟩ := Finset.mem_filter.mp hBE
      have hAsub : A ⊆ P := Finset.mem_powerset.mp hAP
      have hBsub : B ⊆ P := Finset.mem_powerset.mp hBP
      have hsym_sub : symmDiff A B ⊆ P := by
        intro q hq
        rcases Finset.mem_symmDiff.mp hq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hAsub h1
        · exact hBsub h2
      have hsym_even : Even (symmDiff A B).card := by
        have hdisj : Disjoint (A \ B) (B \ A) := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact (Finset.mem_sdiff.mp hq1).2 (Finset.mem_sdiff.mp hq2).1
        have hcard : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
          rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
        have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
        have h2 : (B \ A).card + (A ∩ B).card = B.card := by
          rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
        obtain ⟨k1, hk1⟩ := hAeven
        obtain ⟨k2, hk2⟩ := hBeven
        exact ⟨k1 + k2 - (A ∩ B).card, by omega⟩
      refine ⟨f (symmDiff A B), Finset.mem_image.mpr ⟨symmDiff A B,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsym_sub, hsym_even⟩, rfl⟩,
        ∏ p ∈ A ∩ B, (p : ℤ), ?_, prod_symmDiff_mul A B⟩
      have hpos : (0 : ℤ) < ∏ p ∈ A ∩ B, (p : ℤ) :=
        Finset.prod_pos (fun p hp => by
          exact_mod_cast (hPprime p (hAsub (Finset.mem_of_mem_inter_left hp))).pos)
      omega

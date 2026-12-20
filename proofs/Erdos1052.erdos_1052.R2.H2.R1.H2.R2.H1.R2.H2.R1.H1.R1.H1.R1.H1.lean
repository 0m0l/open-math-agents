import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1

-- Port of the merged main proof proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H1.R2.H1.lean
-- (identical hypothesis text); all credit to its author. Only the import and the target namespace changed.

/-
# Injective descent to roots

Every prime q of S (q ≠ 2, 3) occurs once on the right of the balance, so it divides 1 + y for at
most one y ∈ S. Descending from p ∈ S through an odd prime factor q ≠ 3 of p + 1 (which lies in S
and is smaller) reaches a root t with 3 ∣ t + 1 or t + 1 a power of 2. The edge relation is right
unique, so two divisors of r + 1 with the same root lie on one chain, and the smaller one divides
both r + 1 and the next element of the chain: impossible.
-/

theorem OMA.W1215b.sqDvdProd (P : Finset ℕ) (f : ℕ → ℕ) (q p r : ℕ) (hp : p ∈ P) (hr : r ∈ P)
    (hpr : p ≠ r) (hqp : q ∣ f p) (hqr : q ∣ f r) : q * q ∣ ∏ x ∈ P, f x := by
  rw [← Finset.mul_prod_erase P f hp,
    ← Finset.mul_prod_erase (P.erase p) f (Finset.mem_erase.mpr ⟨hpr.symm, hr⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul hqp hqr) _

theorem OMA.W1215b.cop (a e q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    Nat.Coprime q (2 * (2 ^ a * 3 ^ e)) := by
  have c2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  have c3 : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).mpr h3
  exact Nat.Coprime.mul_right c2 (Nat.Coprime.mul_right (c2.pow_right a) (c3.pow_right e))

theorem OMA.W1215b.ne23 (a e q : ℕ) (ha : 0 < a) (he : 0 < e) (hq : ¬ q ∣ 2 ^ a * 3 ^ e) :
    q ≠ 2 ∧ q ≠ 3 := by
  constructor
  · rintro rfl; exact hq (Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') _)
  · rintro rfl; exact hq (Dvd.dvd.mul_left (dvd_pow_self 3 he.ne') _)

theorem OMA.W1215b.uniq (a e u : ℕ) (S : Finset ℕ) (ha : 0 < a) (he : 0 < e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ e)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * 3 ^ e)) * ∏ p ∈ S, p)
    {q y z : ℕ} (hq : q ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z)
    (h1 : q ∣ y + 1) (h2 : q ∣ z + 1) : False := by
  obtain ⟨hqp, hqd⟩ := hS q hq
  obtain ⟨hq2, hq3⟩ := OMA.W1215b.ne23 a e q ha he hqd
  have hc := OMA.W1215b.cop a e q hqp hq2 hq3
  have h1' : q * q ∣ ∏ p ∈ S, (1 + p) :=
    OMA.W1215b.sqDvdProd S (fun p => 1 + p) q y z hy hz hyz (by rwa [add_comm]) (by rwa [add_comm])
  have h3 : q * q ∣ (2 * (2 ^ a * 3 ^ e)) * ∏ p ∈ S, p := by
    rw [← hbal]; exact Dvd.dvd.mul_left h1' u
  have h4 : q * q ∣ ∏ p ∈ S, p := (Nat.Coprime.mul_left hc hc).dvd_of_dvd_mul_left h3
  rw [← Finset.mul_prod_erase S (fun x => x) hq] at h4
  have h5 : q ∣ ∏ x ∈ S.erase q, x := (mul_dvd_mul_iff_left hqp.ne_zero).mp h4
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h5
  obtain ⟨hxq, hxS⟩ := Finset.mem_erase.mp hx
  exact hxq ((Nat.prime_dvd_prime_iff_eq hqp (hS x hxS).1).mp hqx).symm

theorem OMA.W1215b.descent (a e u : ℕ) (S : Finset ℕ) (ha : 0 < a) (he : 0 < e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ e)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * 3 ^ e)) * ∏ p ∈ S, p) :
    ∀ p, p ∈ S → ∃ t ∈ S, (3 ∣ t + 1 ∨ ∃ k : ℕ, t + 1 = 2 ^ k) ∧
      Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) t p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp
  by_cases h : 3 ∣ p + 1 ∨ ∃ k : ℕ, p + 1 = 2 ^ k
  · exact ⟨p, hp, h, Relation.ReflTransGen.refl⟩
  push Not at h
  obtain ⟨h3, hk⟩ := h
  have hm1 : ordCompl[2] (p + 1) ≠ 1 := by
    intro h1
    apply hk ((p + 1).factorization 2)
    have := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    rw [h1, mul_one] at this
    exact this.symm
  have hqprime := Nat.minFac_prime hm1
  have hqm : (ordCompl[2] (p + 1)).minFac ∣ ordCompl[2] (p + 1) := Nat.minFac_dvd _
  have hqp1 : (ordCompl[2] (p + 1)).minFac ∣ p + 1 := hqm.trans (Nat.ordCompl_dvd (p + 1) 2)
  have hq2 : (ordCompl[2] (p + 1)).minFac ≠ 2 := by
    intro h2; rw [h2] at hqm
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) hqm
  have hq3 : (ordCompl[2] (p + 1)).minFac ≠ 3 := by
    intro h; rw [h] at hqp1; exact h3 hqp1
  have hqS : (ordCompl[2] (p + 1)).minFac ∈ S := by
    have hqp1' : (ordCompl[2] (p + 1)).minFac ∣ 1 + p :=
      hqp1.trans (dvd_of_eq (Nat.add_comm p 1))
    have h1 : (ordCompl[2] (p + 1)).minFac ∣ (2 * (2 ^ a * 3 ^ e)) * ∏ x ∈ S, x := by
      rw [← hbal]
      exact Dvd.dvd.mul_left (hqp1'.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) u
    have h4 := (OMA.W1215b.cop a e _ hqprime hq2 hq3).dvd_of_dvd_mul_left h1
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_finsetProd_iff hqprime.prime _).mp h4
    rw [(Nat.prime_dvd_prime_iff_eq hqprime (hS x hx).1).mp hqx]; exact hx
  have hqlt : (ordCompl[2] (p + 1)).minFac < p := by
    have hc : Nat.Coprime 2 (ordCompl[2] (p + 1)).minFac :=
      (Nat.coprime_primes Nat.prime_two hqprime).mpr (Ne.symm hq2)
    have hp2 : p ≠ 2 := (OMA.W1215b.ne23 a e p ha he (hS p hp).2).1
    have h2p : 2 ∣ p + 1 := by
      rcases (hS p hp).1.eq_two_or_odd' with h | h
      · exact absurd h hp2
      · exact h.add_one.two_dvd
    have h6 := Nat.le_of_dvd (Nat.succ_pos p) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2p hqp1)
    have : 2 ≤ (ordCompl[2] (p + 1)).minFac := hqprime.two_le
    omega
  obtain ⟨t, htS, ht, hrt⟩ := ih _ hqlt hqS
  exact ⟨t, htS, ht, hrt.tail ⟨hqS, hp, hqlt, hqp1⟩⟩

theorem OMA.W1215b.mono (S : Finset ℕ) {c y : ℕ}
    (h : Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) c y) : c ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih hbc.2.2.1.le

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro a e u S ha he hS hbal r hr
  have hd := OMA.W1215b.descent a e u S ha he hS hbal
  let f : ℕ → ℕ := fun p => if hp : p ∈ S then (hd p hp).choose else 0
  have key : ∀ p (hp : p ∈ S), f p ∈ S ∧ (3 ∣ f p + 1 ∨ ∃ k : ℕ, f p + 1 = 2 ^ k) ∧
      Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) (f p) p := by
    intro p hp
    have := (hd p hp).choose_spec
    simp only [f, dif_pos hp]
    exact this
  have U : Relator.RightUnique (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) := by
    intro x y z hxy hxz
    by_contra hyz
    exact OMA.W1215b.uniq a e u S ha he hS hbal hxy.1 hxy.2.1 hxz.2.1 hyz hxy.2.2.2 hxz.2.2.2
  have chain : ∀ x y, x ∈ S → x ∣ r + 1 → y < r → x ≠ y →
      Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) x y → False := by
    intro x y hx hxr hyr hne h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hxc, hcy⟩
    · exact hne h
    · have hcle := OMA.W1215b.mono S hcy
      exact OMA.W1215b.uniq a e u S ha he hS hbal hx hxc.2.1 hr (by omega) hxc.2.2.2 hxr
  refine ⟨f, ?_⟩
  dsimp only
  constructor
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp1 hp2
    obtain ⟨hp1S, hp1r, hp1d⟩ := hp1
    obtain ⟨hp2S, hp2r, hp2d⟩ := hp2
    by_contra hne
    have k1 := (key p1 hp1S).2.2
    have k2 := (key p2 hp2S).2.2
    rw [heq] at k1
    rcases Relation.ReflTransGen.total_of_right_unique U k1 k2 with h | h
    · exact chain p1 p2 hp1S hp1d hp2r hne h
    · exact chain p2 p1 hp2S hp2d hp1r (Ne.symm hne) h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact key p hp.1

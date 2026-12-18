import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/- References:
Carson1903, modular certificates and elim_twenty in the parent reduction (2026), https://github.com/lefttosolve2/open-math-agents/pull/84247
Mathlib, lucas_primality, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html#lucas_primality
-/

/-! The six residue classes excluded by the H3 hypothesis. -/

namespace OMA.Erdos1052SixClasses

private lemma foldl_pow_mod (p b : ℕ) (bits : List ℕ) (acc e : ℕ)
    (hacc : acc = b ^ e % p) :
    bits.foldl (fun x v => (x * x * b ^ v) % p) acc =
      b ^ (bits.foldl (fun n v => 2 * n + v) e) % p := by
  induction bits generalizing acc e with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [hacc]
    calc (b ^ e % p * (b ^ e % p) * b ^ v) % p
        = ((b ^ e % p * (b ^ e % p)) % p * b ^ v) % p := by rw [Nat.mod_mul_mod]
      _ = ((b ^ e * b ^ e) % p * b ^ v) % p := by rw [← Nat.mul_mod]
      _ = (b ^ e * b ^ e * b ^ v) % p := Nat.mod_mul_mod _ _ _
      _ = b ^ (2 * e + v) % p := by rw [← pow_add, ← two_mul, ← pow_add]

private lemma pow_mod_of_bits {p b e r : ℕ} (bits : List ℕ)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e)
    (hr : bits.foldl (fun x v => (x * x * b ^ v) % p) (1 % p) = r) :
    b ^ e % p = r := by
  have h := foldl_pow_mod p b bits (1 % p) 0 (by simp)
  rw [he, hr] at h
  exact h.symm

private lemma dvd_two_pow_add_one {a e0 p : ℕ} (bits : List ℕ)
    (hmod : a % (2 * e0) = e0)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e0)
    (hr : (bits.foldl (fun x v => (x * x * 2 ^ v) % p) (1 % p) + 1) % p = 0) :
    p ∣ 2 ^ a + 1 := by
  have h1 : 1 + 2 ^ e0 ∣ 1 + 2 ^ a :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul hmod
  have h2 : p ∣ 1 + 2 ^ e0 := by
    rw [add_comm, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have hp := pow_mod_of_bits (p := p) (b := 2) (e := e0) bits he rfl
    rw [hp, Nat.add_mod_mod]
    exact hr
  simpa [add_comm] using h2.trans h1

private lemma zmod_pow_eq_of_bits {p a e r : ℕ} (bits : List ℕ)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e)
    (hr : bits.foldl (fun x v => (x * x * a ^ v) % p) (1 % p) = r) :
    ((a : ZMod p) ^ e) = (r : ZMod p) := by
  have h := pow_mod_of_bits (p := p) (b := a) (e := e) bits he hr
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (r : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) h
  rw [ZMod.natCast_mod] at h1
  simpa using h1

private lemma dvd_mem_of_list_prod {hs : List ℕ} (hpr : ∀ q ∈ hs, q.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ hs.prod) : q ∈ hs := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hx : x.Prime := hpr x (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx
      simp [heq]
    · exact List.mem_cons_of_mem x (ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs)

private lemma prime_of_lucas {p g : ℕ} (hp2 : 2 ≤ p) (hs : List ℕ)
    (hprod : p - 1 = hs.prod) (hpr : ∀ q ∈ hs, q.Prime)
    (b1 : List ℕ)
    (hb1e : b1.foldl (fun n v => 2 * n + v) 0 = p - 1)
    (hb1r : b1.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) = 1)
    (hsub : ∀ q ∈ hs, ∃ bs : List ℕ,
      bs.foldl (fun n v => 2 * n + v) 0 = (p - 1) / q ∧
      bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · simpa using zmod_pow_eq_of_bits b1 hb1e hb1r
  · intro q hq hqd
    rw [hprod] at hqd
    have hmem := dvd_mem_of_list_prod hpr hq hqd
    obtain ⟨bs, hbse, hbsr⟩ := hsub q hmem
    intro heq
    apply hbsr
    have hpow := zmod_pow_eq_of_bits (p := p) (a := g) (e := (p - 1) / q) bs hbse rfl
    rw [heq] at hpow
    have hcast : ((bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) : ℕ) : ZMod p) =
        ((1 : ℕ) : ZMod p) := by simpa using hpow.symm
    have hlt : bs.foldl (fun x v => (x * x * g ^ v) % p) (1 % p) < p := by
      rw [← pow_mod_of_bits bs hbse rfl]
      exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod ⊢
    exact hmod

private lemma or_repeat {p q : Prop} : (p ∨ p ∨ q) ↔ (p ∨ q) := by
  tauto

private lemma prime_98939 : Nat.Prime 98939 := by
  refine prime_of_lucas (g := 2) (by decide) [2, 7, 37, 191] (by decide) ?_
    [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0, 1, 1, 0], by decide, by decide⟩

private lemma prime_593633 : Nat.Prime 593633 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 13, 1427] (by decide) ?_
    [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_379649 : Nat.Prime 379649 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 2, 2, 1483] (by decide) ?_
    [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl
    · exact ⟨[1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_47969 : Nat.Prime 47969 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 1499] (by decide) ?_
    [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl
    · exact ⟨[1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_49697 : Nat.Prime 49697 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 1553] (by decide) ?_
    [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl
    · exact ⟨[1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_39710849 : Nat.Prime 39710849 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 2, 199, 1559] (by decide) ?_
    [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨[1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_702017 : Nat.Prime 702017 := by
  refine prime_of_lucas (g := 3) (by decide) [2, 2, 2, 2, 2, 2, 7, 1567] (by decide) ?_
    [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_repeat] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨[1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 1, 1, 0, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hk : ∃ k ∈ ({1427, 1483, 1499, 1553, 1559, 1567} : Finset ℕ),
      padicValNat 2 n % (16 * k) = 8 * k) : False := by
  have h3sq : (3 : ℕ) ^ 2 ∣ n := ((hs 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by decide : (3 : ℕ) ∣ 3 ^ 2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hge2 : 2 ≤ n.factorization r := by omega
    have hsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2
    exact hr3 ((hs r).mp ⟨hrp, hr2, hsq⟩)
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set a := padicValNat 2 n
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  rcases hk with ⟨k, hkmem, hka⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  have ha16 : a % 16 = 8 := by
    rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h257 : 257 ∈ P := F2 257 (by norm_num) (by decide) (by simp)
    (dvd_two_pow_add_one (e0 := 8) [1, 0, 0, 0] ha16 (by decide) (by decide))
  rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed : 593633 ∈ P := F2 593633 prime_593633 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 11416) [1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h98939 : 98939 ∈ P := F1 98939 prime_98939 (by decide) (by simp) 593633 hseed (by decide)
    have h97 : 97 ∈ P := F1 97 (by norm_num) (by decide) (by simp) 98939 h98939 (by decide)
    exact F6 7 (by norm_num) (by decide) (by simp) 97 h97 (by decide)
  · have hseed : 379649 ∈ P := F2 379649 prime_379649 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 11864) [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    exact F6 5 (by norm_num) (by decide) (by simp) 379649 hseed (by decide)
  · have hseed : 47969 ∈ P := F2 47969 prime_47969 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 11992) [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h13 : 13 ∈ P := F1 13 (by norm_num) (by decide) (by simp) 47969 hseed (by decide)
    have h41 : 41 ∈ P := F1 41 (by norm_num) (by decide) (by simp) 47969 hseed (by decide)
    have h := F3 7 (by norm_num) (by decide) (by simp) 13 h13 41 h41 (by decide) (by decide)
    exact (by decide : (13 : ℕ) ≠ 41) h
  · have hseed : 49697 ∈ P := F2 49697 prime_49697 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 12424) [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h43 : 43 ∈ P := F1 43 (by norm_num) (by decide) (by simp) 257 h257 (by decide)
    have h := F3 11 (by norm_num) (by decide) (by simp) 43 h43 49697 hseed (by decide) (by decide)
    exact (by decide : (43 : ℕ) ≠ 49697) h
  · have hseed : 39710849 ∈ P := F2 39710849 prime_39710849 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 12472) [1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    exact F6 5 (by norm_num) (by decide) (by simp) 39710849 hseed (by decide)
  · have hseed : 702017 ∈ P := F2 702017 prime_702017 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 12536) [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] (by omega) (by decide) (by decide))
    have h := F3 43 (by norm_num) (by decide) (by simp) 257 h257 702017 hseed (by decide) (by decide)
    exact (by decide : (257 : ℕ) ≠ 702017) h

end OMA.Erdos1052SixClasses

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs hk
  exact (OMA.Erdos1052SixClasses.exclude hn hs hk).elim

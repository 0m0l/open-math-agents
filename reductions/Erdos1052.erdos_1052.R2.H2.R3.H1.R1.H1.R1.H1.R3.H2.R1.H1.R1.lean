import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1

/-!
Recover the prime set by descending divisibility. In the prime case,
remove the forced vertex `2 ^ a + 1` from the 2-adic sum.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1

private theorem prime_dvd_prod {p : ℕ} (hp : p.Prime)
    (T : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ (∏ q ∈ T, f q) ↔ ∃ q ∈ T, p ∣ f q := by
  induction T using Finset.induction_on with
  | empty =>
    have hn : ¬ p ∣ (1 : ℕ) := by
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
      have hp2 := hp.two_le
      omega
    simp [hn]
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, hp.dvd_mul, ih]
    constructor
    · rintro (hd | ⟨x, hx, hd⟩)
      · exact ⟨q, Finset.mem_insert_self _ _, hd⟩
      · exact ⟨x, Finset.mem_insert_of_mem hx, hd⟩
    · rintro ⟨x, hx, hd⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl hd
      · exact Or.inr ⟨x, hx, hd⟩

private theorem incoming_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p ∣ 1 + q) : p < q := by
  have remainder {x : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) : x % 2 = 1 := by
    have hnd : ¬ (2 : ℕ) ∣ x := by
      intro h
      rcases (Nat.dvd_prime hx).mp h with h | h <;> omega
    have hn : x % 2 ≠ 0 := fun h => hnd ((Nat.dvd_iff_mod_eq_zero).mpr h)
    have hlt := Nat.mod_lt x (by decide : 0 < (2 : ℕ))
    omega
  have hne : 1 + q ≠ p := by
    intro he
    have hp1 := remainder hp hp3
    rw [← he, Nat.add_mod, remainder hq hq3] at hp1
    norm_num at hp1
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra hn
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [Nat.mul_zero] at hk
      omega
    · exact hne (by simpa using hk)
  have hmul := Nat.mul_le_mul_left p hk2
  omega

private theorem outside_source (b u : ℕ) (S : Finset ℕ)
    (hb2 : 2 ∣ b) (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (heq : u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q))
    (p : ℕ) (hp : p.Prime) (hpb : ¬ p ∣ b) :
    (p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q) ↔ p ∈ S := by
  have hn : ¬ p ∣ 2 * b := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hpb (dvd_trans hd hb2)
    · exact hpb hd
  rw [← prime_dvd_prod hp S (fun q => 1 + q), ← hp.dvd_mul, heq,
    hp.dvd_mul, or_iff_right hn, prime_dvd_prod hp S (fun q => q)]
  constructor
  · rintro ⟨q, hq, hd⟩
    rcases (Nat.dvd_prime (hpr q hq).1).mp hd with h | h
    · exact (hp.ne_one h).elim
    · simpa only [h] using hq
  · intro hpS
    exact ⟨p, hpS, dvd_refl p⟩

private theorem scan_eq (b u : ℕ) (S : Finset ℕ)
    (hb2 : 2 ∣ b) (hsub : S ⊆ Finset.Icc 3 u)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (heq : u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q)) :
    Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun n T =>
      let p := u - n
      if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
          (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
        insert p T
      else T) u = S := by
  let step (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
    let p := u - n
    if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
        (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
      insert p T
    else T
  change Nat.rec (motive := fun _ => Finset ℕ) ∅ step u = S
  have inv : ∀ n : ℕ, n ≤ u → ∀ x : ℕ,
      x ∈ Nat.rec (motive := fun _ => Finset ℕ) ∅ step n ↔
        x ∈ S ∧ u - n < x := by
    intro n
    induction n with
    | zero =>
      intro hn x
      constructor
      · intro hx
        change x ∈ (∅ : Finset ℕ) at hx
        simp at hx
      · rintro ⟨hx, hlt⟩
        have hle := (Finset.mem_Icc.mp (hsub hx)).2
        omega
    | succ n ih =>
      intro hn x
      let p := u - n
      let T := Nat.rec (motive := fun _ => Finset ℕ) ∅ step n
      have hcut : u - (n + 1) + 1 = p := by
        dsimp [p]
        omega
      have hT (q : ℕ) : q ∈ T ↔ q ∈ S ∧ p < q :=
        ih (by omega) q
      have ht :
          (3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card)) ↔ p ∈ S := by
        constructor
        · rintro ⟨hp3, hp, hpb, hd⟩
          apply (outside_source b u S hb2 hpr heq p hp hpb).mp
          rcases hd with hd | hd
          · exact Or.inl hd
          · obtain ⟨q, hq⟩ := Finset.card_pos.mp hd
            obtain ⟨hqT, hqd⟩ := Finset.mem_filter.mp hq
            exact Or.inr ⟨q, ((hT q).mp hqT).1, hqd⟩
        · intro hpS
          obtain ⟨hp, hpb⟩ := hpr p hpS
          have hp3 := (Finset.mem_Icc.mp (hsub hpS)).1
          refine ⟨hp3, hp, hpb, ?_⟩
          rcases (outside_source b u S hb2 hpr heq p hp hpb).mpr hpS with
            hd | ⟨q, hq, hd⟩
          · exact Or.inl hd
          · have hq3 := (Finset.mem_Icc.mp (hsub hq)).1
            have hlt := incoming_lt hp (hpr q hq).1 hp3 hq3 hd
            exact Or.inr (Finset.card_pos.mpr
              ⟨q, Finset.mem_filter.mpr ⟨(hT q).mpr ⟨hq, hlt⟩, hd⟩⟩)
      change x ∈ (if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
          (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
        insert p T else T) ↔ x ∈ S ∧ u - (n + 1) < x
      by_cases hpS : p ∈ S
      · rw [if_pos (ht.mpr hpS), Finset.mem_insert, hT]
        constructor
        · rintro (he | ⟨hx, hlt⟩)
          · subst x
            exact ⟨hpS, by omega⟩
          · exact ⟨hx, by omega⟩
        · rintro ⟨hx, hlt⟩
          by_cases he : x = p
          · exact Or.inl he
          · exact Or.inr ⟨hx, by omega⟩
      · rw [if_neg (fun h => hpS (ht.mp h)), hT]
        constructor
        · rintro ⟨hx, hlt⟩
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, hlt⟩
          have hne : x ≠ p := by
            intro he
            exact hpS (he ▸ hx)
          exact ⟨hx, by omega⟩
  apply Finset.ext
  intro x
  rw [inv u (le_refl u) x]
  constructor
  · exact And.left
  · intro hx
    have hx3 := (Finset.mem_Icc.mp (hsub hx)).1
    exact ⟨hx, by omega⟩

private theorem mul_val {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (p : ℕ) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]

private theorem val_zero_of_not_dvd {p n : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (hd : ¬ p ∣ n) : n.factorization p = 0 := by
  have hv : ¬ 1 ≤ n.factorization p :=
    fun h => hd ((hp.dvd_iff_one_le_factorization hn).mpr h)
  omega

private theorem prime_val {q : ℕ} (hq : q.Prime) (p : ℕ) :
    q.factorization p = (if p = q then 1 else 0) := by
  rw [hq.factorization]
  by_cases h : p = q
  · subst p
    simp
  · simp [h]

private theorem two_pow_val (a p : ℕ) :
    (2 ^ a : ℕ).factorization p = (if p = 2 then a else 0) := by
  induction a with
  | zero =>
    by_cases h : p = 2 <;> simp [h]
  | succ n ih =>
    rw [pow_succ, mul_val (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      (by decide : (2 : ℕ) ≠ 0), ih, prime_val Nat.prime_two]
    by_cases h : p = 2 <;> simp [h]

private theorem prod_val (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ T, f q ≠ 0) :
    (∏ q ∈ T, f q) ≠ 0 ∧
      ∀ p : ℕ, (∏ q ∈ T, f q).factorization p = ∑ q ∈ T, (f q).factorization p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hq0 := hf q (Finset.mem_insert_self _ _)
    obtain ⟨hT0, hTv⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert hq]
    refine ⟨mul_ne_zero hq0 hT0, ?_⟩
    intro p
    rw [Finset.sum_insert hq, mul_val hq0 hT0, hTv p]

private theorem sum_indicator (T : Finset ℕ) (p : ℕ) :
    (∑ q ∈ T, (if p = q then 1 else 0 : ℕ)) = (if p ∈ T then 1 else 0) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, ih]
    by_cases hpq : p = q
    · subst p
      simp [hq]
    · simp [Finset.mem_insert, hpq]

private theorem le_two_pow (n : ℕ) : n ≤ (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    omega

private theorem root_weight (a : ℕ) (ha : 2 ≤ a) :
    (1 + (2 ^ a + 1) : ℕ).factorization 2 = 1 := by
  let n : ℕ := a - 2
  have han : a = n + 2 := by
    dsimp [n]
    omega
  let t : ℕ := 2 ^ n * 2 + 1
  have he : 1 + (2 ^ a + 1) = 2 * t := by
    calc
      1 + (2 ^ a + 1) = 1 + (2 ^ (n + 2) + 1) :=
        congrArg (fun k : ℕ => 1 + (2 ^ k + 1)) han
      _ = 2 * t := by
        dsimp [t]
        rw [pow_add]
        ring
  have ht0 : t ≠ 0 := by
    dsimp [t]
    omega
  have htodd : ¬ (2 : ℕ) ∣ t := by
    rintro ⟨k, hk⟩
    dsimp [t] at hk
    omega
  have htv := val_zero_of_not_dvd Nat.prime_two ht0 htodd
  rw [he]
  simp [mul_val (by decide : (2 : ℕ) ≠ 0) ht0, htv, prime_val Nat.prime_two]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let F : Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun n T =>
        let p := u - n
        if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
          insert p T
        else T) u
      let r : ℕ := 2 ^ a + 1
      let w (p : ℕ) : ℕ := u.factorization p + (∑ q ∈ F, (1 + q).factorization p)
      5 ≤ a → a % 4 = 0 → c < a → r.Prime → 3 ≤ (F.erase r).card →
      (∀ p : ℕ, p.Prime → p ∣ c → w p = c.factorization p) →
      (∀ p : ℕ, p ∈ F → w p = 1) →
      u.factorization 2 + (∑ q ∈ F.erase r, (1 + q).factorization 2) = a →
      a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let F : Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun n T =>
        let p := u - n
        if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
          insert p T
        else T) u
      let w (p : ℕ) : ℕ := u.factorization p + (∑ q ∈ F, (1 + q).factorization p)
      5 ≤ a → a % 4 = 0 → ¬ Nat.Prime (2 ^ a + 1) → 4 ≤ F.card →
      (∀ p : ℕ, p.Prime → p ∣ c → w p = c.factorization p) →
      (∀ p : ℕ, p ∈ F → w p = 1) →
      w 2 = a + 1 →
      a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro hPrime hComposite c hc hcPower
  unfold H1 at hPrime
  unfold H2 at hComposite
  obtain ⟨A, hA⟩ := hPrime c hc hcPower
  obtain ⟨B, hB⟩ := hComposite c hc hcPower
  refine ⟨max c (max A B), ?_⟩
  intro a S b u ha _ hcard hsub hpr heq h4
  by_cases hsmall : a ≤ c
  · exact hsmall.trans (le_max_left c (max A B))
  have hlarge : c < a := by omega
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hc2 : ¬ (2 : ℕ) ∣ c := by
    obtain ⟨k, hk⟩ := hc
    rintro ⟨j, hj⟩
    omega
  have hcval := val_zero_of_not_dvd Nat.prime_two hc0 hc2
  have hpow0 : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hb0 : b ≠ 0 := mul_ne_zero hpow0 hc0
  have hcb : c ∣ b := by
    refine ⟨2 ^ a, ?_⟩
    change 2 ^ a * c = c * 2 ^ a
    exact Nat.mul_comm _ _
  have hb2 : 2 ∣ b := by
    have hn : a = (a - 1) + 1 := by omega
    refine ⟨2 ^ (a - 1) * c, ?_⟩
    change 2 ^ a * c = 2 * (2 ^ (a - 1) * c)
    calc
      2 ^ a * c = 2 ^ ((a - 1) + 1) * c :=
        congrArg (fun n : ℕ => 2 ^ n * c) hn
      _ = 2 * (2 ^ (a - 1) * c) := by rw [pow_succ]; ring
  let F : Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun n T =>
    let p := u - n
    if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
        (p ∣ u ∨ 0 < (T.filter (fun q => p ∣ 1 + q)).card) then
      insert p T
    else T) u
  have hF : F = S := scan_eq b u S hb2 hsub hpr heq
  have hu0 : u ≠ 0 :=
    (prod_val b.primeFactors (fun p => 1 + p ^ b.factorization p)
      (fun p _ => by omega)).1
  obtain ⟨hplus0, hplusval⟩ := prod_val S (fun q => 1 + q) (fun q _ => by omega)
  obtain ⟨hprod0, hprodval⟩ := prod_val S (fun q => q)
    (fun q hq => (hpr q hq).1.ne_zero)
  have hSval (p : ℕ) :
      (∏ q ∈ S, q).factorization p = (if p ∈ S then 1 else 0) := by
    rw [hprodval p, ← sum_indicator S p]
    apply Finset.sum_congr rfl
    intro q hq
    exact prime_val (hpr q hq).1 p
  have hbval (p : ℕ) :
      b.factorization p = (if p = 2 then a else 0) + c.factorization p := by
    change (2 ^ a * c).factorization p = _
    rw [mul_val hpow0 hc0, two_pow_val]
  have hval (p : ℕ) :
      u.factorization p + (∑ q ∈ S, (1 + q).factorization p) =
        (if p = 2 then 1 else 0) + ((if p = 2 then a else 0) + c.factorization p) +
          (if p ∈ S then 1 else 0) := by
    have h2b0 : 2 * b ≠ 0 := mul_ne_zero (by decide) hb0
    simpa only [mul_val hu0 hplus0, hplusval p, mul_val h2b0 hprod0,
      mul_val (by decide : (2 : ℕ) ≠ 0) hb0, prime_val Nat.prime_two, hbval p, hSval p]
      using congrArg (fun n : ℕ => n.factorization p) heq
  have hodd (p : ℕ) (hp : p ≠ 2) :
      u.factorization p + (∑ q ∈ S, (1 + q).factorization p) =
        c.factorization p + (if p ∈ S then 1 else 0) := by
    simpa [hp] using hval p
  have h2S : 2 ∉ S := by
    intro h
    have hh := (Finset.mem_Icc.mp (hsub h)).1
    omega
  have htwo : u.factorization 2 + (∑ q ∈ S, (1 + q).factorization 2) = a + 1 := by
    simpa [hcval, h2S, Nat.add_comm] using hval 2
  have hC (p : ℕ) (_ : p.Prime) (hd : p ∣ c) :
      u.factorization p + (∑ q ∈ F, (1 + q).factorization p) = c.factorization p := by
    have hp2 : p ≠ 2 := by
      intro hp
      subst p
      exact hc2 hd
    have hpS : p ∉ S := fun h => (hpr p h).2 (dvd_trans hd hcb)
    rw [hF]
    simpa [hpS] using hodd p hp2
  have hV (p : ℕ) (hpF : p ∈ F) :
      u.factorization p + (∑ q ∈ F, (1 + q).factorization p) = 1 := by
    have hpS : p ∈ S := by simpa only [hF] using hpF
    have hpc : ¬ p ∣ c := fun h => (hpr p hpS).2 (dvd_trans h hcb)
    have hv0 := val_zero_of_not_dvd (hpr p hpS).1 hc0 hpc
    have hp2 : p ≠ 2 := fun h => h2S (h ▸ hpS)
    rw [hF]
    simpa [hpS, hv0] using hodd p hp2
  let r : ℕ := 2 ^ a + 1
  by_cases hr : r.Prime
  · have hapow := le_two_pow a
    have hr2 : r ≠ 2 := by
      dsimp [r]
      omega
    have hrb : ¬ r ∣ b := by
      intro hd
      change r ∣ 2 ^ a * c at hd
      rcases hr.dvd_mul.mp hd with hd | hd
      · have hv := (hr.dvd_iff_one_le_factorization hpow0).mp hd
        rw [two_pow_val, if_neg hr2] at hv
        omega
      · have hle := Nat.le_of_dvd (by omega : 0 < c) hd
        dsimp [r] at hle
        omega
    have hru : r ∣ u := by
      have h2mem : 2 ∈ b.primeFactors := by
        simp [Nat.mem_primeFactors, Nat.prime_two, hb2, hb0]
      have hbval2 : b.factorization 2 = a := by
        simpa [hcval] using hbval 2
      have hterm : 1 + 2 ^ b.factorization 2 = r := by
        rw [hbval2]
        exact Nat.add_comm _ _
      apply (prime_dvd_prod hr b.primeFactors
        (fun p => 1 + p ^ b.factorization p)).mpr
      refine ⟨2, h2mem, ?_⟩
      simpa only [hterm] using (dvd_refl r)
    have hrS : r ∈ S :=
      (outside_source b u S hb2 hpr heq r hr hrb).mp (Or.inl hru)
    have hDcard : 3 ≤ (F.erase r).card := by
      rw [hF]
      have hsize := Finset.card_erase_of_mem hrS
      omega
    have hErase : insert r (S.erase r) = S := Finset.insert_erase hrS
    have hnErase : r ∉ S.erase r := by simp
    have hrv : (1 + r).factorization 2 = 1 := root_weight a (by omega)
    have hSum : (∑ q ∈ S, (1 + q).factorization 2) =
        1 + (∑ q ∈ S.erase r, (1 + q).factorization 2) := by
      calc
        _ = ∑ q ∈ insert r (S.erase r), (1 + q).factorization 2 :=
          congrArg (fun T : Finset ℕ => ∑ q ∈ T, (1 + q).factorization 2) hErase.symm
        _ = _ := by rw [Finset.sum_insert hnErase, hrv]
    have hDval : u.factorization 2 + (∑ q ∈ F.erase r, (1 + q).factorization 2) = a := by
      rw [hF]
      rw [hSum] at htwo
      omega
    exact (hA a ha h4 hlarge hr hDcard hC hV hDval).trans
      ((le_max_left A B).trans (le_max_right c (max A B)))
  · have hFcard : 4 ≤ F.card := by simpa only [hF] using hcard
    have hFtwo : u.factorization 2 + (∑ q ∈ F, (1 + q).factorization 2) = a + 1 := by
      simpa only [hF] using htwo
    exact (hB a ha h4 hr hFcard hC hV hFtwo).trans
      ((le_max_right A B).trans (le_max_right c (max A B)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1

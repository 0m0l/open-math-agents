import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1

/-!
Finite settlement of oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H1 for 31 <= n <= 150.
For each length n we exhibit an explicit prime t < 2 * 10^(n-1) with n - 1 equal
digits (either 11...1e1...1 or 1dd...d), verified by a kernel-checked DAG of
Pocklington/BLS (N <= F^3) and Lucas/Morrison (N < (B-1)^3) primality certificates.
-/


namespace A241100H3

open OMA.S_oeis_a241100

/-! ### 1. Candidate construction helpers (`11...1e1...1` and `1dd...d`) -/

private lemma ofDigits_lt_two_mul_pow :
    ∀ L : List ℕ, (h : L ≠ []) → (∀ d ∈ L, d < 10) → L.getLast h = 1 →
      Nat.ofDigits 10 L < 2 * 10 ^ (L.length - 1)
  | [], h, _, _ => absurd rfl h
  | [x], _, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast; simp [Nat.ofDigits]
  | x :: y :: rest, _, hlt, hlast => by
    have ih := ofDigits_lt_two_mul_pow (y :: rest) (by simp)
      (fun d hd => hlt d (List.mem_cons_of_mem x hd))
      (by simpa [List.getLast_cons (List.cons_ne_nil y rest)] using hlast)
    have hx : x < 10 := hlt x List.mem_cons_self
    have hlen : (y :: rest).length - 1 + 1 = (x :: y :: rest).length - 1 := by simp
    simp only [Nat.ofDigits_cons]
    calc x + 10 * Nat.ofDigits 10 (y :: rest)
        < 10 + 10 * Nat.ofDigits 10 (y :: rest) := by omega
      _ = 10 * (1 + Nat.ofDigits 10 (y :: rest)) := by ring
      _ ≤ 10 * (2 * 10 ^ ((y :: rest).length - 1)) := by omega
      _ = 2 * 10 ^ ((y :: rest).length - 1 + 1) := by rw [pow_succ]; ring
      _ = 2 * 10 ^ ((x :: y :: rest).length - 1) := by rw [hlen]

lemma isCandidate_1e1 {n e k t : ℕ} (hk : k + 1 < n) (he : e < 10) (he1 : e ≠ 1)
    (ht : Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) = t)
    (hprime : t.Prime) :
    IsCandidate n t ∧ t < 2 * 10 ^ (n - 1) := by
  set L := List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1 with hL_def
  have hL_len : L.length = n := by simp [hL_def]; omega
  have hL_ne : L ≠ [] := by intro h0; rw [h0] at hL_len; simp at hL_len; omega
  have hL_lt : ∀ d ∈ L, d < 10 := by
    intro d hd; simp only [hL_def, List.mem_append, List.mem_replicate, List.mem_cons] at hd
    rcases hd with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> omega
  have hL_last : L.getLast hL_ne = 1 := by
    have hrep : List.replicate (n - 1 - k) 1 ≠ [] := by
      simp [List.replicate_eq_nil_iff]; omega
    simp only [hL_def]
    rw [List.getLast_append_of_right_ne_nil (List.replicate k 1) (e :: List.replicate (n - 1 - k) 1) (List.cons_ne_nil _ _)]
    rw [List.getLast_cons hrep]
    exact List.getLast_replicate hrep
  have hdig : Nat.digits 10 t = L := by
    rw [← ht]
    apply Nat.digits_ofDigits 10 (by omega) L hL_lt
    intro _
    rw [hL_last]; omega
  have hcnt : n - 1 ≤ L.count 1 := by
    simp only [hL_def, List.count_append, List.count_replicate_self, List.count_cons_of_ne he1]
    omega
  refine ⟨⟨hprime, by rw [hdig, hL_len], ⟨1, by rw [hdig]; exact hcnt⟩⟩, ?_⟩
  rw [← ht, ← hL_len]
  exact ofDigits_lt_two_mul_pow L hL_ne hL_lt hL_last

lemma isCandidate_1d {n d t : ℕ} (hn : 1 ≤ n) (hd : d < 10)
    (ht : Nat.ofDigits 10 (List.replicate (n - 1) d ++ [1]) = t)
    (hprime : t.Prime) :
    IsCandidate n t ∧ t < 2 * 10 ^ (n - 1) := by
  set L := List.replicate (n - 1) d ++ [1] with hL_def
  have hL_len : L.length = n := by simp [hL_def]; omega
  have hL_ne : L ≠ [] := by simp [hL_def]
  have hL_lt : ∀ x ∈ L, x < 10 := by
    intro x hx; simp only [hL_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> omega
  have hL_last : L.getLast hL_ne = 1 := by simp [hL_def]
  have hdig : Nat.digits 10 t = L := by
    rw [← ht]
    apply Nat.digits_ofDigits 10 (by omega) L hL_lt
    intro _; rw [hL_last]; omega
  have hcnt : n - 1 ≤ L.count d := by
    simp only [hL_def, List.count_append, List.count_replicate_self]
    omega
  refine ⟨⟨hprime, by rw [hdig, hL_len], ⟨d, by rw [hdig]; exact hcnt⟩⟩, ?_⟩
  rw [← ht, ← hL_len]
  exact ofDigits_lt_two_mul_pow L hL_ne hL_lt hL_last

/-! ### 2. Fast modular exponentiation & non-square witness -/

def modPowR8Aux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | fuel + 1, x, acc, e =>
    if e = 0 then acc else
    modPowR8Aux m fuel ((x ^ 256) % m) ((acc * ((x ^ (e % 256)) % m)) % m) (e / 256)

def modPowR8 (fuel a e m : ℕ) : ℕ :=
  modPowR8Aux m fuel (a % m) (1 % m) e

private lemma modPowR8Aux_eq (m : ℕ) (hm : m ≠ 0) :
    ∀ fuel x acc e, acc < m → e < 256 ^ fuel →
      modPowR8Aux m fuel x acc e = (acc * x ^ e) % m
  | 0, x, acc, e, hacc, hf => by
    have : e = 0 := by simp at hf; omega
    subst this; simp [modPowR8Aux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, x, acc, e, hacc, hf => by
    unfold modPowR8Aux
    by_cases he0 : e = 0
    · subst he0; simp [Nat.mod_eq_of_lt hacc]
    rw [if_neg he0]
    have hlt : e / 256 < 256 ^ fuel := by
      have : 256 ^ (fuel + 1) = 256 * 256 ^ fuel := by rw [pow_succ]; ring
      omega
    have hacc' : (acc * ((x ^ (e % 256)) % m)) % m < m := Nat.mod_lt _ (by omega)
    rw [modPowR8Aux_eq m hm fuel ((x ^ 256) % m) ((acc * ((x ^ (e % 256)) % m)) % m) (e / 256) hacc' hlt]
    have hdecomp : e = e % 256 + 256 * (e / 256) := by omega
    calc (((acc * ((x ^ (e % 256)) % m)) % m) * ((x ^ 256) % m) ^ (e / 256)) % m
        = ((acc * x ^ (e % 256)) * (x ^ 256) ^ (e / 256)) % m := by
          simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
      _ = (acc * (x ^ (e % 256) * x ^ (256 * (e / 256)))) % m := by
          rw [mul_assoc, ← pow_mul]
      _ = (acc * x ^ (e % 256 + 256 * (e / 256))) % m := by
          rw [← pow_add]
      _ = (acc * x ^ e) % m := by rw [← hdecomp]

lemma modPowR8_eq (fuel a e m : ℕ) (hm : m ≠ 0) (hf : e < 256 ^ fuel) :
    modPowR8 fuel a e m = a ^ e % m := by
  unfold modPowR8
  rw [modPowR8Aux_eq m hm fuel (a % m) (1 % m) e (Nat.mod_lt 1 (by omega)) hf]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

def isSqWit (x s : ℕ) : Bool :=
  s * s < x && x < (s + 1) * (s + 1)

lemma not_sq_of_wit {x s : ℕ} (h : isSqWit x s = true) (t : ℤ) : t * t ≠ (x : ℤ) := by
  simp only [isSqWit, Bool.and_eq_true, decide_eq_true_eq] at h
  intro ht
  have hnat : t.natAbs * t.natAbs = x := by
    have : (t.natAbs : ℤ) * (t.natAbs : ℤ) = t * t := by
      rw [← sq, ← sq, Int.natAbs_sq]
    exact_mod_cast this.trans ht
  by_cases hts : t.natAbs ≤ s
  · have := Nat.mul_le_mul hts hts; omega
  · have := Nat.mul_le_mul (show s + 1 ≤ t.natAbs by omega) (show s + 1 ≤ t.natAbs by omega); omega

/-! ### 3. Shared prime-power & foldl helpers -/

private lemma prime_pow_dvd_of_order {d n q e : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : d ∣ n) (hqn : q ^ e ∣ n) (hnd : ¬ d ∣ n / q) :
    q ^ e ∣ d := by
  by_cases he : e = 0
  · subst he; simp
  have hqd : q ∣ n := (dvd_pow_self q he).trans hqn
  have hd0 : d ≠ 0 := fun h => hn (zero_dvd_iff.mp (h ▸ hd))
  have hq_e_le : e ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn).mp hqn
  have h_le : n.factorization q ≤ d.factorization q := by
    by_contra hlt
    push Not at hlt
    apply hnd
    have hnq0 : n / q ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqd⟩
    rw [← Nat.factorization_le_iff_dvd hd0 hnq0]
    intro r
    have hfr : (n / q).factorization r = n.factorization r - q.factorization r := by
      rw [Nat.factorization_div hqd, Finsupp.tsub_apply]
    rw [hfr]
    by_cases hrq : r = q
    · subst hrq; rw [hq.factorization_self]; simp; omega
    · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
      simpa using (Nat.factorization_le_iff_dvd hd0 hn).mpr hd r
  exact (hq.pow_dvd_iff_le_factorization hd0).mpr (le_trans hq_e_le h_le)

private lemma foldl_prod_mul {α : Type*} (f : α → ℕ) (facs : List α) (init : ℕ) :
    facs.foldl (fun acc t => acc * f t) init = init * facs.foldl (fun acc t => acc * f t) 1 := by
  induction facs generalizing init with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * f t), ih (f t), mul_assoc]

private lemma mem_foldl_dvd {α : Type*} (f : α → ℕ) {facs : List α} {init : ℕ} {t : α} (ht : t ∈ facs) :
    f t ∣ facs.foldl (fun acc u => acc * f u) init := by
  induction facs generalizing init with
  | nil => simp at ht
  | cons u rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ht with rfl | ht'
    · rw [foldl_prod_mul f rest (init * f t)]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact ih ht'

private lemma foldl_prod_dvd {α : Type*} (qOf : α → ℕ) (eOf : α → ℕ) {n : ℕ} :
    ∀ (facs : List α) (init : ℕ),
      (∀ t ∈ facs, (qOf t).Prime ∧ (qOf t) ^ (eOf t) ∣ n) →
      facs.Pairwise (fun x y => qOf x ≠ qOf y) →
      (∀ t ∈ facs, init.Coprime ((qOf t) ^ (eOf t))) →
      init ∣ n →
      facs.foldl (fun acc t => acc * (qOf t) ^ (eOf t)) init ∣ n
  | [], init, _, _, _, hi => hi
  | t :: rest, init, hp, hpw, hcop, hi => by
    simp only [List.foldl_cons]
    have ht := hp t List.mem_cons_self
    have hpw' := List.pairwise_cons.mp hpw
    apply foldl_prod_dvd qOf eOf rest (init * (qOf t) ^ (eOf t))
    · intro u hu; exact hp u (List.mem_cons_of_mem t hu)
    · exact hpw'.2
    · intro u hu
      apply Nat.Coprime.mul_left (hcop u (List.mem_cons_of_mem t hu))
      have hu_p := (hp u (List.mem_cons_of_mem t hu)).1
      have hne : qOf t ≠ qOf u := hpw'.1 u hu
      exact ((ht.1.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hu_p.dvd_iff_eq ht.1.ne_one).mp hd).symm).pow_left (eOf t)).pow_right (eOf u)
    · exact (hcop t List.mem_cons_self).mul_dvd_of_dvd_of_dvd hi ht.2

/-! ### 4. Pocklington / BLS `N ≤ F^3` primality theorem -/

private lemma pock_dvd_sub_one {fuel n q e a p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hqn : q ^ e ∣ n - 1) (hn1 : 1 < n)
    (hf : n < 256 ^ fuel)
    (h1 : modPowR8 fuel a (n - 1) n = 1)
    (h2 : Nat.gcd (modPowR8 fuel a ((n - 1) / q) n - 1) n = 1) :
    q ^ e ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by omega
  have hnm1 : n - 1 ≠ 0 := by omega
  have hmod1 : a ^ (n - 1) % n = 1 := by rwa [← modPowR8_eq fuel a (n - 1) n hn0 (by omega)]
  have ha_pow : (a : ZMod p) ^ (n - 1) = 1 := by
    have hm := (Nat.mod_modEq (a ^ (n - 1)) n).symm.of_dvd hpn
    rw [hmod1] at hm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_pow hnm1] at ha_pow; exact zero_ne_one ha_pow
  have hsub_ne : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
    intro heq
    set v := modPowR8 fuel a ((n - 1) / q) n
    have hv_eq : v = a ^ ((n - 1) / q) % n :=
      modPowR8_eq fuel a ((n - 1) / q) n hn0 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have hv_pos : 0 < v := by
      by_contra hz
      have h0 : v = 0 := by omega
      rw [h0] at h2; simp at h2; omega
    have hvp : ((v : ℕ) : ZMod p) = 1 := by
      rw [hv_eq]
      have hm := (Nat.mod_modEq (a ^ ((n - 1) / q)) n).of_dvd hpn
      have hcast : ((a ^ ((n - 1) / q) % n : ℕ) : ZMod p) = (a : ZMod p) ^ ((n - 1) / q) := by
        simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
      exact hcast.trans heq
    have hpd : p ∣ v - 1 := by
      have : ((v - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hv_pos]; simpa using sub_eq_zero.mpr hvp
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    exact hp.not_dvd_one (h2 ▸ Nat.dvd_gcd hpd hpn)
  have hd_dvd_nm1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hd_ndvd : ¬ orderOf (a : ZMod p) ∣ (n - 1) / q :=
    fun hdvd => hsub_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  have hd_dvd_pm1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne)
  exact (prime_pow_dvd_of_order hq hnm1 hd_dvd_nm1 hqn hd_ndvd).trans hd_dvd_pm1

theorem prime_of_pock (fuel n F : ℕ) (facs : List (ℕ × ℕ × ℕ))
    (hn3 : 3 ≤ n) (hf : n < 256 ^ fuel) (hF1 : 1 < F) (hdvd : F ∣ n - 1)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2.1) 1 = F)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1))
    (hbls : n ≤ F * F ∨ (n ≤ F * F * F ∧ ∃ s : ℕ,
      let R := (n - 1) / F
      let m := R / F
      let r := R % F
      r * r < 4 * m ∨ isSqWit (r * r - 4 * m) s = true))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hwit : ∀ t ∈ facs, modPowR8 fuel t.2.2 (n - 1) n = 1 ∧
      Nat.gcd (modPowR8 fuel t.2.2 ((n - 1) / t.1) n - 1) n = 1) :
    n.Prime := by
  have hF_dvd_p : ∀ p : ℕ, p.Prime → p ∣ n → F ∣ p - 1 := by
    intro p hp hpn
    rw [← hprod]
    apply foldl_prod_dvd (·.1) (·.2.1) facs 1 _ hnd (fun _ _ => Nat.coprime_one_left _) (one_dvd _)
    intro t ht
    have htd : t.1 ^ t.2.1 ∣ F := hprod ▸ mem_foldl_dvd (fun u => u.1 ^ u.2.1) ht
    exact ⟨hprimes t ht, pock_dvd_sub_one hp hpn (hprimes t ht) (htd.trans hdvd)
      (by omega) hf (hwit t ht).1 (hwit t ht).2⟩
  have hp_ge : ∀ p : ℕ, p.Prime → p ∣ n → F + 1 ≤ p := by
    intro p hp hpn
    have h2 : F ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (hF_dvd_p p hp hpn)
    omega
  by_contra hnp
  set p₁ := n.minFac
  have hp1 : p₁.Prime := Nat.minFac_prime (by omega)
  have hp1n : p₁ ∣ n := Nat.minFac_dvd n
  have hp1_ge : F + 1 ≤ p₁ := hp_ge p₁ hp1 hp1n
  have hsq : p₁ * p₁ ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp; rwa [sq] at this
  rcases hbls with h2 | ⟨h3, s, hs⟩
  · have : (F + 1) * (F + 1) ≤ p₁ * p₁ := Nat.mul_le_mul hp1_ge hp1_ge
    nlinarith
  · set p₂ := n / p₁
    have hmul : p₁ * p₂ = n := Nat.mul_div_cancel' hp1n
    have hp2_ge2 : 2 ≤ p₂ := by nlinarith
    have hp2_prime : p₂.Prime := by
      by_contra hnp2
      set q := p₂.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqn : q ∣ n := (Nat.minFac_dvd p₂).trans ⟨p₁, by rw [← hmul, mul_comm]⟩
      have hq_ge : F + 1 ≤ q := hp_ge q hq hqn
      have hqsq : q * q ≤ p₂ := by
        have := Nat.minFac_sq_le_self (by omega) hnp2; rwa [sq] at this
      have : (F + 1) * (F + 1) * (F + 1) ≤ n := by
        rw [← hmul]
        calc (F + 1) * (F + 1) * (F + 1)
            = (F + 1) * ((F + 1) * (F + 1)) := by ring
          _ ≤ (F + 1) * (q * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_ge hq_ge)
          _ ≤ p₁ * p₂ := Nat.mul_le_mul hp1_ge hqsq
      nlinarith
    have hp2_ge : F + 1 ≤ p₂ := hp_ge p₂ hp2_prime ⟨p₁, by rw [← hmul, mul_comm]⟩
    obtain ⟨k₁, hk1⟩ := hF_dvd_p p₁ hp1 hp1n
    obtain ⟨k₂, hk2⟩ := hF_dvd_p p₂ hp2_prime ⟨p₁, by rw [← hmul, mul_comm]⟩
    have hp1_eq : p₁ = k₁ * F + 1 := by have := hp1.two_le; rw [mul_comm]; omega
    have hp2_eq : p₂ = k₂ * F + 1 := by have := hp2_prime.two_le; rw [mul_comm]; omega
    have hk1_pos : 1 ≤ k₁ := by
      by_contra h0; have : k₁ = 0 := by omega
      rw [this, zero_mul, zero_add] at hp1_eq; exact hp1.ne_one hp1_eq
    have hk2_pos : 1 ≤ k₂ := by
      by_contra h0; have : k₂ = 0 := by omega
      rw [this, zero_mul, zero_add] at hp2_eq; exact hp2_prime.ne_one hp2_eq
    have hsum_lt : k₁ + k₂ < F := by
      by_contra hge; push Not at hge
      have hprod_ge : F - 1 ≤ k₁ * k₂ := by
        have hmul_pos : (k₁ - 1) * (k₂ - 1) ≥ 0 := Nat.zero_le _
        have hexp : k₁ * k₂ + 1 = (k₁ - 1) * (k₂ - 1) + (k₁ + k₂) := by
          zify [hk1_pos, hk2_pos]; ring
        omega
      have hn_ge : F * F * F + 1 ≤ n := by
        rw [← hmul, hp1_eq, hp2_eq]
        have heq : (k₁ * F + 1) * (k₂ * F + 1) = (k₁ * k₂) * (F * F) + (k₁ + k₂) * F + 1 := by ring
        rw [heq]
        have ha : (F - 1) * (F * F) ≤ (k₁ * k₂) * (F * F) := Nat.mul_le_mul_right _ hprod_ge
        have hb : F * F ≤ (k₁ + k₂) * F := Nat.mul_le_mul_right _ hge
        have hc : (F - 1) * (F * F) + F * F = F * F * F := by
          have : (F - 1) + 1 = F := by omega
          calc (F - 1) * (F * F) + F * F = ((F - 1) + 1) * (F * F) := by ring
            _ = F * (F * F) := by rw [this]
            _ = F * F * F := by ring
        omega
      omega
    have hR_eq : (n - 1) / F = k₁ * k₂ * F + (k₁ + k₂) := by
      have hn_eq : n - 1 = (k₁ * k₂ * F + (k₁ + k₂)) * F := by
        have heq : n = (k₁ * k₂ * F + (k₁ + k₂)) * F + 1 := by rw [← hmul, hp1_eq, hp2_eq]; ring
        omega
      rw [hn_eq, Nat.mul_div_cancel _ (by omega)]
    have hm_eq : ((n - 1) / F) / F = k₁ * k₂ := by
      rw [hR_eq, mul_comm (k₁ * k₂) F, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hsum_lt, add_zero]
    have hr_eq : ((n - 1) / F) % F = k₁ + k₂ := by
      rw [hR_eq, mul_comm (k₁ * k₂) F, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
    dsimp only at hs
    rw [hm_eq, hr_eq] at hs
    have hsq_id : ((k₁ : ℤ) - (k₂ : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) =
        (((k₁ + k₂) * (k₁ + k₂) : ℕ) : ℤ) - ((4 * (k₁ * k₂) : ℕ) : ℤ) := by
      push_cast; ring
    rcases hs with hlt | hwit_s
    · have : (0 : ℤ) ≤ ((k₁ : ℤ) - (k₂ : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) := mul_self_nonneg _
      omega
    · have hge : 4 * (k₁ * k₂) ≤ (k₁ + k₂) * (k₁ + k₂) := by nlinarith
      have hcast : (((k₁ + k₂) * (k₁ + k₂) - 4 * (k₁ * k₂) : ℕ) : ℤ) =
          (((k₁ + k₂) * (k₁ + k₂) : ℕ) : ℤ) - ((4 * (k₁ * k₂) : ℕ) : ℤ) := Nat.cast_sub hge
      exact not_sq_of_wit hwit_s ((k₁ : ℤ) - (k₂ : ℤ)) (hsq_id.trans hcast.symm)

/-! ### 5. Fast Jacobi symbol & equivalence to `jacobiSym` -/

def myJacobiAux : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, r, b =>
    if b ≤ 1 then b else
    if b % 2 = 0 then 0 else
    if r = 0 then 0 else
    if r = 1 then 1 else
    if r % 2 = 0 then
      (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) * myJacobiAux fuel (r / 2) b
    else
      (if r % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) * myJacobiAux fuel (b % r) r

def myJacobi (fuel a b : ℕ) : ℤ :=
  if b = 0 then 0 else myJacobiAux fuel (a % b) b

private lemma myJacobiAux_eq_of_ne_zero (fuel r b : ℕ) (hb : b % 2 = 1) (hr : r < b)
    (hne : myJacobiAux fuel r b ≠ 0) :
    myJacobiAux fuel r b = jacobiSym (r : ℤ) b := by
  induction fuel generalizing r b with
  | zero => simp [myJacobiAux] at hne
  | succ fuel ih =>
    unfold myJacobiAux at hne ⊢
    by_cases hb1 : b = 1
    · subst hb1; simp
    rw [if_neg (by omega : ¬ b ≤ 1), if_neg (by omega : ¬ b % 2 = 0)] at hne ⊢
    by_cases hr0 : r = 0
    · subst hr0; simp at hne
    rw [if_neg hr0] at hne ⊢
    by_cases hr1 : r = 1
    · subst hr1; simp
    rw [if_neg hr1] at hne ⊢
    by_cases hrev : r % 2 = 0
    · rw [if_pos hrev] at hne ⊢
      have hne' : myJacobiAux fuel (r / 2) b ≠ 0 := right_ne_zero_of_mul hne
      have hlt : r / 2 < r := Nat.div_lt_self (by omega) (by omega)
      rw [ih (r / 2) b hb (lt_trans hlt hr) hne']
      have hmul : jacobiSym (r : ℤ) b = jacobiSym 2 b * jacobiSym ((r / 2 : ℕ) : ℤ) b := by
        have := jacobiSym.mul_left (2 : ℤ) ((r / 2 : ℕ) : ℤ) b
        have hr_eq : (2 : ℤ) * ((r / 2 : ℕ) : ℤ) = (r : ℤ) := by omega
        rw [hr_eq] at this; exact this
      rw [hmul]; congr 1
      have h2 := jacobiSym.at_two (Nat.odd_iff.mpr hb)
      rw [h2, ZMod.χ₈_nat_mod_eight]
      have hmod8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
      rcases hmod8 with h | h | h | h <;> simp [h]
    · rw [if_neg hrev] at hne ⊢
      have hne' : myJacobiAux fuel (b % r) r ≠ 0 := right_ne_zero_of_mul hne
      rw [ih (b % r) r (by omega) (Nat.mod_lt b (by omega)) hne']
      have hrodd : Odd r := Nat.odd_iff.mpr (by omega)
      have hbodd : Odd b := Nat.odd_iff.mpr hb
      have hswap : jacobiSym (r : ℤ) b =
          (if r % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (b : ℤ) r := by
        have hrm4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
        have hbm4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
        rcases hrm4 with h1 | h1 <;> rcases hbm4 with h2 | h2
        · have := jacobiSym.quadratic_reciprocity_one_mod_four (a := r) (b := b) h1 hbodd
          simp [h1, h2, this]
        · have := jacobiSym.quadratic_reciprocity_one_mod_four (a := r) (b := b) h1 hbodd
          simp [h1, h2, this]
        · have := jacobiSym.quadratic_reciprocity_one_mod_four' hrodd h2
          simp [h1, h2, this]
        · have := jacobiSym.quadratic_reciprocity_three_mod_four h1 h2
          simp [h1, h2, this]
      rw [hswap]
      have hbmod : jacobiSym (b : ℤ) r = jacobiSym ((b % r : ℕ) : ℤ) r := by
        simpa using jacobiSym.mod_left (b : ℤ) r
      rw [hbmod]

lemma myJacobi_eq_of_ne_zero (fuel a b : ℕ) (hb : b % 2 = 1) (hne : myJacobi fuel a b ≠ 0) :
    myJacobi fuel a b = jacobiSym (a : ℤ) b := by
  unfold myJacobi at hne ⊢
  rw [if_neg (by omega : b ≠ 0)] at hne ⊢
  rw [myJacobiAux_eq_of_ne_zero fuel (a % b) b hb (Nat.mod_lt a (by omega)) hne]
  simpa using (jacobiSym.mod_left (a : ℤ) b).symm

/-! ### 6. Quadratic ring & Lucas/Morrison `N < (B - 1)^3` primality theorem -/

def mulD (D : ℕ) (x y : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % n, (x.1 * y.2 + x.2 * y.1) % n)

def powDAcc (D n : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, _, acc, _ => acc
  | fuel + 1, b, acc, e =>
    if e = 0 then acc else
    powDAcc D n fuel (mulD D b b n) (if e % 2 = 1 then mulD D acc b n else acc) (e / 2)

def powD (fuel D : ℕ) (x : ℕ × ℕ) (e n : ℕ) : ℕ × ℕ :=
  powDAcc D n fuel x (1, 0) e

structure QuadD (R : Type*) (d : R) where
  re : R
  im : R

namespace QuadD
private lemma ext {R : Type*} {d : R} {a b : QuadD R d} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp_all
variable {R : Type*} [CommRing R] {d : R}

instance : Zero (QuadD R d) := ⟨⟨0, 0⟩⟩
instance : One (QuadD R d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadD R d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub (QuadD R d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Neg (QuadD R d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul (QuadD R d) := ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast (QuadD R d) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadD R d) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadD R d).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadD R d).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadD R d).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadD R d).im = 0 := rfl
@[simp] lemma add_re (x y : QuadD R d) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadD R d) : (x + y).im = x.im + y.im := rfl
@[simp] lemma sub_re (x y : QuadD R d) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadD R d) : (x - y).im = x.im - y.im := rfl
@[simp] lemma neg_re (x : QuadD R d) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadD R d) : (-x).im = -x.im := rfl
@[simp] lemma mul_re (x y : QuadD R d) : (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadD R d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (QuadD R d) where
  add_assoc a b c := by apply QuadD.ext <;> simp <;> ring
  zero_add a := by apply QuadD.ext <;> simp
  add_zero a := by apply QuadD.ext <;> simp
  add_comm a b := by apply QuadD.ext <;> simp <;> ring
  neg_add_cancel a := by apply QuadD.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by apply QuadD.ext <;> simp <;> ring
  left_distrib a b c := by apply QuadD.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadD.ext <;> simp <;> ring
  zero_mul a := by apply QuadD.ext <;> simp
  mul_zero a := by apply QuadD.ext <;> simp
  mul_assoc a b c := by apply QuadD.ext <;> simp <;> ring
  one_mul a := by apply QuadD.ext <;> simp
  mul_one a := by apply QuadD.ext <;> simp
  mul_comm a b := by apply QuadD.ext <;> simp <;> ring
  natCast_zero := by apply QuadD.ext <;> simp [NatCast.natCast]
  natCast_succ n := by apply QuadD.ext <;> simp [NatCast.natCast]
  intCast_ofNat n := by
    apply QuadD.ext
    · change ((Int.ofNat n : ℤ) : R) = ((n : ℕ) : R); exact Int.cast_natCast n
    · change (0 : R) = 0; rfl
  intCast_negSucc n := by
    apply QuadD.ext
    · change ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R); exact Int.cast_negSucc n
    · change (0 : R) = -0; simp

end QuadD

private lemma powDAcc_cast {D n p : ℕ} (hpn : p ∣ n) :
    ∀ fuel (b acc : ℕ × ℕ) (e : ℕ), e < 2 ^ fuel →
      let res := powDAcc D n fuel b acc e
      (⟨(res.1 : ZMod p), (res.2 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) =
        ⟨(acc.1 : ZMod p), (acc.2 : ZMod p)⟩ *
          (⟨(b.1 : ZMod p), (b.2 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) ^ e
  | 0, _, acc, e, hf => by
    have : e = 0 := by simp at hf; omega
    subst this; simp [powDAcc]
  | fuel + 1, b, acc, e, hf => by
    unfold powDAcc
    by_cases he0 : e = 0
    · subst he0; simp
    rw [if_neg he0]
    have hlt : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      omega
    have hmod_cast (a : ℕ) : ((a % n : ℕ) : ZMod p) = (a : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq a n).of_dvd hpn)
    have hmul_c (u v : ℕ × ℕ) :
        (⟨((mulD D u v n).1 : ZMod p), ((mulD D u v n).2 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) =
        ⟨(u.1 : ZMod p), (u.2 : ZMod p)⟩ * ⟨(v.1 : ZMod p), (v.2 : ZMod p)⟩ := by
      apply QuadD.ext <;> simp only [mulD, hmod_cast] <;> push_cast <;> rfl
    set bQ : QuadD (ZMod p) (D : ZMod p) := ⟨(b.1 : ZMod p), (b.2 : ZMod p)⟩
    set aQ : QuadD (ZMod p) (D : ZMod p) := ⟨(acc.1 : ZMod p), (acc.2 : ZMod p)⟩
    split_ifs with hodd
    · have ih := powDAcc_cast (D := D) hpn fuel (mulD D b b n) (mulD D acc b n) (e / 2) hlt
      dsimp only at ih ⊢
      rw [hmul_c, hmul_c] at ih
      rw [ih]
      change (aQ * bQ) * (bQ * bQ) ^ (e / 2) = aQ * bQ ^ e
      have h2 : e = 2 * (e / 2) + 1 := by omega
      rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', ← h2]
    · have ih := powDAcc_cast (D := D) hpn fuel (mulD D b b n) acc (e / 2) hlt
      dsimp only at ih ⊢
      rw [hmul_c] at ih
      rw [ih]
      change aQ * (bQ * bQ) ^ (e / 2) = aQ * bQ ^ e
      have h2 : e = 2 * (e / 2) := by omega
      rw [← sq, ← pow_mul, ← h2]

private lemma powD_cast {fuel D n p : ℕ} (hpn : p ∣ n) (x : ℕ × ℕ) (e : ℕ)
    (hf : e < 2 ^ fuel) :
    let res := powD fuel D x e n
    (⟨(res.1 : ZMod p), (res.2 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) =
      (⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) ^ e := by
  have := powDAcc_cast (D := D) hpn fuel x (1, 0) e hf
  dsimp only at this
  have h1 : (⟨((1 : ℕ) : ZMod p), ((0 : ℕ) : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) = 1 := by
    apply QuadD.ext <;> simp
  rw [h1, one_mul] at this
  exact this

private lemma lucas_frob {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ D)
    (α : QuadD (ZMod p) (D : ZMod p)) (hnorm : α.re ^ 2 - (D : ZMod p) * α.im ^ 2 = 1) :
    α ^ (open Classical in if IsSquare (D : ZMod p) then p - 1 else p + 1) = 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hD_ne : (D : ZMod p) ≠ 0 := fun h0 => hpd ((ZMod.natCast_eq_zero_iff D p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le; omega
  by_cases hsq : IsSquare (D : ZMod p)
  · simp only [hsq, ↓reduceIte]
    rcases hsq with ⟨s, hs⟩
    have hs2 : s ^ 2 = (D : ZMod p) := by rw [sq]; exact hs.symm
    have hs_ne : s ≠ 0 := fun h0 => hD_ne (by rw [← hs2, h0]; ring)
    have hmul_plus (u v : QuadD (ZMod p) (D : ZMod p)) :
        (u * v).re + (u * v).im * s = (u.re + u.im * s) * (v.re + v.im * s) := by
      simp only [QuadD.mul_re, QuadD.mul_im]; linear_combination -u.im * v.im * hs2
    have hmul_minus (u v : QuadD (ZMod p) (D : ZMod p)) :
        (u * v).re - (u * v).im * s = (u.re - u.im * s) * (v.re - v.im * s) := by
      simp only [QuadD.mul_re, QuadD.mul_im]; linear_combination -u.im * v.im * hs2
    have hpow_plus (k : ℕ) : (α ^ k).re + (α ^ k).im * s = (α.re + α.im * s) ^ k := by
      induction k with
      | zero => simp only [pow_zero, QuadD.one_re, QuadD.one_im]; ring
      | succ k ih => rw [pow_succ, pow_succ, hmul_plus, ih]
    have hpow_minus (k : ℕ) : (α ^ k).re - (α ^ k).im * s = (α.re - α.im * s) ^ k := by
      induction k with
      | zero => simp only [pow_zero, QuadD.one_re, QuadD.one_im]; ring
      | succ k ih => rw [pow_succ, pow_succ, hmul_minus, ih]
    have hprod_one : (α.re + α.im * s) * (α.re - α.im * s) = 1 := by
      calc (α.re + α.im * s) * (α.re - α.im * s)
          = α.re ^ 2 - s ^ 2 * α.im ^ 2 := by ring
        _ = α.re ^ 2 - (D : ZMod p) * α.im ^ 2 := by rw [hs2]
        _ = 1 := hnorm
    have h1_ne : α.re + α.im * s ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_one; exact zero_ne_one hprod_one
    have h2_ne' : α.re - α.im * s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_one; exact zero_ne_one hprod_one
    have hp1 : (α ^ (p - 1)).re + (α ^ (p - 1)).im * s = 1 := by
      rw [hpow_plus]; exact ZMod.pow_card_sub_one_eq_one h1_ne
    have hm1 : (α ^ (p - 1)).re - (α ^ (p - 1)).im * s = 1 := by
      rw [hpow_minus]; exact ZMod.pow_card_sub_one_eq_one h2_ne'
    apply QuadD.ext
    · simp only [QuadD.one_re]
      have : 2 * (α ^ (p - 1)).re = 2 * 1 := by linear_combination hp1 + hm1
      exact mul_left_cancel₀ h2_ne this
    · simp only [QuadD.one_im]
      have : (2 * s) * (α ^ (p - 1)).im = 0 := by linear_combination hp1 - hm1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2_ne hs_ne)
  · simp only [hsq, ↓reduceIte]
    have : CharP (QuadD (ZMod p) (D : ZMod p)) p := by
      refine ⟨fun n => ?_⟩
      constructor
      · intro h
        exact (ZMod.natCast_eq_zero_iff n p).mp (congrArg QuadD.re h)
      · intro h
        apply QuadD.ext
        · exact (ZMod.natCast_eq_zero_iff n p).mpr h
        · rfl
    have hpow_re (x : ZMod p) (k : ℕ) : (⟨x, 0⟩ : QuadD (ZMod p) (D : ZMod p)) ^ k = ⟨x ^ k, 0⟩ := by
      induction k with
      | zero => apply QuadD.ext <;> simp
      | succ k ih => rw [pow_succ, ih]; apply QuadD.ext <;> simp [pow_succ]
    have hsq_im (k : ℕ) : (⟨0, (1 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) ^ (2 * k + 1) =
        ⟨0, (D : ZMod p) ^ k⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
        apply QuadD.ext <;> simp [pow_succ]
    have hp_odd : p = 2 * (p / 2) + 1 := by
      have := hp.eq_two_or_odd.resolve_left hp2; omega
    have hleg : (D : ZMod p) ^ (p / 2) = -1 := by
      have h := legendreSym.eq_pow p (D : ℤ)
      have hnsq : ¬ IsSquare ((D : ℤ) : ZMod p) := by simpa using hsq
      have hl : legendreSym p (D : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hnsq
      rw [hl] at h
      simpa [ZMod.cast_intCast] using h.symm
    have hdecomp : α = ⟨α.re, 0⟩ + ⟨0, α.im⟩ := by apply QuadD.ext <;> simp
    have hpow_p : α ^ p = ⟨α.re, -α.im⟩ := by
      rw [hdecomp, add_pow_char, hpow_re, ZMod.pow_card]
      have him_eq : (⟨0, α.im⟩ : QuadD (ZMod p) (D : ZMod p)) = ⟨α.im, 0⟩ * ⟨0, 1⟩ := by
        apply QuadD.ext <;> simp
      have hp_im : (⟨0, (1 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) ^ p = ⟨0, -1⟩ := by
        have h1 : (⟨0, (1 : ZMod p)⟩ : QuadD (ZMod p) (D : ZMod p)) ^ (2 * (p / 2) + 1) =
            ⟨0, (D : ZMod p) ^ (p / 2)⟩ := hsq_im (p / 2)
        rw [← hp_odd, hleg] at h1; exact h1
      rw [him_eq, mul_pow, hpow_re, ZMod.pow_card, hp_im]
      apply QuadD.ext <;> simp
    rw [pow_succ, hpow_p]
    apply QuadD.ext
    · simp only [QuadD.mul_re, QuadD.one_re]; linear_combination hnorm
    · simp only [QuadD.mul_im, QuadD.one_im]; ring

theorem prime_of_lucas (fuel jfuel n B P D : ℕ) (facs : List (ℕ × ℕ))
    (hodd : n % 2 = 1) (hn3 : 3 ≤ n) (hf : n + 1 < 2 ^ fuel) (hB3 : 3 ≤ B) (hdvd : B ∣ n + 1)
    (hD : P * P = D + 4) (hgcdD : Nat.gcd n (2 * D) = 1)
    (hjac : myJacobi jfuel D n = -1)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2) 1 = B)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1))
    (hbls : n < (B - 1) * (B - 1) ∨
      (n < (B - 1) * (B - 1) * (B - 1) ∧ ∃ s₁ s₂ : ℕ,
        let R := (n + 1) / B
        let m := R / B
        let r := R % B
        (r = 0 ∧ isSqWit m s₁ = true) ∨
        (r ≠ 0 ∧ isSqWit (r * r + 4 * m) s₁ = true ∧
          isSqWit ((B - r) * (B - r) + 4 * (m + 1)) s₂ = true)))
    (hpow : powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) (n + 1) n = (1, 0))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hwit : ∀ t ∈ facs,
      let r := powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) ((n + 1) / t.1) n
      Nat.gcd r.2 n = 1 ∨ Nat.gcd (r.1 - 1) n = 1) :
    n.Prime := by
  classical
  have hjac_sym : jacobiSym (D : ℤ) n = -1 := by
    rw [← myJacobi_eq_of_ne_zero jfuel D n hodd (by rw [hjac]; norm_num)]; exact hjac
  set αN : ℕ × ℕ := ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n)
  have hB_dvd_p : ∀ p : ℕ, p.Prime → p ∣ n →
      B ∣ (open Classical in if IsSquare (D : ZMod p) then p - 1 else p + 1) := by
    intro p hp hpn
    let : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2; have := Nat.dvd_gcd hpn (dvd_mul_right 2 D); rw [hgcdD] at this; omega
    have hpD : ¬ p ∣ D := by
      intro hpd; have := Nat.dvd_gcd hpn (dvd_mul_of_dvd_right hpd 2); rw [hgcdD] at this
      exact hp.not_dvd_one this
    set α : QuadD (ZMod p) (D : ZMod p) := ⟨(αN.1 : ZMod p), (αN.2 : ZMod p)⟩
    have h2inv : (2 : ZMod p) * (((n + 1) / 2 : ℕ) : ZMod p) = 1 := by
      have h2eq : 2 * ((n + 1) / 2) = n + 1 := by omega
      have hcast : ((2 * ((n + 1) / 2) : ℕ) : ZMod p) = ((n + 1 : ℕ) : ZMod p) := by rw [h2eq]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff n p).mpr hpn, zero_add] at hcast
      simpa using hcast
    have hmod_c (a : ℕ) : ((a % n : ℕ) : ZMod p) = (a : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq a n).of_dvd hpn)
    have hnorm : α.re ^ 2 - (D : ZMod p) * α.im ^ 2 = 1 := by
      have hre : α.re = (P : ZMod p) * (((n + 1) / 2 : ℕ) : ZMod p) := by
        change (((P * ((n + 1) / 2)) % n : ℕ) : ZMod p) = _; rw [hmod_c, Nat.cast_mul]
      have him : α.im = (((n + 1) / 2 : ℕ) : ZMod p) := hmod_c _
      have hD_c : (P : ZMod p) ^ 2 - (D : ZMod p) = 4 := by
        have : ((P * P : ℕ) : ZMod p) = ((D + 4 : ℕ) : ZMod p) := by rw [hD]
        push_cast at this; linear_combination this
      rw [hre, him]
      calc ((P : ZMod p) * (((n + 1) / 2 : ℕ) : ZMod p)) ^ 2 - (D : ZMod p) * (((n + 1) / 2 : ℕ) : ZMod p) ^ 2
          = ((P : ZMod p) ^ 2 - (D : ZMod p)) * (((n + 1) / 2 : ℕ) : ZMod p) ^ 2 := by ring
        _ = (2 * (((n + 1) / 2 : ℕ) : ZMod p)) ^ 2 := by rw [hD_c]; ring
        _ = 1 := by rw [h2inv]; ring
    have hα_pow : α ^ (n + 1) = 1 := by
      have := powD_cast (fuel := fuel) (D := D) hpn αN (n + 1) hf
      dsimp only at this
      rw [hpow] at this
      exact this.symm.trans (by apply QuadD.ext <;> simp)
    have hα_frob : α ^ (if IsSquare (D : ZMod p) then p - 1 else p + 1) = 1 := by
      have hf := lucas_frob hp hp2 hpD α hnorm
      by_cases hs : IsSquare (D : ZMod p) <;> simp [hs] at hf ⊢ <;> exact hf
    rw [← hprod]
    apply foldl_prod_dvd (·.1) (·.2) facs 1 _ hnd (fun _ _ => Nat.coprime_one_left _) (one_dvd _)
    intro t ht
    have hq : t.1.Prime := hprimes t ht
    have hqe_B : t.1 ^ t.2 ∣ B := hprod ▸ mem_foldl_dvd (fun u => u.1 ^ u.2) ht
    have hqe_np1 : t.1 ^ t.2 ∣ n + 1 := hqe_B.trans hdvd
    have hsub_ne : α ^ ((n + 1) / t.1) ≠ 1 := by
      intro heq
      have hcast := powD_cast (fuel := fuel) (D := D) hpn αN ((n + 1) / t.1)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hf)
      dsimp only at hcast
      rw [heq] at hcast
      rcases hwit t ht with h2 | h1
      · have him0 : ((powD fuel D αN ((n + 1) / t.1) n).2 : ZMod p) = 0 := congrArg QuadD.im hcast
        have hpd : p ∣ (powD fuel D αN ((n + 1) / t.1) n).2 := (ZMod.natCast_eq_zero_iff _ _).mp him0
        exact hp.not_dvd_one (h2 ▸ Nat.dvd_gcd hpd hpn)
      · set v := (powD fuel D αN ((n + 1) / t.1) n).1
        have hv_pos : 0 < v := by
          by_contra hz; have : v = 0 := by omega
          rw [this] at h1; simp at h1; omega
        have hre1 : ((v - 1 : ℕ) : ZMod p) = 0 := by
          have : (v : ZMod p) = 1 := congrArg QuadD.re hcast
          rw [Nat.cast_sub hv_pos]; simpa using sub_eq_zero.mpr this
        have hpd : p ∣ v - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hre1
        exact hp.not_dvd_one (h1 ▸ Nat.dvd_gcd hpd hpn)
    have hd_np1 := orderOf_dvd_of_pow_eq_one hα_pow
    have hd_ndvd : ¬ orderOf α ∣ (n + 1) / t.1 :=
      fun hdvd => hsub_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    have hd_frob := orderOf_dvd_of_pow_eq_one hα_frob
    refine ⟨hq, ?_⟩
    by_cases hs : IsSquare (D : ZMod p)
    · simp only [hs, ↓reduceIte] at hd_frob ⊢
      exact (prime_pow_dvd_of_order hq (by omega) hd_np1 hqe_np1 hd_ndvd).trans hd_frob
    · simp only [hs, ↓reduceIte] at hd_frob ⊢
      exact (prime_pow_dvd_of_order hq (by omega) hd_np1 hqe_np1 hd_ndvd).trans hd_frob
  have hp_ge : ∀ p : ℕ, p.Prime → p ∣ n → B - 1 ≤ p := by
    intro p hp hpn
    have h := hB_dvd_p p hp hpn
    by_cases hs : IsSquare (D : ZMod p)
    · simp only [hs, ↓reduceIte] at h
      have := Nat.le_of_dvd (by have := hp.two_le; omega) h; omega
    · simp only [hs, ↓reduceIte] at h
      have := Nat.le_of_dvd (by omega) h; omega
  by_contra hnp
  set p₁ := n.minFac
  have hp1 : p₁.Prime := Nat.minFac_prime (by omega)
  have hp1n : p₁ ∣ n := Nat.minFac_dvd n
  have hp1_ge : B - 1 ≤ p₁ := hp_ge p₁ hp1 hp1n
  have hsq : p₁ * p₁ ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp; rwa [sq] at this
  rcases hbls with h2 | ⟨h3, s₁, s₂, hs⟩
  · have : (B - 1) * (B - 1) ≤ p₁ * p₁ := Nat.mul_le_mul hp1_ge hp1_ge
    omega
  · set p₂ := n / p₁
    have hmul : p₁ * p₂ = n := Nat.mul_div_cancel' hp1n
    have hp2_ge2 : 2 ≤ p₂ := by nlinarith
    have hp2_prime : p₂.Prime := by
      by_contra hnp2
      set q := p₂.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqn : q ∣ n := (Nat.minFac_dvd p₂).trans ⟨p₁, by rw [← hmul, mul_comm]⟩
      have hq_ge : B - 1 ≤ q := hp_ge q hq hqn
      have hqsq : q * q ≤ p₂ := by
        have := Nat.minFac_sq_le_self (by omega) hnp2; rwa [sq] at this
      have : (B - 1) * (B - 1) * (B - 1) ≤ n := by
        rw [← hmul]
        calc (B - 1) * (B - 1) * (B - 1)
            = (B - 1) * ((B - 1) * (B - 1)) := by ring
          _ ≤ (B - 1) * (q * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_ge hq_ge)
          _ ≤ p₁ * p₂ := Nat.mul_le_mul hp1_ge hqsq
      omega
    have hp2n : p₂ ∣ n := ⟨p₁, by rw [← hmul, mul_comm]⟩
    have hleg_mul : jacobiSym (D : ℤ) p₁ * jacobiSym (D : ℤ) p₂ = -1 := by
      let : NeZero p₁ := ⟨hp1.ne_zero⟩
      let : NeZero p₂ := ⟨hp2_prime.ne_zero⟩
      rw [← jacobiSym.mul_right, hmul]; exact hjac_sym
    have hleg_val (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
        jacobiSym (D : ℤ) p = (open Classical in if IsSquare (D : ZMod p) then 1 else -1) := by
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero p := ⟨hp.ne_zero⟩
      have hpD : ¬ p ∣ D := by
        intro hpd; have := Nat.dvd_gcd hpn (dvd_mul_of_dvd_right hpd 2); rw [hgcdD] at this
        exact hp.not_dvd_one this
      have hj_eq : jacobiSym (D : ℤ) p = legendreSym p (D : ℤ) :=
        (jacobiSym.legendreSym.to_jacobiSym p (D : ℤ)).symm
      rw [hj_eq]
      by_cases hsqD : IsSquare (D : ZMod p)
      · simp only [hsqD, ↓reduceIte]
        have hne : ((D : ℤ) : ZMod p) ≠ 0 := by
          intro h0; exact hpD ((ZMod.natCast_eq_zero_iff D p).mp (by simpa using h0))
        exact (legendreSym.eq_one_iff p hne).mpr (by simpa using hsqD)
      · simp only [hsqD, ↓reduceIte]
        exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsqD)
    rw [hleg_val p₁ hp1 hp1n, hleg_val p₂ hp2_prime hp2n] at hleg_mul
    have hex_pair : ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ (k₁ * B + 1) * (k₂ * B - 1) = n := by
      classical
      by_cases h1 : IsSquare (D : ZMod p₁) <;> by_cases h2 : IsSquare (D : ZMod p₂)
      · simp only [h1, h2, ↓reduceIte] at hleg_mul; norm_num at hleg_mul
      · have hd1 := hB_dvd_p p₁ hp1 hp1n; simp only [h1, ↓reduceIte] at hd1
        have hd2 := hB_dvd_p p₂ hp2_prime hp2n; simp only [h2, ↓reduceIte] at hd2
        obtain ⟨k₁, hk1⟩ := hd1; obtain ⟨k₂, hk2⟩ := hd2
        have ha : k₁ * B + 1 = p₁ := by have := hp1.two_le; rw [mul_comm]; omega
        have hb : k₂ * B - 1 = p₂ := by rw [mul_comm]; omega
        have hk1_pos : 1 ≤ k₁ := by
          by_contra h0; have : k₁ = 0 := by omega
          rw [this, zero_mul, zero_add] at ha; exact hp1.ne_one ha.symm
        have hk2_pos : 1 ≤ k₂ := by
          by_contra h0; have : k₂ = 0 := by omega
          rw [this, zero_mul] at hb; have := hp2_prime.two_le; omega
        exact ⟨k₁, k₂, hk1_pos, hk2_pos, by rw [ha, hb, hmul]⟩
      · have hd1 := hB_dvd_p p₁ hp1 hp1n; simp only [h1, ↓reduceIte] at hd1
        have hd2 := hB_dvd_p p₂ hp2_prime hp2n; simp only [h2, ↓reduceIte] at hd2
        obtain ⟨k₁, hk1⟩ := hd1; obtain ⟨k₂, hk2⟩ := hd2
        have ha : k₂ * B + 1 = p₂ := by have := hp2_prime.two_le; rw [mul_comm]; omega
        have hb : k₁ * B - 1 = p₁ := by rw [mul_comm]; omega
        have hk2_pos : 1 ≤ k₂ := by
          by_contra h0; have : k₂ = 0 := by omega
          rw [this, zero_mul, zero_add] at ha; exact hp2_prime.ne_one ha.symm
        have hk1_pos : 1 ≤ k₁ := by
          by_contra h0; have : k₁ = 0 := by omega
          rw [this, zero_mul] at hb; have := hp1.two_le; omega
        exact ⟨k₂, k₁, hk2_pos, hk1_pos, by rw [ha, hb, mul_comm, hmul]⟩
      · simp only [h1, h2, ↓reduceIte] at hleg_mul; norm_num at hleg_mul
    obtain ⟨k₁, k₂, hk1, hk2, hab⟩ := hex_pair
    have hn_eq : (n + 1 : ℤ) = ((k₁ : ℤ) * k₂ * B + ((k₂ : ℤ) - k₁)) * B := by
      have : ((k₁ * B + 1 : ℕ) : ℤ) * ((k₂ * B - 1 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hab
      rw [Nat.cast_sub (by nlinarith : 1 ≤ k₂ * B)] at this
      push_cast at this; linarith
    have hR_int : (((n + 1) / B : ℕ) : ℤ) = (k₁ : ℤ) * k₂ * B + ((k₂ : ℤ) - k₁) := by
      obtain ⟨R, hR⟩ := hdvd
      have hRB : ((n + 1) / B : ℕ) = R := by rw [hR, Nat.mul_div_cancel_left _ (by omega)]
      rw [hRB]
      have : (R : ℤ) * B = ((k₁ : ℤ) * k₂ * B + ((k₂ : ℤ) - k₁)) * B := by
        have h1 : (B * R : ℤ) = (n + 1 : ℤ) := by exact_mod_cast hR.symm
        linarith
      exact mul_right_cancel₀ (by positivity : (B : ℤ) ≠ 0) this
    have hdiff_lo : -(B : ℤ) < (k₂ : ℤ) - k₁ := by
      by_contra hle; push Not at hle
      have hk1_ge : B + 1 ≤ k₁ := by omega
      have ha : (B - 1) * (B - 1) ≤ k₁ * B + 1 := by
        have h1 : (B - 1) * (B - 1) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
        have h2 : B * B ≤ (B + 1) * B := Nat.mul_le_mul_right B (by omega)
        have h3' : (B + 1) * B ≤ k₁ * B := Nat.mul_le_mul_right B hk1_ge
        omega
      have hb : B - 1 ≤ k₂ * B - 1 := by
        have : 1 * B ≤ k₂ * B := Nat.mul_le_mul_right B hk2
        omega
      have : (B - 1) * (B - 1) * (B - 1) ≤ n := by
        rw [← hab]; exact Nat.mul_le_mul ha hb
      omega
    have hdiff_hi : (k₂ : ℤ) - k₁ < (B : ℤ) := by
      by_contra hge; push Not at hge
      have hk2_ge : B + 1 ≤ k₂ := by omega
      have ha : B - 1 ≤ k₁ * B + 1 := by
        have : 1 * B ≤ k₁ * B := Nat.mul_le_mul_right B hk1
        omega
      have hb : (B - 1) * (B - 1) ≤ k₂ * B - 1 := by
        have h1 : (B - 1) * (B - 1) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
        have h2 : (B + 1) * B - 1 ≤ k₂ * B - 1 := by
          have := Nat.mul_le_mul_right B hk2_ge; omega
        have h3' : B * B ≤ (B + 1) * B - 1 := by
          have : (B + 1) * B = B * B + B := by ring
          omega
        omega
      have : (B - 1) * (B - 1) * (B - 1) ≤ n := by
        rw [← hab]
        calc (B - 1) * (B - 1) * (B - 1) = (B - 1) * ((B - 1) * (B - 1)) := by ring
          _ ≤ (k₁ * B + 1) * (k₂ * B - 1) := Nat.mul_le_mul ha hb
      omega
    set R := (n + 1) / B with hR_def
    set m := R / B with hm_def
    set r := R % B with hr_def
    have hRm : R = m * B + r := by rw [mul_comm]; exact (Nat.div_add_mod R B).symm
    have hr_lt : r < B := Nat.mod_lt R (by omega)
    dsimp only at hs
    rw [← hm_def, ← hr_def] at hs
    have uniq_div_mod (q₁ r₁ q₂ r₂ : ℕ) (hr1 : r₁ < B) (hr2 : r₂ < B)
        (heq : (q₁ : ℤ) * B + r₁ = (q₂ : ℤ) * B + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
      have hnat : B * q₁ + r₁ = B * q₂ + r₂ := by
        have : (B * q₁ + r₁ : ℤ) = (B * q₂ + r₂ : ℤ) := by linarith
        exact_mod_cast this
      have hq : q₁ = q₂ := by
        have h1 := congrArg (· / B) hnat
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at h1
        exact h1
      exact ⟨hq, by rw [hq] at hnat; omega⟩
    by_cases hcmp : k₁ ≤ k₂
    · have h1 : (m : ℤ) * B + r = ((k₁ * k₂ : ℕ) : ℤ) * B + ((k₂ - k₁ : ℕ) : ℤ) := by
        have : (R : ℤ) = (m : ℤ) * B + r := by exact_mod_cast hRm
        rw [this] at hR_int; push_cast; rw [Nat.cast_sub hcmp]; linarith
      obtain ⟨hm_eq, hr_eq⟩ := uniq_div_mod m r (k₁ * k₂) (k₂ - k₁) hr_lt (by omega) h1
      rcases hs with ⟨hr0, hw⟩ | ⟨_, hw1, _⟩
      · have heq : k₁ = k₂ := by omega
        rw [hm_eq, heq] at hw
        exact not_sq_of_wit hw (k₂ : ℤ) (by push_cast; ring)
      · rw [hr_eq, hm_eq] at hw1
        have hsq_id : ((k₁ : ℤ) + k₂) * ((k₁ : ℤ) + k₂) =
            (((k₂ - k₁) * (k₂ - k₁) + 4 * (k₁ * k₂) : ℕ) : ℤ) := by
          push_cast; rw [Nat.cast_sub hcmp]; ring
        exact not_sq_of_wit hw1 ((k₁ : ℤ) + k₂) hsq_id
    · have hcmp' : k₂ < k₁ := by omega
      have h1_le : 1 ≤ k₁ * k₂ := Nat.mul_pos hk1 hk2
      have h2_lt : k₁ - k₂ < B := by omega
      have hR_eq' : (R : ℤ) = ((k₁ * k₂ - 1 : ℕ) : ℤ) * B + ((B - (k₁ - k₂) : ℕ) : ℤ) := by
        rw [hR_int]
        rw [Nat.cast_sub h1_le, Nat.cast_sub (le_of_lt h2_lt), Nat.cast_sub (le_of_lt hcmp')]
        push_cast; ring
      have hRm' : (m : ℤ) * B + r = ((k₁ * k₂ - 1 : ℕ) : ℤ) * B + ((B - (k₁ - k₂) : ℕ) : ℤ) := by
        have : (R : ℤ) = (m : ℤ) * B + r := by exact_mod_cast hRm
        linarith
      obtain ⟨hm_eq', hr_eq⟩ := uniq_div_mod m r (k₁ * k₂ - 1) (B - (k₁ - k₂)) hr_lt (by omega) hRm'
      have hm_eq : m + 1 = k₁ * k₂ := by omega
      have hrne : r ≠ 0 := by omega
      rcases hs with ⟨hr0, _⟩ | ⟨_, _, hw2⟩
      · exact hrne hr0
      · rw [hr_eq, hm_eq] at hw2
        have hBr : B - (B - (k₁ - k₂)) = k₁ - k₂ := by omega
        rw [hBr] at hw2
        have hsq_id : ((k₁ : ℤ) + k₂) * ((k₁ : ℤ) + k₂) =
            (((k₁ - k₂) * (k₁ - k₂) + 4 * (k₁ * k₂) : ℕ) : ℤ) := by
          push_cast; rw [Nat.cast_sub (le_of_lt hcmp')]; ring
        exact not_sq_of_wit hw2 ((k₁ : ℤ) + k₂) hsq_id


private lemma mC {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.mpr ⟨ha, hl⟩

private lemma mN {α : Type*} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

private lemma mS {α : Type*} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ [a], P x :=
  List.forall_mem_singleton.mpr ha

private lemma pp2 (fuel n F : ℕ) (facs : List (ℕ × ℕ × ℕ))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hn3 : 3 ≤ n := by decide) (hf : n < 256 ^ fuel := by decide)
    (hF1 : 1 < F := by decide) (hdvd : F ∣ n - 1 := by decide)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2.1) 1 = F := by decide)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1) := by decide)
    (hbls : n ≤ F * F := by decide)
    (hwit : ∀ t ∈ facs, modPowR8 fuel t.2.2 (n - 1) n = 1 ∧
      Nat.gcd (modPowR8 fuel t.2.2 ((n - 1) / t.1) n - 1) n = 1 := by decide) :
    n.Prime :=
  prime_of_pock fuel n F facs hn3 hf hF1 hdvd hprod hnd (Or.inl hbls) hprimes hwit

private lemma pp3 (fuel n F s : ℕ) (facs : List (ℕ × ℕ × ℕ))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hn3 : 3 ≤ n := by decide) (hf : n < 256 ^ fuel := by decide)
    (hF1 : 1 < F := by decide) (hdvd : F ∣ n - 1 := by decide)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2.1) 1 = F := by decide)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1) := by decide)
    (h3 : n ≤ F * F * F := by decide)
    (hs : let R := (n - 1) / F; let m := R / F; let r := R % F;
      r * r < 4 * m ∨ isSqWit (r * r - 4 * m) s = true := by decide)
    (hwit : ∀ t ∈ facs, modPowR8 fuel t.2.2 (n - 1) n = 1 ∧
      Nat.gcd (modPowR8 fuel t.2.2 ((n - 1) / t.1) n - 1) n = 1 := by decide) :
    n.Prime :=
  prime_of_pock fuel n F facs hn3 hf hF1 hdvd hprod hnd (Or.inr ⟨h3, s, hs⟩) hprimes hwit

private lemma pl2 (fuel jfuel n B P D : ℕ) (facs : List (ℕ × ℕ))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hodd : n % 2 = 1 := by decide) (hn3 : 3 ≤ n := by decide)
    (hf : n + 1 < 256 ^ (fuel / 8) := by decide) (hB3 : 3 ≤ B := by decide)
    (hdvd : B ∣ n + 1 := by decide) (hD : P * P = D + 4 := by decide)
    (hgcdD : Nat.gcd n (2 * D) = 1 := by decide)
    (hjac : myJacobi jfuel D n = -1 := by rfl)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2) 1 = B := by decide)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1) := by decide)
    (h2 : n < (B - 1) * (B - 1) := by decide)
    (hpow : powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) (n + 1) n = (1, 0) := by rfl)
    (hwit : ∀ t ∈ facs,
      let r := powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) ((n + 1) / t.1) n
      Nat.gcd r.2 n = 1 ∨ Nat.gcd (r.1 - 1) n = 1 := by decide) :
    n.Prime :=
  prime_of_lucas fuel jfuel n B P D facs hodd hn3
    (lt_of_lt_of_le hf (by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    hB3 hdvd hD hgcdD hjac hprod hnd (Or.inl h2) hpow hprimes hwit

private lemma pl3 (fuel jfuel n B P D s₁ s₂ : ℕ) (facs : List (ℕ × ℕ))
    (hprimes : ∀ t ∈ facs, t.1.Prime)
    (hodd : n % 2 = 1 := by decide) (hn3 : 3 ≤ n := by decide)
    (hf : n + 1 < 256 ^ (fuel / 8) := by decide) (hB3 : 3 ≤ B := by decide)
    (hdvd : B ∣ n + 1 := by decide) (hD : P * P = D + 4 := by decide)
    (hgcdD : Nat.gcd n (2 * D) = 1 := by decide)
    (hjac : myJacobi jfuel D n = -1 := by rfl)
    (hprod : facs.foldl (fun acc t => acc * t.1 ^ t.2) 1 = B := by decide)
    (hnd : facs.Pairwise (fun x y => x.1 ≠ y.1) := by decide)
    (h3 : n < (B - 1) * (B - 1) * (B - 1) := by decide)
    (hs : let R := (n + 1) / B; let m := R / B; let r := R % B;
      (r = 0 ∧ isSqWit m s₁ = true) ∨
      (r ≠ 0 ∧ isSqWit (r * r + 4 * m) s₁ = true ∧
        isSqWit ((B - r) * (B - r) + 4 * (m + 1)) s₂ = true) := by decide)
    (hpow : powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) (n + 1) n = (1, 0) := by rfl)
    (hwit : ∀ t ∈ facs,
      let r := powD fuel D ((P * ((n + 1) / 2)) % n, ((n + 1) / 2) % n) ((n + 1) / t.1) n
      Nat.gcd r.2 n = 1 ∨ Nat.gcd (r.1 - 1) n = 1 := by decide) :
    n.Prime :=
  prime_of_lucas fuel jfuel n B P D facs hodd hn3
    (lt_of_lt_of_le hf (by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    hB3 hdvd hD hgcdD hjac hprod hnd (Or.inr ⟨h3, s₁, s₂, hs⟩) hpow hprimes hwit

private lemma ofDigits_rep (d m : ℕ) : 9 * Nat.ofDigits 10 (List.replicate m d) + d = d * 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    calc 9 * (d + 10 * Nat.ofDigits 10 (List.replicate m d)) + d
        = 10 * (9 * Nat.ofDigits 10 (List.replicate m d) + d) := by ring
      _ = 10 * (d * 10 ^ m) := by rw [ih]
      _ = d * (10 ^ m * 10) := by ring

private lemma ofDigits_1e1_eq {n e k t : ℕ} (hk : k + 1 < n)
    (heq : 9 * t + 1 + 9 * 10 ^ k = 10 ^ n + 9 * e * 10 ^ k) :
    Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) = t := by
  have hlen : k + 1 + (n - 1 - k) = n := by omega
  have hpow : (10 : ℤ) ^ k * 10 * (10 : ℤ) ^ (n - 1 - k) = (10 : ℤ) ^ n := by
    rw [← pow_succ, ← pow_add, hlen]
  have hdig : Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) =
      Nat.ofDigits 10 (List.replicate k 1) + 10 ^ k * (e + 10 * Nat.ofDigits 10 (List.replicate (n - 1 - k) 1)) := by
    rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_cons]
  have h1 : (9 : ℤ) * ((Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) : ℕ) : ℤ) + 1 + 9 * (10 : ℤ) ^ k =
      (10 : ℤ) ^ n + 9 * (e : ℤ) * (10 : ℤ) ^ k := by
    have hlow' : (9 : ℤ) * ((Nat.ofDigits 10 (List.replicate k 1) : ℕ) : ℤ) + 1 = (10 : ℤ) ^ k := by
      have h := ofDigits_rep 1 k; rw [one_mul] at h; exact_mod_cast h
    have hhi' : (9 : ℤ) * ((Nat.ofDigits 10 (List.replicate (n - 1 - k) 1) : ℕ) : ℤ) + 1 = (10 : ℤ) ^ (n - 1 - k) := by
      have h := ofDigits_rep 1 (n - 1 - k); rw [one_mul] at h; exact_mod_cast h
    have hdigZ : ((Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) : ℕ) : ℤ) =
        ((Nat.ofDigits 10 (List.replicate k 1) : ℕ) : ℤ) +
        (10 : ℤ) ^ k * ((e : ℤ) + 10 * ((Nat.ofDigits 10 (List.replicate (n - 1 - k) 1) : ℕ) : ℤ)) := by
      exact_mod_cast hdig
    rw [hdigZ]
    linear_combination hlow' + (10 : ℤ) ^ k * 10 * hhi' + hpow
  have heqZ : (9 : ℤ) * (t : ℤ) + 1 + 9 * (10 : ℤ) ^ k = (10 : ℤ) ^ n + 9 * (e : ℤ) * (10 : ℤ) ^ k := by
    exact_mod_cast heq
  have heqN : ((Nat.ofDigits 10 (List.replicate k 1 ++ e :: List.replicate (n - 1 - k) 1) : ℕ) : ℤ) = (t : ℤ) := by
    linarith [h1, heqZ]
  exact_mod_cast heqN

private lemma ofDigits_1d_eq {n d t : ℕ} (_hn : 1 ≤ n)
    (heq : 9 * t + d = (9 + d) * 10 ^ (n - 1)) :
    Nat.ofDigits 10 (List.replicate (n - 1) d ++ [1]) = t := by
  have h1 : 9 * Nat.ofDigits 10 (List.replicate (n - 1) d ++ [1]) + d = (9 + d) * 10 ^ (n - 1) := by
    rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton]
    have hlow := ofDigits_rep d (n - 1)
    calc 9 * (Nat.ofDigits 10 (List.replicate (n - 1) d) + 10 ^ (n - 1) * 1) + d
        = (9 * Nat.ofDigits 10 (List.replicate (n - 1) d) + d) + 9 * 10 ^ (n - 1) := by ring
      _ = d * 10 ^ (n - 1) + 9 * 10 ^ (n - 1) := by rw [hlow]
      _ = (9 + d) * 10 ^ (n - 1) := by ring
  omega

private lemma isCand_1e1' {n e k t : ℕ} (hp : t.Prime)
    (hk : k + 1 < n := by decide) (he : e < 10 := by decide) (he1 : e ≠ 1 := by decide)
    (heq : 9 * t + 1 + 9 * 10 ^ k = 10 ^ n + 9 * e * 10 ^ k := by norm_num) :
    IsCandidate n t ∧ t < 2 * 10 ^ (n - 1) :=
  isCandidate_1e1 hk he he1 (ofDigits_1e1_eq hk heq) hp

private lemma isCand_1d' {n d t : ℕ} (hp : t.Prime)
    (hn : 1 ≤ n := by decide) (hd : d < 10 := by decide)
    (heq : 9 * t + d = (9 + d) * 10 ^ (n - 1) := by norm_num) :
    IsCandidate n t ∧ t < 2 * 10 ^ (n - 1) :=
  isCandidate_1d hn hd (ofDigits_1d_eq hn heq) hp

private theorem p0:Nat.Prime 2:=by norm_num
private theorem p1:Nat.Prime 3:=by norm_num
private theorem p2:Nat.Prime 5:=by norm_num
private theorem p3:Nat.Prime 7:=by norm_num
private theorem p4:Nat.Prime 11:=by norm_num
private theorem p5:Nat.Prime 13:=by norm_num
private theorem p6:Nat.Prime 17:=by norm_num
private theorem p7:Nat.Prime 19:=by norm_num
private theorem p8:Nat.Prime 23:=by norm_num
private theorem p9:Nat.Prime 29:=by norm_num
private theorem p10:Nat.Prime 31:=by norm_num
private theorem p11:Nat.Prime 37:=by norm_num
private theorem p12:Nat.Prime 41:=by norm_num
private theorem p13:Nat.Prime 43:=by norm_num
private theorem p14:Nat.Prime 47:=by norm_num
private theorem p15:Nat.Prime 53:=by norm_num
private theorem p16:Nat.Prime 59:=by norm_num
private theorem p17:Nat.Prime 61:=by norm_num
private theorem p18:Nat.Prime 67:=by norm_num
private theorem p19:Nat.Prime 71:=by norm_num
private theorem p20:Nat.Prime 73:=by norm_num
private theorem p21:Nat.Prime 79:=by norm_num
private theorem p22:Nat.Prime 83:=by norm_num
private theorem p23:Nat.Prime 89:=by norm_num
private theorem p24:Nat.Prime 97:=by norm_num
private theorem p25:Nat.Prime 101:=by norm_num
private theorem p26:Nat.Prime 103:=by norm_num
private theorem p27:Nat.Prime 107:=by norm_num
private theorem p28:Nat.Prime 109:=by norm_num
private theorem p29:Nat.Prime 113:=by norm_num
private theorem p30:Nat.Prime 127:=by norm_num
private theorem p31:Nat.Prime 131:=by norm_num
private theorem p32:Nat.Prime 137:=by norm_num
private theorem p33:Nat.Prime 139:=by norm_num
private theorem p34:Nat.Prime 149:=by norm_num
private theorem p35:Nat.Prime 151:=by norm_num
private theorem p36:Nat.Prime 163:=by norm_num
private theorem p37:Nat.Prime 167:=by norm_num
private theorem p38:Nat.Prime 173:=by norm_num
private theorem p39:Nat.Prime 181:=by norm_num
private theorem p40:Nat.Prime 191:=by norm_num
private theorem p41:Nat.Prime 199:=by norm_num
private theorem p42:Nat.Prime 211:=by norm_num
private theorem p43:Nat.Prime 223:=by norm_num
private theorem p44:Nat.Prime 227:=by norm_num
private theorem p45:Nat.Prime 229:=by norm_num
private theorem p46:Nat.Prime 233:=by norm_num
private theorem p47:Nat.Prime 239:=by norm_num
private theorem p48:Nat.Prime 241:=by norm_num
private theorem p49:Nat.Prime 257:=by norm_num
private theorem p50:Nat.Prime 271:=by norm_num
private theorem p51:Nat.Prime 281:=by norm_num
private theorem p52:Nat.Prime 283:=by norm_num
private theorem p53:Nat.Prime 293:=by norm_num
private theorem p54:Nat.Prime 307:=by norm_num
private theorem p55:Nat.Prime 311:=by norm_num
private theorem p56:Nat.Prime 317:=by norm_num
private theorem p57:Nat.Prime 337:=by norm_num
private theorem p58:Nat.Prime 347:=by norm_num
private theorem p59:Nat.Prime 349:=by norm_num
private theorem p60:Nat.Prime 353:=by norm_num
private theorem p61:Nat.Prime 367:=by norm_num
private theorem p62:Nat.Prime 389:=by norm_num
private theorem p63:Nat.Prime 401:=by norm_num
private theorem p64:Nat.Prime 419:=by norm_num
private theorem p65:Nat.Prime 433:=by norm_num
private theorem p66:Nat.Prime 449:=by norm_num
private theorem p67:Nat.Prime 461:=by norm_num
private theorem p68:Nat.Prime 479:=by norm_num
private theorem p69:Nat.Prime 487:=by norm_num
private theorem p70:Nat.Prime 491:=by norm_num
private theorem p71:Nat.Prime 547:=by norm_num
private theorem p72:Nat.Prime 557:=by norm_num
private theorem p73:Nat.Prime 571:=by norm_num
private theorem p74:Nat.Prime 601:=by norm_num
private theorem p75:Nat.Prime 631:=by norm_num
private theorem p76:Nat.Prime 641:=by norm_num
private theorem p77:Nat.Prime 643:=by norm_num
private theorem p78:Nat.Prime 653:=by norm_num
private theorem p79:Nat.Prime 659:=by norm_num
private theorem p80:Nat.Prime 719:=by norm_num
private theorem p81:Nat.Prime 761:=by norm_num
private theorem p82:Nat.Prime 773:=by norm_num
private theorem p83:Nat.Prime 797:=by norm_num
private theorem p84:Nat.Prime 827:=by norm_num
private theorem p85:Nat.Prime 829:=by norm_num
private theorem p86:Nat.Prime 877:=by norm_num
private theorem p87:Nat.Prime 947:=by norm_num
private theorem p88:Nat.Prime 1013:=by norm_num
private theorem p89:Nat.Prime 1021:=by norm_num
private theorem p90:Nat.Prime 1031:=by norm_num
private theorem p91:Nat.Prime 1033:=by norm_num
private theorem p92:Nat.Prime 1039:=by norm_num
private theorem p93:Nat.Prime 1061:=by norm_num
private theorem p94:Nat.Prime 1201:=by norm_num
private theorem p95:Nat.Prime 1259:=by norm_num
private theorem p96:Nat.Prime 1327:=by norm_num
private theorem p97:Nat.Prime 1361:=by norm_num
private theorem p98:Nat.Prime 1399:=by norm_num
private theorem p99:Nat.Prime 1409:=by norm_num
private theorem p100:Nat.Prime 1433:=by norm_num
private theorem p101:Nat.Prime 1447:=by norm_num
private theorem p102:Nat.Prime 1459:=by norm_num
private theorem p103:Nat.Prime 1481:=by norm_num
private theorem p104:Nat.Prime 1543:=by norm_num
private theorem p105:Nat.Prime 1567:=by norm_num
private theorem p106:Nat.Prime 1579:=by norm_num
private theorem p107:Nat.Prime 1627:=by norm_num
private theorem p108:Nat.Prime 1699:=by norm_num
private theorem p109:Nat.Prime 1759:=by norm_num
private theorem p110:Nat.Prime 1879:=by norm_num
private theorem p111:Nat.Prime 1901:=by norm_num
private theorem p112:Nat.Prime 1931:=by norm_num
private theorem p113:Nat.Prime 1933:=by norm_num
private theorem p114:Nat.Prime 1979:=by norm_num
private theorem p115:Nat.Prime 1993:=by norm_num
private theorem p116:Nat.Prime 2083:=by norm_num
private theorem p117:Nat.Prime 2131:=by norm_num
private theorem p118:Nat.Prime 2153:=by norm_num
private theorem p119:Nat.Prime 2251:=by norm_num
private theorem p120:Nat.Prime 2269:=by norm_num
private theorem p121:Nat.Prime 2273:=by norm_num
private theorem p122:Nat.Prime 2281:=by norm_num
private theorem p123:Nat.Prime 2309:=by norm_num
private theorem p124:Nat.Prime 2341:=by norm_num
private theorem p125:Nat.Prime 2381:=by norm_num
private theorem p126:Nat.Prime 2393:=by norm_num
private theorem p127:Nat.Prime 2423:=by norm_num
private theorem p128:Nat.Prime 2459:=by norm_num
private theorem p129:Nat.Prime 2593:=by norm_num
private theorem p130:Nat.Prime 2609:=by norm_num
private theorem p131:Nat.Prime 2689:=by norm_num
private theorem p132:Nat.Prime 2753:=by norm_num
private theorem p133:Nat.Prime 2819:=by norm_num
private theorem p134:Nat.Prime 3041:=by norm_num
private theorem p135:Nat.Prime 3079:=by norm_num
private theorem p136:Nat.Prime 3163:=by norm_num
private theorem p137:Nat.Prime 3169:=by norm_num
private theorem p138:Nat.Prime 3541:=by norm_num
private theorem p139:Nat.Prime 3637:=by norm_num
private theorem p140:Nat.Prime 3881:=by norm_num
private theorem p141:Nat.Prime 3931:=by norm_num
private theorem p142:Nat.Prime 4007:=by norm_num
private theorem p143:Nat.Prime 4049:=by norm_num
private theorem p144:Nat.Prime 4127:=by norm_num
private theorem p145:Nat.Prime 4217:=by norm_num
private theorem p146:Nat.Prime 4421:=by norm_num
private theorem p147:Nat.Prime 4447:=by norm_num
private theorem p148:Nat.Prime 4519:=by norm_num
private theorem p149:Nat.Prime 4649:=by norm_num
private theorem p150:Nat.Prime 4729:=by norm_num
private theorem p151:Nat.Prime 4969:=by norm_num
private theorem p152:Nat.Prime 4973:=by norm_num
private theorem p153:Nat.Prime 5003:=by norm_num
private theorem p154:Nat.Prime 5059:=by norm_num
private theorem p155:Nat.Prime 6211:=by norm_num
private theorem p156:Nat.Prime 6791:=by norm_num
private theorem p157:Nat.Prime 7129:=by norm_num
private theorem p158:Nat.Prime 7151:=by norm_num
private theorem p159:Nat.Prime 7333:=by norm_num
private theorem p160:Nat.Prime 7529:=by norm_num
private theorem p161:Nat.Prime 7537:=by norm_num
private theorem p162:Nat.Prime 7873:=by norm_num
private theorem p163:Nat.Prime 7901:=by norm_num
private theorem p164:Nat.Prime 8069:=by norm_num
private theorem p165:Nat.Prime 8291:=by norm_num
private theorem p166:Nat.Prime 8447:=by norm_num
private theorem p167:Nat.Prime 8837:=by norm_num
private theorem p168:Nat.Prime 9091:=by norm_num
private theorem p169:Nat.Prime 9437:=by norm_num
private theorem p170:Nat.Prime 9901:=by norm_num
private theorem p171:Nat.Prime 9929:=by norm_num
private theorem p172:Nat.Prime 12043:=by norm_num
private theorem p173:Nat.Prime 14197:=by norm_num
private theorem p174:Nat.Prime 16553:=by norm_num
private theorem p175:Nat.Prime 17077:=by norm_num
private theorem p176:Nat.Prime 17837:=by norm_num
private theorem p177:Nat.Prime 18803:=by norm_num
private theorem p178:Nat.Prime 19069:=by norm_num
private theorem p179:Nat.Prime 19373:=by norm_num
private theorem p180:Nat.Prime 20341:=by norm_num
private theorem p181:Nat.Prime 22123:=by norm_num
private theorem p182:Nat.Prime 23623:=by norm_num
private theorem p183:Nat.Prime 23677:=by norm_num
private theorem p184:Nat.Prime 23753:=by norm_num
private theorem p185:Nat.Prime 25919:=by norm_num
private theorem p186:Nat.Prime 26431:=by norm_num
private theorem p187:Nat.Prime 26927:=by norm_num
private theorem p188:Nat.Prime 27031:=by norm_num
private theorem p189:Nat.Prime 27763:=by norm_num
private theorem p190:Nat.Prime 27961:=by norm_num
private theorem p191:Nat.Prime 28123:=by norm_num
private theorem p192:Nat.Prime 31513:=by norm_num
private theorem p193:Nat.Prime 40483:=by norm_num
private theorem p194:Nat.Prime 41597:=by norm_num
private theorem p195:Nat.Prime 46649:=by norm_num
private theorem p196:Nat.Prime 46663:=by norm_num
private theorem p197:Nat.Prime 46681:=by norm_num
private theorem p198:Nat.Prime 47713:=by norm_num
private theorem p199:Nat.Prime 47881:=by norm_num
private theorem p200:Nat.Prime 47933:=by norm_num
private theorem p201:Nat.Prime 50093:=by norm_num
private theorem p202:Nat.Prime 50503:=by norm_num
private theorem p203:Nat.Prime 52579:=by norm_num
private theorem p204:Nat.Prime 53233:=by norm_num
private theorem p205:Nat.Prime 55127:=by norm_num
private theorem p206:Nat.Prime 57397:=by norm_num
private theorem p207:Nat.Prime 59021:=by norm_num
private theorem p208:Nat.Prime 61409:=by norm_num
private theorem p209:Nat.Prime 69247:=by norm_num
private theorem p210:Nat.Prime 69857:=by norm_num
private theorem p211:Nat.Prime 70487:=by norm_num
private theorem p212:Nat.Prime 76099:=by norm_num
private theorem p213:Nat.Prime 76603:=by norm_num
private theorem p214:Nat.Prime 79537:=by norm_num
private theorem p215:Nat.Prime 83617:=by norm_num
private theorem p216:Nat.Prime 87743:=by norm_num
private theorem p217:Nat.Prime 89107:=by norm_num
private theorem p218:Nat.Prime 91841:=by norm_num
private theorem p219:Nat.Prime 92153:=by norm_num
private theorem p220:Nat.Prime 100847:=by norm_num
private theorem p221:Nat.Prime 104047:=by norm_num
private theorem p222:Nat.Prime 108439:=by norm_num
private theorem p223:Nat.Prime 115657:=by norm_num
private theorem p224:Nat.Prime 119813:=by norm_num
private theorem p225:Nat.Prime 135479:=by norm_num
private theorem p226:Nat.Prime 140249:=by norm_num
private theorem p227:Nat.Prime 145433:=by norm_num
private theorem p228:Nat.Prime 147863:=by norm_num
private theorem p229:Nat.Prime 158927:=by norm_num
private theorem p230:Nat.Prime 164363:=by norm_num
private theorem p231:Nat.Prime 168347:=by norm_num
private theorem p232:Nat.Prime 172079:=by norm_num
private theorem p233:Nat.Prime 175403:=by norm_num
private theorem p234:Nat.Prime 175453:=by norm_num
private theorem p235:Nat.Prime 175781:=by norm_num
private theorem p236:Nat.Prime 177949:=by norm_num
private theorem p237:Nat.Prime 179041:=by norm_num
private theorem p238:Nat.Prime 181997:=by norm_num
private theorem p239:Nat.Prime 182839:=by norm_num
private theorem p240:Nat.Prime 188681:=by norm_num
private theorem p241:Nat.Prime 188791:=by norm_num
private theorem p242:Nat.Prime 192887:=by norm_num
private theorem p243:Nat.Prime 203317:=by norm_num
private theorem p244:Nat.Prime 207307:=by norm_num
private theorem p245:Nat.Prime 228181:=by norm_num
private theorem p246:Nat.Prime 229819:=by norm_num
private theorem p247:Nat.Prime 232853:=by norm_num
private theorem p248:Nat.Prime 322351:=by norm_num
private theorem p249:Nat.Prime 324697:=by norm_num
private theorem p250:Nat.Prime 333667:=by norm_num
private theorem p251:Nat.Prime 338687:=by norm_num
private theorem p252:Nat.Prime 388651:=by norm_num
private theorem p253:Nat.Prime 435181:=by norm_num
private theorem p254:Nat.Prime 443263:=by norm_num
private theorem p255:Nat.Prime 445307:=by norm_num
private theorem p256:Nat.Prime 446951:=by norm_num
private theorem p257:Nat.Prime 463973:=by norm_num
private theorem p258:Nat.Prime 472691:=by norm_num
private theorem p259:Nat.Prime 481849:=by norm_num
private theorem p260:Nat.Prime 482093:=by norm_num
private theorem p261:Nat.Prime 502633:=by norm_num
private theorem p262:Nat.Prime 536917:=by norm_num
private theorem p263:Nat.Prime 601319:=by norm_num
private theorem p264:Nat.Prime 620929:=by norm_num
private theorem p265:Nat.Prime 682789:=by norm_num
private theorem p266:Nat.Prime 749431:=by norm_num
private theorem p267:Nat.Prime 792703:=by norm_num
private theorem p268:Nat.Prime 851831:=by norm_num
private theorem p269:Nat.Prime 894449:=by norm_num
private theorem p270:Nat.Prime 924359:=by norm_num
private theorem p271:Nat.Prime 941323:=by norm_num
private theorem p272:Nat.Prime 974923:=by norm_num
private theorem p273:Nat.Prime 1052719:=pp2 3 1052719 175453 [(175453,1,2)] (mS p234)
private theorem p274:Nat.Prime 1055489:=pp3 3 1055489 128 51 [(2,7,3)] (mS p0)
private theorem p275:Nat.Prime 1102249:=pp3 3 1102249 243 161 [(3,5,3)] (mS p1)
private theorem p276:Nat.Prime 1121993:=pp2 3 1121993 140249 [(140249,1,2)] (mS p226)
private theorem p277:Nat.Prime 1198651:=pp3 3 1198651 150 38 [(2,1,2),(3,1,3),(5,2,2)] (mC p0 (mC p1 (mS p2)))
private theorem p278:Nat.Prime 1256777:=pp3 3 1256777 136 127 [(2,3,3),(17,1,2)] (mC p0 (mS p6))
private theorem p279:Nat.Prime 1298789:=pp2 3 1298789 324697 [(324697,1,2)] (mS p249)
private theorem p280:Nat.Prime 1447351:=pp3 3 1447351 150 46 [(2,1,3),(3,1,2),(5,2,2)] (mC p0 (mC p1 (mS p2)))
private theorem p281:Nat.Prime 1505107:=pp2 3 1505107 83617 [(83617,1,2)] (mS p215)
private theorem p282:Nat.Prime 1803349:=pp2 3 1803349 50093 [(50093,1,2)] (mS p201)
private theorem p283:Nat.Prime 1903873:=pp3 3 1903873 128 14 [(2,7,5)] (mS p0)
private theorem p284:Nat.Prime 1953451:=pp3 3 1953451 135 14 [(3,3,2),(5,1,2)] (mC p1 (mS p2))
private theorem p285:Nat.Prime 1964561:=pp3 3 1964561 208 83 [(2,4,3),(13,1,2)] (mC p0 (mS p5))
private theorem p286:Nat.Prime 2120203:=pp3 3 2120203 189 65 [(3,3,5),(7,1,2)] (mC p1 (mS p3))
private theorem p287:Nat.Prime 2138861:=pp3 3 2138861 229 179 [(229,1,2)] (mS p45)
private theorem p288:Nat.Prime 2422807:=pp2 3 2422807 23753 [(23753,1,2)] (mS p184)
private theorem p289:Nat.Prime 2700419:=pp2 3 2700419 192887 [(192887,1,2)] (mS p242)
private theorem p290:Nat.Prime 2771729:=pp3 3 2771729 214 110 [(2,1,3),(107,1,2)] (mC p0 (mS p27))
private theorem p291:Nat.Prime 2828597:=pp2 3 2828597 41597 [(41597,1,2)] (mS p194)
private theorem p292:Nat.Prime 3153571:=pp3 3 3153571 210 105 [(2,1,2),(3,1,2),(5,1,2),(7,1,2)] (mC p0 (mC p1 (mC p2 (mS p3))))
private theorem p293:Nat.Prime 3194377:=pp3 3 3194377 167 87 [(167,1,2)] (mS p37)
private theorem p294:Nat.Prime 3570817:=pp3 3 3570817 192 164 [(2,6,5),(3,1,2)] (mC p0 (mS p1))
private theorem p295:Nat.Prime 3575609:=pp2 3 3575609 446951 [(446951,1,2)] (mS p256)
private theorem p296:Nat.Prime 3586859:=pp3 3 3586859 209 15 [(11,1,2),(19,1,2)] (mC p4 (mS p7))
private theorem p297:Nat.Prime 3629159:=pp3 3 3629159 194 80 [(2,1,7),(97,1,2)] (mC p0 (mS p24))
private theorem p298:Nat.Prime 4002577:=pp3 3 4002577 244 53 [(2,2,5),(61,1,2)] (mC p0 (mS p17))
private theorem p299:Nat.Prime 4891729:=pp3 3 4891729 223 79 [(223,1,2)] (mS p43)
private theorem p300:Nat.Prime 5143097:=pp2 3 5143097 91841 [(91841,1,2)] (mS p218)
private theorem p301:Nat.Prime 5262091:=pp2 3 5262091 175403 [(175403,1,2)] (mS p233)
private theorem p302:Nat.Prime 5283001:=pp3 3 5283001 200 0 [(2,3,7),(5,2,3)] (mC p0 (mS p2))
private theorem p303:Nat.Prime 5285201:=pp3 3 5285201 200 12 [(2,3,3),(5,2,2)] (mC p0 (mS p2))
private theorem p304:Nat.Prime 5400839:=pp2 3 5400839 2700419 [(2700419,1,2)] (mS p289)
private theorem p305:Nat.Prime 5733209:=pp2 3 5733209 55127 [(55127,1,2)] (mS p205)
private theorem p306:Nat.Prime 6039227:=pp2 3 6039227 158927 [(158927,1,2)] (mS p229)
private theorem p307:Nat.Prime 6815719:=pp3 3 6815719 378 264 [(2,1,3),(3,3,2),(7,1,2)] (mC p0 (mC p1 (mS p3)))
private theorem p308:Nat.Prime 7258319:=pp2 3 7258319 3629159 [(3629159,1,2)] (mS p297)
private theorem p309:Nat.Prime 7394873:=pp2 3 7394873 924359 [(924359,1,2)] (mS p270)
private theorem p310:Nat.Prime 7495841:=pp3 3 7495841 352 174 [(2,5,3),(11,1,2)] (mC p0 (mS p4))
private theorem p311:Nat.Prime 7650919:=pp3 3 7650919 198 13 [(2,1,3),(3,2,2),(11,1,2)] (mC p0 (mC p1 (mS p4)))
private theorem p312:Nat.Prime 7974601:=pp3 3 7974601 200 67 [(2,3,7),(5,2,3)] (mC p0 (mS p2))
private theorem p313:Nat.Prime 8132503:=pp3 3 8132503 227 185 [(227,1,2)] (mS p44)
private theorem p314:Nat.Prime 8256449:=pp3 3 8256449 368 355 [(2,4,3),(23,1,2)] (mC p0 (mS p8))
private theorem p315:Nat.Prime 9211171:=pp3 3 9211171 479 68 [(479,1,2)] (mS p68)
private theorem p316:Nat.Prime 9327151:=pp3 3 9327151 405 349 [(3,4,3),(5,1,3)] (mC p1 (mS p2))
private theorem p317:Nat.Prime 9384923:=pp3 3 9384923 1247 43 [(29,1,2),(43,1,2)] (mC p9 (mS p13))
private theorem p318:Nat.Prime 9868181:=pp2 3 9868181 70487 [(70487,1,2)] (mS p211)
private theorem p319:Nat.Prime 11466419:=pp2 3 11466419 5733209 [(5733209,1,2)] (mS p305)
private theorem p320:Nat.Prime 12585557:=pp3 3 12585557 388 232 [(2,2,2),(97,1,2)] (mC p0 (mS p24))
private theorem p321:Nat.Prime 12652987:=pp3 3 12652987 366 165 [(2,1,2),(3,1,2),(61,1,2)] (mC p0 (mC p1 (mS p17)))
private theorem p322:Nat.Prime 12882619:=pp3 3 12882619 378 57 [(2,1,2),(3,3,2),(7,1,2)] (mC p0 (mC p1 (mS p3)))
private theorem p323:Nat.Prime 14383813:=pp2 3 14383813 1198651 [(1198651,1,2)] (mS p277)
private theorem p324:Nat.Prime 14517749:=pp3 3 14517749 266 38 [(2,1,2),(7,1,2),(19,1,2)] (mC p0 (mC p3 (mS p7)))
private theorem p325:Nat.Prime 14653127:=pp3 3 14653127 1399 680 [(1399,1,2)] (mS p98)
private theorem p326:Nat.Prime 15033677:=pp2 3 15033677 536917 [(536917,1,2)] (mS p262)
private theorem p327:Nat.Prime 18263761:=pp2 4 18263761 76099 [(76099,1,2)] (mS p212)
private theorem p328:Nat.Prime 18521311:=pp3 4 18521311 307 155 [(307,1,2)] (mS p54)
private theorem p329:Nat.Prime 19038731:=pp2 4 19038731 1903873 [(1903873,1,2)] (mS p283)
private theorem p330:Nat.Prime 20194061:=pp3 4 20194061 530 471 [(2,1,2),(5,1,5),(53,1,2)] (mC p0 (mC p2 (mS p15)))
private theorem p331:Nat.Prime 20488823:=pp3 4 20488823 2273 2194 [(2273,1,2)] (mS p121)
private theorem p332:Nat.Prime 23185237:=pp3 4 23185237 444 270 [(2,2,2),(3,1,2),(37,1,2)] (mC p0 (mC p1 (mS p11)))
private theorem p333:Nat.Prime 28766327:=pp2 4 28766327 463973 [(463973,1,2)] (mS p257)
private theorem p334:Nat.Prime 29078971:=pp3 4 29078971 534 520 [(2,1,2),(3,1,2),(89,1,2)] (mC p0 (mC p1 (mS p23)))
private theorem p335:Nat.Prime 30373477:=pp3 4 30373477 532 167 [(2,2,2),(7,1,2),(19,1,2)] (mC p0 (mC p3 (mS p7)))
private theorem p336:Nat.Prime 30941821:=pp3 4 30941821 315 260 [(3,2,2),(5,1,2),(7,1,2)] (mC p1 (mC p2 (mS p3)))
private theorem p337:Nat.Prime 37043267:=pp3 4 37043267 377 235 [(13,1,3),(29,1,2)] (mC p5 (mS p9))
private theorem p338:Nat.Prime 37255571:=pp2 4 37255571 338687 [(338687,1,2)] (mS p251)
private theorem p339:Nat.Prime 42975923:=pp2 4 42975923 1953451 [(1953451,1,2)] (mS p284)
private theorem p340:Nat.Prime 55225361:=pp3 4 55225361 656 215 [(2,4,3),(41,1,2)] (mC p0 (mS p12))
private theorem p341:Nat.Prime 55455839:=pp2 4 55455839 894449 [(894449,1,2)] (mS p269)
private theorem p342:Nat.Prime 57535253:=pp2 4 57535253 14383813 [(14383813,1,2)] (mS p323)
private theorem p343:Nat.Prime 58066553:=pp2 4 58066553 7258319 [(7258319,1,2)] (mS p308)
private theorem p344:Nat.Prime 64980527:=pp3 4 64980527 403 12 [(13,1,2),(31,1,2)] (mC p5 (mS p10))
private theorem p345:Nat.Prime 69638521:=pp3 4 69638521 420 323 [(2,2,11),(3,1,2),(5,1,2),(7,1,2)] (mC p0 (mC p1 (mC p2 (mS p3))))
private theorem p346:Nat.Prime 71215511:=pp3 4 71215511 433 360 [(433,1,2)] (mS p65)
private theorem p347:Nat.Prime 72245137:=pp2 4 72245137 1505107 [(1505107,1,2)] (mS p281)
private theorem p348:Nat.Prime 76175597:=pp2 4 76175597 388651 [(388651,1,2)] (mS p252)
private theorem p349:Nat.Prime 80753711:=pp3 4 80753711 2269 1554 [(2269,1,2)] (mS p120)
private theorem p350:Nat.Prime 85084381:=pp2 4 85084381 472691 [(472691,1,2)] (mS p258)
private theorem p351:Nat.Prime 89793427:=pp3 4 89793427 786 269 [(2,1,2),(3,1,3),(131,1,2)] (mC p0 (mC p1 (mS p31)))
private theorem p352:Nat.Prime 95695213:=pp2 4 95695213 7974601 [(7974601,1,2)] (mS p312)
private theorem p353:Nat.Prime 108156173:=pp2 4 108156173 443263 [(443263,1,2)] (mS p254)
private theorem p354:Nat.Prime 109329257:=pp3 4 109329257 947 860 [(947,1,2)] (mS p87)
private theorem p355:Nat.Prime 110095507:=pp3 4 110095507 711 558 [(3,2,5),(79,1,2)] (mC p1 (mS p21))
private theorem p356:Nat.Prime 110911679:=pp2 4 110911679 55455839 [(55455839,1,2)] (mS p341)
private theorem p357:Nat.Prime 111238681:=pp3 4 111238681 840 546 [(2,3,13),(3,1,2),(5,1,2),(7,1,3)] (mC p0 (mC p1 (mC p2 (mS p3))))
private theorem p358:Nat.Prime 122932939:=pp2 4 122932939 20488823 [(20488823,1,2)] (mS p331)
private theorem p359:Nat.Prime 137974667:=pp3 4 137974667 7129 5095 [(7129,1,2)] (mS p157)
private theorem p360:Nat.Prime 150427999:=pp3 4 150427999 603 425 [(3,2,2),(67,1,2)] (mC p1 (mS p18))
private theorem p361:Nat.Prime 164669369:=pp3 4 164669369 698 689 [(2,1,3),(349,1,2)] (mC p0 (mS p59))
private theorem p362:Nat.Prime 166600517:=pp2 4 166600517 682789 [(682789,1,2)] (mS p265)
private theorem p363:Nat.Prime 168320219:=pp2 4 168320219 7650919 [(7650919,1,2)] (mS p311)
private theorem p364:Nat.Prime 171619057:=pp3 4 171619057 1008 912 [(2,4,5),(3,2,2),(7,1,2)] (mC p0 (mC p1 (mS p3)))
private theorem p365:Nat.Prime 191873821:=pp3 4 191873821 690 0 [(2,1,2),(3,1,3),(5,1,2),(23,1,2)] (mC p0 (mC p1 (mC p2 (mS p8))))
private theorem p366:Nat.Prime 221823359:=pp2 4 221823359 110911679 [(110911679,1,2)] (mS p356)
private theorem p367:Nat.Prime 233858717:=pp3 4 233858717 1202 1035 [(2,1,2),(601,1,2)] (mC p0 (mS p74))
private theorem p368:Nat.Prime 249048973:=pp3 4 249048973 639 594 [(3,2,2),(71,1,2)] (mC p1 (mS p19))
private theorem p369:Nat.Prime 265371653:=pp3 4 265371653 1274 635 [(2,1,2),(7,2,2),(13,1,2)] (mC p0 (mC p3 (mS p5)))
private theorem p370:Nat.Prime 271075291:=pp3 4 271075291 1259 0 [(1259,1,2)] (mS p95)
private theorem p371:Nat.Prime 277527949:=pp3 4 277527949 948 766 [(2,2,2),(3,1,2),(79,1,2)] (mC p0 (mC p1 (mS p21)))
private theorem p372:Nat.Prime 360841073:=pp3 4 360841073 1048 568 [(2,3,3),(131,1,2)] (mC p0 (mS p31))
private theorem p373:Nat.Prime 369214847:=pp3 4 369214847 1001 476 [(7,1,3),(11,1,2),(13,1,2)] (mC p3 (mC p4 (mS p5)))
private theorem p374:Nat.Prime 377738401:=pp3 4 377738401 800 166 [(2,5,7),(5,2,3)] (mC p0 (mS p2))
private theorem p375:Nat.Prime 380774621:=pp2 4 380774621 19038731 [(19038731,1,2)] (mS p329)
private theorem p376:Nat.Prime 418137887:=pp3 4 418137887 12283 9475 [(71,1,2),(173,1,2)] (mC p19 (mS p38))
private theorem p377:Nat.Prime 465322271:=pp3 4 465322271 1979 1607 [(1979,1,2)] (mS p114)
private theorem p378:Nat.Prime 470419627:=pp3 4 470419627 3127 341 [(53,1,2),(59,1,2)] (mC p15 (mS p16))
private theorem p379:Nat.Prime 544570501:=pp3 4 544570501 1500 35 [(2,2,2),(3,1,2),(5,3,2)] (mC p0 (mC p1 (mS p2)))
private theorem p380:Nat.Prime 589354193:=pp2 4 589354193 5262091 [(5262091,1,2)] (mS p301)
private theorem p381:Nat.Prime 639939581:=pp3 4 639939581 1610 1417 [(2,1,2),(5,1,2),(7,1,2),(23,1,2)] (mC p0 (mC p2 (mC p3 (mS p8))))
private theorem p382:Nat.Prime 655975543:=pp2 4 655975543 109329257 [(109329257,1,2)] (mS p354)
private theorem p383:Nat.Prime 666778807:=pp2 4 666778807 37043267 [(37043267,1,2)] (mS p337)
private theorem p384:Nat.Prime 696798637:=pp2 4 696798637 58066553 [(58066553,1,2)] (mS p343)
private theorem p385:Nat.Prime 773600173:=pp3 4 773600173 996 821 [(2,2,2),(3,1,2),(83,1,5)] (mC p0 (mC p1 (mS p22)))
private theorem p386:Nat.Prime 822223627:=pp3 4 822223627 3871 3371 [(7,2,2),(79,1,2)] (mC p3 (mS p21))
private theorem p387:Nat.Prime 864328463:=pp3 4 864328463 11521 5895 [(41,1,2),(281,1,2)] (mC p12 (mS p51))
private theorem p388:Nat.Prime 1084324513:=pp3 4 1084324513 1104 719 [(2,4,5),(3,1,2),(23,1,2)] (mC p0 (mC p1 (mS p8)))
private theorem p389:Nat.Prime 1217580811:=pp3 4 1217580811 1310 658 [(2,1,2),(5,1,2),(131,1,2)] (mC p0 (mC p2 (mS p31)))
private theorem p390:Nat.Prime 1229329391:=pp2 4 1229329391 122932939 [(122932939,1,2)] (mS p358)
private theorem p391:Nat.Prime 1366463149:=pp2 4 1366463149 2422807 [(2422807,1,2)] (mS p288)
private theorem p392:Nat.Prime 1429939603:=pp3 4 1429939603 2457 2133 [(3,3,3),(7,1,2),(13,1,2)] (mC p1 (mC p3 (mS p5)))
private theorem p393:Nat.Prime 1442388091:=pp3 4 1442388091 1430 510 [(2,1,2),(5,1,2),(11,1,2),(13,1,2)] (mC p0 (mC p2 (mC p4 (mS p5))))
private theorem p394:Nat.Prime 1663187861:=pp2 4 1663187861 4891729 [(4891729,1,2)] (mS p299)
private theorem p395:Nat.Prime 1728656927:=pp2 4 1728656927 864328463 [(864328463,1,2)] (mS p387)
private theorem p396:Nat.Prime 1806162979:=pp3 4 1806162979 1866 1344 [(2,1,2),(3,1,3),(311,1,2)] (mC p0 (mC p1 (mS p55)))
private theorem p397:Nat.Prime 1850671469:=pp3 4 1850671469 1361 134 [(1361,1,2)] (mS p97)
private theorem p398:Nat.Prime 2152233121:=pp3 4 2152233121 2062 385 [(2,1,7),(1031,1,2)] (mC p0 (mS p90))
private theorem p399:Nat.Prime 2195062489:=pp3 4 2195062489 1992 359 [(2,3,19),(3,1,5),(83,1,2)] (mC p0 (mC p1 (mS p22)))
private theorem p400:Nat.Prime 2397284041:=pp3 4 2397284041 2572 1005 [(2,2,7),(643,1,2)] (mC p0 (mS p77))
private theorem p401:Nat.Prime 2667115229:=pp2 4 2667115229 666778807 [(666778807,1,2)] (mS p383)
private theorem p402:Nat.Prime 2667508331:=pp3 4 2667508331 3155 3100 [(5,1,2),(631,1,2)] (mC p2 (mS p75))
private theorem p403:Nat.Prime 2927460383:=pp3 4 2927460383 3311 120 [(7,1,2),(11,1,2),(43,1,2)] (mC p3 (mC p4 (mS p13)))
private theorem p404:Nat.Prime 3030155147:=pp3 4 3030155147 29149 16506 [(103,1,2),(283,1,2)] (mC p26 (mS p52))
private theorem p405:Nat.Prime 3430982909:=pp3 4 3430982909 2108 218 [(2,2,2),(17,1,2),(31,1,2)] (mC p0 (mC p6 (mS p10)))
private theorem p406:Nat.Prime 4321646237:=pp2 5 4321646237 37255571 [(37255571,1,2)] (mS p338)
private theorem p407:Nat.Prime 4869325001:=pp3 5 4869325001 3125 1933 [(5,5,2)] (mS p2)
private theorem p408:Nat.Prime 5540397761:=pp3 5 5540397761 2368 91 [(2,6,3),(37,1,3)] (mC p0 (mS p11))
private theorem p409:Nat.Prime 5677979089:=pp2 5 5677979089 5143097 [(5143097,1,2)] (mS p300)
private theorem p410:Nat.Prime 5791935967:=pp3 5 5791935967 4969 2867 [(4969,1,2)] (mS p151)
private theorem p411:Nat.Prime 5854920767:=pp2 5 5854920767 2927460383 [(2927460383,1,2)] (mS p403)
private theorem p412:Nat.Prime 6595103561:=pp3 5 6595103561 2980 1961 [(2,2,3),(5,1,2),(149,1,2)] (mC p0 (mC p2 (mS p34)))
private theorem p413:Nat.Prime 6917214349:=pp3 5 6917214349 3564 2040 [(2,2,2),(3,4,2),(11,1,2)] (mC p0 (mC p1 (mS p4)))
private theorem p414:Nat.Prime 7375976347:=pp2 5 7375976347 1229329391 [(1229329391,1,2)] (mS p390)
private theorem p415:Nat.Prime 8899478111:=pp3 5 8899478111 2455 1459 [(5,1,2),(491,1,2)] (mC p2 (mS p70))
private theorem p416:Nat.Prime 9886780061:=pp2 5 9886780061 9327151 [(9327151,1,2)] (mS p316)
private theorem p417:Nat.Prime 12978867607:=pp2 5 12978867607 14517749 [(14517749,1,2)] (mS p324)
private theorem p418:Nat.Prime 13096088153:=pp2 5 13096088153 233858717 [(233858717,1,2)] (mS p367)
private theorem p419:Nat.Prime 14095915133:=pp2 5 14095915133 271075291 [(271075291,1,2)] (mS p370)
private theorem p420:Nat.Prime 15817203599:=pp3 5 15817203599 2807 1261 [(7,1,3),(401,1,2)] (mC p3 (mS p63))
private theorem p421:Nat.Prime 16704564781:=pp2 5 16704564781 14653127 [(14653127,1,2)] (mS p325)
private theorem p422:Nat.Prime 22879033649:=pp2 5 22879033649 1429939603 [(1429939603,1,2)] (mS p392)
private theorem p423:Nat.Prime 25385185093:=pp3 5 25385185093 3158 1259 [(2,1,2),(1579,1,2)] (mC p0 (mS p106))
private theorem p424:Nat.Prime 28433993347:=pp3 5 28433993347 6849 1058 [(3,2,2),(761,1,2)] (mC p1 (mS p81))
private theorem p425:Nat.Prime 31732538003:=pp2 5 31732538003 1442388091 [(1442388091,1,2)] (mS p393)
private theorem p426:Nat.Prime 38503597589:=pp2 5 38503597589 108156173 [(108156173,1,2)] (mS p353)
private theorem p427:Nat.Prime 53396868667:=pp2 5 53396868667 8899478111 [(8899478111,1,2)] (mS p415)
private theorem p428:Nat.Prime 54231622013:=pp2 5 54231622013 171619057 [(171619057,1,2)] (mS p364)
private theorem p429:Nat.Prime 68279642329:=pp3 5 68279642329 5892 4861 [(2,2,7),(3,1,3),(491,1,2)] (mC p0 (mC p1 (mS p70)))
private theorem p430:Nat.Prime 111619871749:=pp3 5 111619871749 6804 584 [(2,2,2),(3,5,2),(7,1,2)] (mC p0 (mC p1 (mS p3)))
private theorem p431:Nat.Prime 184335990737:=pp3 5 184335990737 7792 560 [(2,4,3),(487,1,2)] (mC p0 (mS p69))
set_option maxRecDepth 16384 in
private theorem p432:Nat.Prime 205618295339:=pl2 40 5 205618295339 380774621 5 21 [(380774621,1)] (mS p375)
private theorem p433:Nat.Prime 205887993019:=pp3 5 205887993019 6927 5702 [(3,1,2),(2309,1,2)] (mC p1 (mS p123))
private theorem p434:Nat.Prime 249947761853:=pp3 5 249947761853 10082 9929 [(2,1,2),(71,2,2)] (mC p0 (mS p19))
private theorem p435:Nat.Prime 281441357903:=pp3 5 281441357903 17077 1419 [(17077,1,2)] (mS p175)
private theorem p436:Nat.Prime 329322787163:=pp2 5 329322787163 5677979089 [(5677979089,1,2)] (mS p409)
private theorem p437:Nat.Prime 365122086851:=pp3 5 365122086851 8254 2584 [(2,1,2),(4127,1,2)] (mC p0 (mS p144))
private theorem p438:Nat.Prime 479002122821:=pp3 5 479002122821 9860 0 [(2,2,2),(5,1,2),(17,1,2),(29,1,2)] (mC p0 (mC p2 (mC p6 (mS p9))))
private theorem p439:Nat.Prime 513067543249:=pp2 5 513067543249 822223627 [(822223627,1,2)] (mS p386)
private theorem p440:Nat.Prime 592796316517:=pp3 5 592796316517 10212 3982 [(2,2,2),(3,1,2),(23,1,2),(37,1,2)] (mC p0 (mC p1 (mC p8 (mS p11))))
private theorem p441:Nat.Prime 1240531601279:=pp2 6 1240531601279 544570501 [(544570501,1,2)] (mS p379)
private theorem p442:Nat.Prime 1278599344801:=pp3 6 1278599344801 19672 19283 [(2,3,19),(2459,1,2)] (mC p0 (mS p128))
private theorem p443:Nat.Prime 1307811963937:=pp2 6 1307811963937 191873821 [(191873821,1,2)] (mS p365)
private theorem p444:Nat.Prime 1437201889703:=pp3 6 1437201889703 13582 12879 [(2,1,5),(6791,1,2)] (mC p0 (mS p156))
private theorem p445:Nat.Prime 1742746606151:=pp3 6 1742746606151 16894 2956 [(2,1,11),(8447,1,2)] (mC p0 (mS p166))
private theorem p446:Nat.Prime 1892765434069:=pp3 6 1892765434069 18747 11048 [(3,2,2),(2083,1,2)] (mC p1 (mS p116))
private theorem p447:Nat.Prime 2742923134207:=pp3 6 2742923134207 17937 6910 [(3,2,2),(1993,1,2)] (mC p1 (mS p115))
private theorem p448:Nat.Prime 2985990042883:=pp3 6 2985990042883 15162 15003 [(2,1,2),(3,1,2),(7,1,2),(19,2,2)] (mC p0 (mC p1 (mC p3 (mS p7))))
private theorem p449:Nat.Prime 3206038237091:=pp3 6 3206038237091 25870 11506 [(2,1,2),(5,1,2),(13,1,2),(199,1,2)] (mC p0 (mC p2 (mC p5 (mS p41))))
private theorem p450:Nat.Prime 3384129315529:=pp3 6 3384129315529 18408 17851 [(2,3,11),(3,1,2),(13,1,2),(59,1,2)] (mC p0 (mC p1 (mC p5 (mS p16))))
private theorem p451:Nat.Prime 3465677142061:=pp3 6 3465677142061 29332 4157 [(2,2,2),(7333,1,2)] (mC p0 (mS p159))
private theorem p452:Nat.Prime 4080110271481:=pp3 6 4080110271481 24840 13566 [(2,3,7),(3,3,3),(5,1,2),(23,1,2)] (mC p0 (mC p1 (mC p2 (mS p8))))
private theorem p453:Nat.Prime 5407923481981:=pp3 6 5407923481981 29388 19816 [(2,2,2),(3,1,3),(31,1,2),(79,1,2)] (mC p0 (mC p1 (mC p10 (mS p21))))
private theorem p454:Nat.Prime 5873976237947:=pp2 6 5873976237947 1728656927 [(1728656927,1,2)] (mS p395)
private theorem p455:Nat.Prime 6307983771751:=pp3 6 6307983771751 27250 24142 [(2,1,3),(5,3,2),(109,1,2)] (mC p0 (mC p2 (mS p28)))
private theorem p456:Nat.Prime 7780044377491:=pp3 6 7780044377491 30018 3888 [(2,1,2),(3,1,5),(5003,1,2)] (mC p0 (mC p1 (mS p153)))
private theorem p457:Nat.Prime 8401232099749:=pp3 6 8401232099749 25926 23448 [(2,1,2),(3,1,2),(29,1,2),(149,1,2)] (mC p0 (mC p1 (mC p9 (mS p34))))
private theorem p458:Nat.Prime 8683115362477:=pp3 6 8683115362477 24844 0 [(2,2,2),(6211,1,2)] (mC p0 (mS p155))
set_option maxRecDepth 16384 in
private theorem p459:Nat.Prime 8754429305437:=pl3 48 5 8754429305437 228367 3 5 197625 30742 [(23,1),(9929,1)] (mC p8 (mS p171))
private theorem p460:Nat.Prime 8814537937571:=pp2 6 8814537937571 28433993347 [(28433993347,1,2)] (mS p424)
private theorem p461:Nat.Prime 10198838028209:=pp3 6 10198838028209 25072 13858 [(2,4,3),(1567,1,2)] (mC p0 (mS p105))
private theorem p462:Nat.Prime 10266058889641:=pp3 6 10266058889641 24984 18469 [(2,3,17),(3,2,3),(347,1,2)] (mC p0 (mC p1 (mS p58)))
private theorem p463:Nat.Prime 10284971305201:=pp3 6 10284971305201 25700 18734 [(2,2,7),(5,2,2),(257,1,2)] (mC p0 (mC p2 (mS p49)))
private theorem p464:Nat.Prime 10342472900899:=pp3 6 10342472900899 1866299 1809103 [(1061,1,2),(1759,1,2)] (mC p93 (mS p109))
private theorem p465:Nat.Prime 13993255110397:=pp3 6 13993255110397 32548 0 [(2,2,2),(79,1,2),(103,1,2)] (mC p0 (mC p21 (mS p26)))
private theorem p466:Nat.Prime 15590082137099:=pp2 6 15590082137099 14095915133 [(14095915133,1,2)] (mS p419)
private theorem p467:Nat.Prime 18007572227419:=pp3 6 18007572227419 34119 327 [(3,2,2),(17,1,2),(223,1,2)] (mC p1 (mC p6 (mS p43)))
private theorem p468:Nat.Prime 21618749472959:=pp2 6 21618749472959 6595103561 [(6595103561,1,2)] (mS p412)
private theorem p469:Nat.Prime 24757495015969:=pp3 6 24757495015969 41184 21861 [(2,5,29),(3,2,3),(11,1,2),(13,1,2)] (mC p0 (mC p1 (mC p4 (mS p5))))
private theorem p470:Nat.Prime 25094825071697:=pp3 6 25094825071697 46649 40284 [(46649,1,2)] (mS p195)
private theorem p471:Nat.Prime 27528070869979:=pp3 6 27528070869979 52934 21550 [(2,1,2),(7,1,2),(19,1,2),(199,1,2)] (mC p0 (mC p3 (mC p7 (mS p41))))
private theorem p472:Nat.Prime 43082132989537:=pp2 6 43082132989537 5540397761 [(5540397761,1,2)] (mS p408)
private theorem p473:Nat.Prime 48990248775583:=pp3 6 48990248775583 4065707 3918211 [(1699,1,2),(2393,1,2)] (mC p108 (mS p126))
private theorem p474:Nat.Prime 50047868389261:=pp3 6 50047868389261 53233 18205 [(53233,1,2)] (mS p204)
private theorem p475:Nat.Prime 63559486885981:=pp3 6 63559486885981 49740 13873 [(2,2,2),(3,1,5),(5,1,7),(829,1,2)] (mC p0 (mC p1 (mC p2 (mS p85))))
private theorem p476:Nat.Prime 82301144079827:=pp2 6 82301144079827 7375976347 [(7375976347,1,2)] (mS p414)
private theorem p477:Nat.Prime 85125974270347:=pp2 6 85125974270347 205618295339 [(205618295339,1,2)] (mS p432)
private theorem p478:Nat.Prime 122644500914321:=pp3 6 122644500914321 51920 29897 [(2,4,3),(5,1,3),(11,1,2),(59,1,2)] (mC p0 (mC p2 (mC p4 (mS p16))))
private theorem p479:Nat.Prime 149468996529113:=pp2 6 149468996529113 1437201889703 [(1437201889703,1,2)] (mS p444)
private theorem p480:Nat.Prime 293941492653499:=pp2 7 293941492653499 48990248775583 [(48990248775583,1,2)] (mS p473)
private theorem p481:Nat.Prime 296610817020641:=pp3 7 296610817020641 120592 28236 [(2,4,3),(7537,1,2)] (mC p0 (mS p161))
private theorem p482:Nat.Prime 517253561781461:=pp3 7 517253561781461 158020 116092 [(2,2,2),(5,1,2),(7901,1,2)] (mC p0 (mC p2 (mS p163)))
private theorem p483:Nat.Prime 818270337447469:=pp3 7 818270337447469 144658 23668 [(2,1,2),(151,1,2),(479,1,2)] (mC p0 (mC p35 (mS p68)))
private theorem p484:Nat.Prime 905792771637977:=pp2 7 905792771637977 592796316517 [(592796316517,1,2)] (mS p440)
private theorem p485:Nat.Prime 930822561080911:=pp2 7 930822561080911 10342472900899 [(10342472900899,1,2)] (mS p464)
private theorem p486:Nat.Prime 956960280446321:=pp3 7 956960280446321 116720 5696 [(2,4,3),(5,1,2),(1459,1,2)] (mC p0 (mC p2 (mS p102)))
private theorem p487:Nat.Prime 963213680585899:=pp2 7 963213680585899 12978867607 [(12978867607,1,2)] (mS p417)
private theorem p488:Nat.Prime 1819422857688389:=pp3 7 1819422857688389 917603 777115 [(229,1,2),(4007,1,2)] (mC p45 (mS p142))
private theorem p489:Nat.Prime 1873547303035411:=pp3 7 1873547303035411 133290 76076 [(2,1,2),(3,2,2),(5,1,2),(1481,1,2)] (mC p0 (mC p1 (mC p2 (mS p103))))
private theorem p490:Nat.Prime 2072557768632097:=pp3 7 2072557768632097 180384 139588 [(2,5,5),(3,1,3),(1879,1,2)] (mC p0 (mC p1 (mS p110)))
private theorem p491:Nat.Prime 2286358742892451:=pp3 7 2286358742892451 416575 92820 [(5,2,2),(19,1,2),(877,1,2)] (mC p2 (mC p7 (mS p86)))
private theorem p492:Nat.Prime 2809064106929603:=pp3 7 2809064106929603 256258 166960 [(2,1,2),(17,1,2),(7537,1,2)] (mC p0 (mC p6 (mS p161)))
private theorem p493:Nat.Prime 3046291895222203:=pp3 7 3046291895222203 242898 135412 [(2,1,2),(3,1,2),(40483,1,2)] (mC p0 (mC p1 (mS p193)))
private theorem p494:Nat.Prime 3273081349789877:=pp2 7 3273081349789877 818270337447469 [(818270337447469,1,2)] (mS p483)
private theorem p495:Nat.Prime 3459319798956457:=pp2 7 3459319798956457 68279642329 [(68279642329,1,2)] (mS p429)
private theorem p496:Nat.Prime 3513244903477697:=pp3 7 3513244903477697 188984 3999 [(2,3,3),(23623,1,2)] (mC p0 (mS p182))
private theorem p497:Nat.Prime 4484069895873391:=pp2 7 4484069895873391 149468996529113 [(149468996529113,1,2)] (mS p479)
private theorem p498:Nat.Prime 6206884948160521:=pp3 7 6206884948160521 195240 122570 [(2,3,23),(3,1,2),(5,1,2),(1627,1,2)] (mC p0 (mC p1 (mC p2 (mS p107))))
private theorem p499:Nat.Prime 8094537060345187:=pp2 7 8094537060345187 122644500914321 [(122644500914321,1,2)] (mS p478)
private theorem p500:Nat.Prime 8876036651608543:=pp2 7 8876036651608543 1278599344801 [(1278599344801,1,2)] (mS p442)
private theorem p501:Nat.Prime 10007097321731681:=pp3 7 10007097321731681 338656 17114 [(2,5,3),(19,1,2),(557,1,2)] (mC p0 (mC p7 (mS p72)))
private theorem p502:Nat.Prime 21665812780243669:=pp3 7 21665812780243669 451772 0 [(2,2,2),(53,1,2),(2131,1,2)] (mC p0 (mC p15 (mS p117)))
private theorem p503:Nat.Prime 34925132342558683:=pp2 7 34925132342558683 10266058889641 [(10266058889641,1,2)] (mS p462)
private theorem p504:Nat.Prime 35543921305575281:=pp3 7 35543921305575281 605488 265596 [(2,4,3),(13,1,2),(41,1,2),(71,1,2)] (mC p0 (mC p5 (mC p12 (mS p19))))
private theorem p505:Nat.Prime 61120051866785381:=pp2 7 61120051866785381 4080110271481 [(4080110271481,1,2)] (mS p452)
private theorem p506:Nat.Prime 68090219799661289:=pp2 7 68090219799661289 513067543249 [(513067543249,1,2)] (mS p439)
set_option maxRecDepth 16384 in
private theorem p507:Nat.Prime 75486051982354207:=pl2 64 5 75486051982354207 329322787163 3 5 [(329322787163,1)] (mS p436)
private theorem p508:Nat.Prime 79874274562601599:=pp2 8 79874274562601599 43082132989537 [(43082132989537,1,2)] (mS p472)
private theorem p509:Nat.Prime 89831888335472531:=pp3 8 89831888335472531 890614 413052 [(2,1,2),(445307,1,2)] (mC p0 (mS p255))
private theorem p510:Nat.Prime 125553957084454949:=pp2 8 125553957084454949 4484069895873391 [(4484069895873391,1,2)] (mS p497)
set_option maxRecDepth 16384 in
private theorem p511:Nat.Prime 150972103964708413:=pl2 64 6 150972103964708413 75486051982354207 3 5 [(75486051982354207,1)] (mS p507)
private theorem p512:Nat.Prime 284351370444602249:=pp2 8 284351370444602249 35543921305575281 [(35543921305575281,1,2)] (mS p504)
set_option maxRecDepth 16384 in
private theorem p513:Nat.Prime 298448318683021967:=pl2 64 5 298448318683021967 2072557768632097 3 5 [(2072557768632097,1)] (mS p490)
private theorem p514:Nat.Prime 312426718902130211:=pp3 8 312426718902130211 907165 157974 [(5,1,2),(7,1,2),(25919,1,2)] (mC p2 (mC p3 (mS p185)))
private theorem p515:Nat.Prime 889620051181717907:=pp3 8 889620051181717907 5460137 4959194 [(109,1,2),(50093,1,2)] (mC p28 (mS p201))
private theorem p516:Nat.Prime 973525708476510143:=pp3 8 973525708476510143 7495841 2506895 [(7495841,1,2)] (mS p310)
private theorem p517:Nat.Prime 2606136985899019987:=pp3 8 2606136985899019987 249048973 4298615 [(249048973,1,2)] (mS p368)
private theorem p518:Nat.Prime 4251366228194164907:=pp2 8 4251366228194164907 50047868389261 [(50047868389261,1,2)] (mS p474)
private theorem p519:Nat.Prime 10121152601815297379:=pp3 8 10121152601815297379 2547958 1497362 [(2,1,2),(7,1,2),(181997,1,2)] (mC p0 (mC p3 (mS p238)))
private theorem p520:Nat.Prime 10837848813329644937:=pp3 8 10837848813329644937 4002577 2433706 [(4002577,1,2)] (mS p298)
private theorem p521:Nat.Prime 11682308501718121717:=pp2 8 11682308501718121717 973525708476510143 [(973525708476510143,1,2)] (mS p516)
set_option maxRecDepth 16384 in
private theorem p522:Nat.Prime 14315098668228392861:=pl2 64 7 14315098668228392861 6307983771751 4 12 [(6307983771751,1)] (mS p455)
private theorem p523:Nat.Prime 22002833375811970291:=pp2 9 22002833375811970291 34925132342558683 [(34925132342558683,1,2)] (mS p503)
private theorem p524:Nat.Prime 45246328827330472069:=pp3 9 45246328827330472069 4816842 2253258 [(2,1,2),(3,1,2),(19,1,2),(29,1,2),(31,1,2),(47,1,2)] (mC p0 (mC p1 (mC p7 (mC p9 (mC p10 (mS p14))))))
private theorem p525:Nat.Prime 159426541786732084129:=pp2 9 159426541786732084129 150972103964708413 [(150972103964708413,1,2)] (mS p511)
private theorem p526:Nat.Prime 225067576078891825249:=pp3 9 225067576078891825249 10886872 1495841 [(2,3,7),(113,1,2),(12043,1,2)] (mC p0 (mC p29 (mS p172)))
private theorem p527:Nat.Prime 526878499370466205033:=pp3 9 526878499370466205033 15121464 13974930 [(2,3,5),(3,1,2),(59,2,2),(181,1,2)] (mC p0 (mC p1 (mC p16 (mS p39))))
private theorem p528:Nat.Prime 839803020408926007169:=pp2 9 839803020408926007169 312426718902130211 [(312426718902130211,1,2)] (mS p514)
private theorem p529:Nat.Prime 1402587170238604267699:=pp3 9 1402587170238604267699 61874971 4852074 [(2341,1,2),(26431,1,2)] (mC p124 (mS p186))
private theorem p530:Nat.Prime 1918871877008848053197:=pp3 9 1918871877008848053197 28766327 122712 [(28766327,1,2)] (mS p333)
private theorem p531:Nat.Prime 3854763234072192907859:=pp3 9 3854763234072192907859 1806162979 1149317902 [(1806162979,1,2)] (mS p396)
private theorem p532:Nat.Prime 17946113132843479739819:=pp3 10 17946113132843479739819 70839743 66117360 [(13,1,2),(31,1,2),(175781,1,2)] (mC p5 (mC p10 (mS p235)))
private theorem p533:Nat.Prime 124246414608392617333549:=pp2 10 124246414608392617333549 3046291895222203 [(3046291895222203,1,2)] (mS p493)
private theorem p534:Nat.Prime 145070341746202739094491:=pp2 10 145070341746202739094491 889620051181717907 [(889620051181717907,1,2)] (mS p515)
private theorem p535:Nat.Prime 923462874294235835101601:=pp3 10 923462874294235835101601 106903120 83055088 [(2,4,3),(5,1,2),(19,1,2),(53,1,2),(1327,1,2)] (mC p0 (mC p2 (mC p7 (mC p15 (mS p96)))))
private theorem p536:Nat.Prime 6396996910672569605484503:=pp2 11 6396996910672569605484503 10837848813329644937 [(10837848813329644937,1,2)] (mS p520)
private theorem p537:Nat.Prime 7038451765841971209916897:=pp3 11 7038451765841971209916897 192411616 111654029 [(2,5,5),(1901,1,2),(3163,1,2)] (mC p0 (mC p111 (mS p136)))
set_option maxRecDepth 16384 in
private theorem p538:Nat.Prime 9234628742942358351016009:=pl2 88 7 9234628742942358351016009 923462874294235835101601 9 77 [(923462874294235835101601,1)] (mS p535)
private theorem p539:Nat.Prime 690131124914168391994478951:=pp3 12 690131124914168391994478951 1126835050 482553726 [(2,1,11),(5,2,3),(11,1,2),(1061,1,2),(1931,1,2)] (mC p0 (mC p2 (mC p4 (mC p93 (mS p112)))))
private theorem p540:Nat.Prime 3583073560500197069045827511:=pp2 12 3583073560500197069045827511 225067576078891825249 [(225067576078891825249,1,2)] (mS p526)
set_option maxRecDepth 16384 in
private theorem p541:Nat.Prime 4595944289896596851584297943:=pl2 96 6 4595944289896596851584297943 526878499370466205033 3 5 [(526878499370466205033,1)] (mS p527)
private theorem p542:Nat.Prime 9427796247587971102977309317:=pp2 12 9427796247587971102977309317 15758070341030597 [(95695213,1,2),(164669369,1,2)] (mC p352 (mS p361))
private theorem p543:Nat.Prime 10217855928027057699925889891:=pp3 12 10217855928027057699925889891 26693469889 13579001007 [(9437,1,2),(2828597,1,2)] (mC p169 (mS p291))
private theorem p544:Nat.Prime 27911661539963995413259449977:=pp2 12 27911661539963995413259449977 17946113132843479739819 [(17946113132843479739819,1,2)] (mS p532)
private theorem p545:Nat.Prime 30800599172585344819222662749:=pp2 12 30800599172585344819222662749 14315098668228392861 [(14315098668228392861,1,2)] (mS p522)
private theorem p546:Nat.Prime 1111111111111811111111111111111:=pp2 13 1111111111111811111111111111111 690131124914168391994478951 [(690131124914168391994478951,1,2)] (mS p539)
private theorem p547:Nat.Prime 3363908718829460984020475727917:=pp3 13 3363908718829460984020475727917 19477300004 7456341368 [(2,2,2),(4869325001,1,2)] (mC p0 (mS p407))
private theorem p548:Nat.Prime 11111111111111111011111111111111:=pp2 13 11111111111111111011111111111111 7038451765841971209916897 [(7038451765841971209916897,1,2)] (mS p537)
private theorem p549:Nat.Prime 111111111111111111111111111116111:=pp2 14 111111111111111111111111111116111 3583073560500197069045827511 [(3583073560500197069045827511,1,2)] (mS p540)
private theorem p550:Nat.Prime 111122223333444455556666777778889:=pp2 14 111122223333444455556666777778889 145070341746202739094491 [(145070341746202739094491,1,2)] (mS p534)
private theorem p551:Nat.Prime 294067155116724306366418287751117:=pp3 14 294067155116724306366418287751117 88762601734 2201370070 [(2,1,2),(4729,1,2),(9384923,1,2)] (mC p0 (mC p150 (mS p317)))
private theorem p552:Nat.Prime 1111111111111111111111111111111121:=pp3 14 1111111111111111111111111111111121 136061616560 72669304245 [(2,4,3),(5,1,2),(1543,1,2),(1102249,1,2)] (mC p0 (mC p2 (mC p104 (mS p275))))
private theorem p553:Nat.Prime 1140591334794913927651253551108901:=pp3 14 1140591334794913927651253551108901 264373607275 184467169840 [(5,2,3),(43,1,2),(233,1,2),(1055489,1,2)] (mC p2 (mC p13 (mC p46 (mS p274))))
private theorem p554:Nat.Prime 11111111111111111111111119111111111:=pp3 15 11111111111111111111111119111111111 288502764585 81467406402 [(3,1,2),(5,1,2),(7,1,2),(97,1,3),(149,1,2),(151,1,2),(1259,1,2)] (mC p1 (mC p2 (mC p3 (mC p24 (mC p34 (mC p35 (mS p95)))))))
private theorem p555:Nat.Prime 11708230939000117082308863130780939:=pp2 15 11708230939000117082308863130780939 124246414608392617333549 [(124246414608392617333549,1,2)] (mS p533)
set_option maxRecDepth 16384 in
private theorem p556:Nat.Prime 44419654491633331879462988921560823:=pl2 120 6 44419654491633331879462988921560823 4595944289896596851584297943 3 5 [(4595944289896596851584297943,1)] (mS p541)
private theorem p557:Nat.Prime 67809017202623891853831763723623329:=pp3 15 67809017202623891853831763723623329 804261346790437 646028631648196 [(1256777,1,2),(639939581,1,2)] (mC p278 (mS p381))
private theorem p558:Nat.Prime 111111111111111111111111111111611111:=pp2 15 111111111111111111111111111111611111 10217855928027057699925889891 [(10217855928027057699925889891,1,2)] (mS p543)
private theorem p559:Nat.Prime 607396879194834696939272460018100427:=pp2 15 607396879194834696939272460018100427 9427796247587971102977309317 [(9427796247587971102977309317,1,2)] (mS p542)
set_option maxRecDepth 16384 in
private theorem p560:Nat.Prime 697116305996553661874499285866643293:=pl2 120 6 697116305996553661874499285866643293 30800599172585344819222662749 3 5 [(30800599172585344819222662749,1)] (mS p545)
private theorem p561:Nat.Prime 1111111111111111111111111111151111111:=pp3 15 1111111111111111111111111111151111111 1370559705910 400813768688 [(2,1,13),(5,1,2),(41,1,2),(4217,1,2),(792703,1,2)] (mC p0 (mC p2 (mC p12 (mC p145 (mS p267)))))
private theorem p562:Nat.Prime 2754018578481266576526705313136771027:=pp2 16 2754018578481266576526705313136771027 44419654491633331879462988921560823 [(44419654491633331879462988921560823,1,2)] (mS p556)
set_option maxRecDepth 16384 in
private theorem p563:Nat.Prime 2788465223986214647497997143466573171:=pl2 128 6 2788465223986214647497997143466573171 697116305996553661874499285866643293 4 12 [(697116305996553661874499285866643293,1)] (mS p560)
private theorem p564:Nat.Prime 4525283855361410638832053239292705469:=pp2 16 4525283855361410638832053239292705469 6396996910672569605484503 [(6396996910672569605484503,1,2)] (mS p536)
private theorem p565:Nat.Prime 11111111111111111111111111110111111111:=pp2 16 11111111111111111111111111110111111111 111122223333444455556666777778889 [(111122223333444455556666777778889,1,2)] (mS p550)
private theorem p566:Nat.Prime 14613256181392437241067860496807239613:=pp2 16 14613256181392437241067860496807239613 1140591334794913927651253551108901 [(1140591334794913927651253551108901,1,2)] (mS p553)
set_option maxRecDepth 16384 in
private theorem p567:Nat.Prime 16353817159842803705786711816006347183:=pl2 128 6 16353817159842803705786711816006347183 3363908718829460984020475727917 3 5 [(3363908718829460984020475727917,1)] (mS p547)
private theorem p568:Nat.Prime 37897305880524953481084317715853579969:=pp3 16 37897305880524953481084317715853579969 3438610107072 3050190016078 [(2,6,13),(3,1,3),(7,1,2),(23,1,2),(111238681,1,2)] (mC p0 (mC p1 (mC p3 (mC p8 (mS p357)))))
private theorem p569:Nat.Prime 111111111611111111111111111111111111111:=pp2 16 111111111611111111111111111111111111111 11708230939000117082308863130780939 [(11708230939000117082308863130780939,1,2)] (mS p555)
private theorem p570:Nat.Prime 146099252234807211809728515447512236543:=pp3 16 146099252234807211809728515447512236543 6923790404322 5356559218089 [(2,1,3),(3,1,2),(11,1,2),(8291,1,2),(12652987,1,2)] (mC p0 (mC p1 (mC p4 (mC p165 (mS p321)))))
private theorem p571:Nat.Prime 197742422223653877715057836296879240957:=pp2 16 197742422223653877715057836296879240957 27911661539963995413259449977 [(27911661539963995413259449977,1,2)] (mS p544)
private theorem p572:Nat.Prime 269889763067673875073685892446060236203:=pp3 16 269889763067673875073685892446060236203 6931354284122 6286773905995 [(2,1,2),(3465677142061,1,2)] (mC p0 (mS p451))
private theorem p573:Nat.Prime 1111211111111111111111111111111111111111:=pp3 17 1111211111111111111111111111111111111111 14844392332370 5690201325251 [(2,1,17),(5,1,2),(41,1,2),(83,1,2),(271,1,2),(571,1,2),(2819,1,2)] (mC p0 (mC p2 (mC p12 (mC p22 (mC p50 (mC p73 (mS p133)))))))
set_option maxRecDepth 16384 in
private theorem p574:Nat.Prime 1112059566869310651993496403488431608443:=pl2 136 6 1112059566869310651993496403488431608443 16353817159842803705786711816006347183 3 5 [(16353817159842803705786711816006347183,1)] (mS p567)
private theorem p575:Nat.Prime 1361733068154613658497856758989419358017:=pp3 17 1361733068154613658497856758989419358017 19406210601632 2264624498382 [(2,5,3),(17,1,2),(172079,1,2),(207307,1,2)] (mC p0 (mC p6 (mC p232 (mS p244))))
private theorem p576:Nat.Prime 3002467105881175883043839719118127747379:=pp3 17 3002467105881175883043839719118127747379 16802464199498 9383300867024 [(2,1,2),(8401232099749,1,2)] (mC p0 (mS p457))
private theorem p577:Nat.Prime 3978199468353423240641285754067708954927:=pp3 17 3978199468353423240641285754067708954927 20084626824978 1419818780439 [(2,1,3),(3,1,7),(239,1,2),(76603,1,2),(182839,1,2)] (mC p0 (mC p1 (mC p47 (mC p213 (mS p239)))))
private theorem p578:Nat.Prime 11111114111111111111111111111111111111111:=pp3 17 11111114111111111111111111111111111111111 36407745127582 13620584165191 [(2,1,11),(19,1,2),(29,1,2),(71,1,2),(465322271,1,2)] (mC p0 (mC p7 (mC p9 (mC p19 (mS p377)))))
private theorem p579:Nat.Prime 17005848311234233483494973921531614722303:=pp2 17 17005848311234233483494973921531614722303 197742422223653877715057836296879240957 [(197742422223653877715057836296879240957,1,2)] (mS p571)
private theorem p580:Nat.Prime 60485090425210185689227605395270065928803:=pp2 17 60485090425210185689227605395270065928803 146099252234807211809728515447512236543 [(146099252234807211809728515447512236543,1,2)] (mS p570)
private theorem p581:Nat.Prime 111111111111111111111101111111111111111111:=pp2 18 111111111111111111111101111111111111111111 607396879194834696939272460018100427 [(607396879194834696939272460018100427,1,2)] (mS p559)
private theorem p582:Nat.Prime 1578723339562174599063654888116523707257457:=pp3 18 1578723339562174599063654888116523707257457 212814167611664 12188653075313 [(2,4,3),(29,1,2),(2753,1,2),(166600517,1,2)] (mC p0 (mC p9 (mC p132 (mS p362))))
private theorem p583:Nat.Prime 1777777777777777777777777777777777777777777:=pp3 18 1777777777777777777777777777777777777777777 131364830412816 62789969560707 [(2,4,5),(3,1,3),(7,2,5),(11,1,2),(13,1,2),(37,1,2),(43,1,2),(127,1,2),(1933,1,2)] (mC p0 (mC p1 (mC p3 (mC p4 (mC p5 (mC p11 (mC p13 (mC p30 (mS p113)))))))))
private theorem p584:Nat.Prime 3306397807335112063293692121019761094745473:=pp3 18 3306397807335112063293692121019761094745473 160402346800704 139064634426404 [(2,6,5),(3,2,3),(61,1,2),(57397,1,2),(79537,1,2)] (mC p0 (mC p1 (mC p17 (mC p206 (mS p214)))))
private theorem p585:Nat.Prime 11111111111111111111119111111111111111111111:=pp2 18 11111111111111111111119111111111111111111111 37897305880524953481084317715853579969 [(37897305880524953481084317715853579969,1,2)] (mS p568)
private theorem p586:Nat.Prime 11764208477996555504167413188166153284951479:=pp2 18 11764208477996555504167413188166153284951479 4525283855361410638832053239292705469 [(4525283855361410638832053239292705469,1,2)] (mS p564)
private theorem p587:Nat.Prime 86490459650305619916675000534956536689383533:=pp3 19 86490459650305619916675000534956536689383533 504692017930476 382777866284411 [(2,2,2),(3,3,2),(27763,1,2),(168320219,1,2)] (mC p0 (mC p1 (mC p189 (mS p363))))
private theorem p588:Nat.Prime 111111111151111111111111111111111111111111111:=pp2 19 111111111151111111111111111111111111111111111 3978199468353423240641285754067708954927 [(3978199468353423240641285754067708954927,1,2)] (mS p577)
private theorem p589:Nat.Prime 376822833353493354917745227821432703021813897:=pp3 19 376822833353493354917745227821432703021813897 1169408824185004 364451044386740 [(2,2,3),(13,1,2),(29,1,2),(37,1,2),(83,1,2),(167,1,2),(1201,1,2),(1259,1,2)] (mC p0 (mC p5 (mC p9 (mC p11 (mC p22 (mC p37 (mC p94 (mS p95))))))))
private theorem p590:Nat.Prime 483091787439613526570070048309178743961352657:=pp3 19 483091787439613526570070048309178743961352657 822310368633808 807905251120815 [(2,4,3),(7529,1,2),(59021,1,2),(115657,1,2)] (mC p0 (mC p160 (mC p207 (mS p223))))
private theorem p591:Nat.Prime 695908959249525600673501315060062106691004239:=pp2 19 695908959249525600673501315060062106691004239 67809017202623891853831763723623329 [(67809017202623891853831763723623329,1,2)] (mS p557)
private theorem p592:Nat.Prime 1111111111111111111111111111111111111112111111:=pp2 19 1111111111111111111111111111111111111112111111 60485090425210185689227605395270065928803 [(60485090425210185689227605395270065928803,1,2)] (mS p580)
set_option maxRecDepth 16384 in
private theorem p593:Nat.Prime 5732453169762131753087586881836470495746995939:=pl2 160 6 5732453169762131753087586881836470495746995939 269889763067673875073685892446060236203 4 12 [(269889763067673875073685892446060236203,1)] (mS p572)
private theorem p594:Nat.Prime 11111111111111111131111111111111111111111111111:=pp2 20 11111111111111111131111111111111111111111111111 17005848311234233483494973921531614722303 [(17005848311234233483494973921531614722303,1,2)] (mS p579)
private theorem p595:Nat.Prime 56151850237057439703772802211922697042787461171:=pp3 20 56151850237057439703772802211922697042787461171 4839304921206470 676455172381503 [(2,1,2),(5,1,2),(11,1,2),(13,1,2),(3384129315529,1,2)] (mC p0 (mC p2 (mC p4 (mC p5 (mS p450)))))
private theorem p596:Nat.Prime 111111111111111111111116111111111111111111111111:=pp2 20 111111111111111111111116111111111111111111111111 483091787439613526570070048309178743961352657 [(483091787439613526570070048309178743961352657,1,2)] (mS p590)
private theorem p597:Nat.Prime 327811993537384908128843696161777892798447973461:=pp2 20 327811993537384908128843696161777892798447973461 2754018578481266576526705313136771027 [(2754018578481266576526705313136771027,1,2)] (mS p562)
set_option maxRecDepth 16384 in
private theorem p598:Nat.Prime 609439568633312576406715218839549365553300044997:=pl2 160 5 609439568633312576406715218839549365553300044997 2788465223986214647497997143466573171 3 5 [(2788465223986214647497997143466573171,1)] (mS p563)
private theorem p599:Nat.Prime 878943174372315594104903153415086639427991571701:=pp3 20 878943174372315594104903153415086639427991571701 18234542261201700 8394622139643300 [(2,2,2),(3,1,3),(5,2,2),(7,1,3),(8683115362477,1,2)] (mC p0 (mC p1 (mC p2 (mC p3 (mS p458)))))
private theorem p600:Nat.Prime 1111181111111111111111111111111111111111111111111:=pp2 20 1111181111111111111111111111111111111111111111111 3306397807335112063293692121019761094745473 [(3306397807335112063293692121019761094745473,1,2)] (mS p584)
private theorem p601:Nat.Prime 1493683930898619467202736305902809737736040743771:=pp2 21 1493683930898619467202736305902809737736040743771 14613256181392437241067860496807239613 [(14613256181392437241067860496807239613,1,2)] (mS p566)
private theorem p602:Nat.Prime 2481806154844552740308464830211332403178848350361:=pp2 21 2481806154844552740308464830211332403178848350361 1112059566869310651993496403488431608443 [(1112059566869310651993496403488431608443,1,2)] (mS p574)
private theorem p603:Nat.Prime 3703703703703703703703703703703703703727037037037:=pp2 21 3703703703703703703703703703703703703727037037037 294067155116724306366418287751117 [(294067155116724306366418287751117,1,2)] (mS p551)
private theorem p604:Nat.Prime 11111111111111111111111111111111111111111111191111:=pp3 21 11111111111111111111111111111111111111111111191111 37926533849475054 35697392105340042 [(2,1,3),(3,1,5),(7,2,2),(4049,1,2),(177949,1,2),(179041,1,2)] (mC p0 (mC p1 (mC p3 (mC p143 (mC p236 (mS p237))))))
private theorem p605:Nat.Prime 12223455567779000122234445666788901112333455567779:=pp3 21 12223455567779000122234445666788901112333455567779 39055562441684698 23963228901761714 [(2,1,2),(7,1,2),(13,1,2),(37,1,2),(2593,1,2),(46663,1,2),(47933,1,2)] (mC p0 (mC p3 (mC p5 (mC p11 (mC p129 (mC p196 (mS p200)))))))
set_option maxRecDepth 16384 in
private theorem p606:Nat.Prime 12537893972754594862843055261610818626933197048499:=pl3 168 6 12537893972754594862843055261610818626933197048499 81827033744746925 4 12 54198627974165670 27628405770581255 [(5,2),(3273081349789877,1)] (mC p2 (mS p494))
private theorem p607:Nat.Prime 96654516555291430475663114216784666354695848097219:=pp2 21 96654516555291430475663114216784666354695848097219 3002467105881175883043839719118127747379 [(3002467105881175883043839719118127747379,1,2)] (mS p576)
private theorem p608:Nat.Prime 111111111111111111111111111111111111111811111111111:=pp2 21 111111111111111111111111111111111111111811111111111 3703703703703703703703703703703703703727037037037 [(3703703703703703703703703703703703703727037037037,1,2)] (mS p603)
private theorem p609:Nat.Prime 193309033110582860951326228433569332709391696194439:=pp2 21 193309033110582860951326228433569332709391696194439 96654516555291430475663114216784666354695848097219 [(96654516555291430475663114216784666354695848097219,1,2)] (mS p607)
private theorem p610:Nat.Prime 883634418819204996287936527008973898331443667460171:=pp3 22 883634418819204996287936527008973898331443667460171 433557909483701633 34923710861328849 [(188681,1,2),(232853,1,2),(9868181,1,2)] (mC p240 (mC p247 (mS p318)))
private theorem p611:Nat.Prime 1111111111111111111111111111111111111111211111111111:=pp2 22 1111111111111111111111111111111111111111211111111111 376822833353493354917745227821432703021813897 [(376822833353493354917745227821432703021813897,1,2)] (mS p589)
set_option maxRecDepth 16384 in
private theorem p612:Nat.Prime 3034247554851610123463532895794836317515800844127669:=pl3 176 8 3034247554851610123463532895794836317515800844127669 403701866422777823 6 32 338385094778233562 65316771644544261 [(137,1),(659,1),(104047,1),(42975923,1)] (mC p32 (mC p79 (mC p221 (mS p339))))
private theorem p613:Nat.Prime 5215173367123362969492336512856633783552414155035177:=pp2 22 5215173367123362969492336512856633783552414155035177 86490459650305619916675000534956536689383533 [(86490459650305619916675000534956536689383533,1,2)] (mS p587)
private theorem p614:Nat.Prime 11111111111111111114111111111111111111111111111111111:=pp2 22 11111111111111111114111111111111111111111111111111111 1361733068154613658497856758989419358017 [(1361733068154613658497856758989419358017,1,2)] (mS p575)
private theorem p615:Nat.Prime 25178494755558738117292658180053581347685478199917903:=pp3 22 25178494755558738117292658180053581347685478199917903 24008858944690932256381 16615311415723375095350 [(377738401,1,2),(63559486885981,1,2)] (mC p374 (mS p475))
private theorem p616:Nat.Prime 111111211111111111111111111111111111111111111111111111:=pp2 23 111111211111111111111111111111111111111111111111111111 12223455567779000122234445666788901112333455567779 [(12223455567779000122234445666788901112333455567779,1,2)] (mS p605)
private theorem p617:Nat.Prime 169659382797264295376446308921812166214250674188049447:=pp3 23 169659382797264295376446308921812166214250674188049447 1749562360586844347 863271702086132123 [(655975543,1,2),(2667115229,1,2)] (mC p382 (mS p401))
set_option maxRecDepth 16384 in
private theorem p618:Nat.Prime 1302180597589168924403975912363935287034572933634435517:=pl3 184 5 1302180597589168924403975912363935287034572933634435517 174774279591146449699 3 5 25318486619364225923 149455792971782223776 [(16553,1),(1803349,1),(5854920767,1)] (mC p174 (mC p282 (mS p411)))
private theorem p619:Nat.Prime 1777777777777777777777777777777777777777777777777777777:=pp3 23 1777777777777777777777777777777777777777777777777777777 1777777777777777776 222222222222222219 [(2,4,5),(3,2,2),(7,1,2),(11,1,2),(13,1,2),(19,1,2),(37,1,2),(52579,1,2),(333667,1,2)] (mC p0 (mC p1 (mC p3 (mC p4 (mC p5 (mC p7 (mC p11 (mC p203 (mS p250)))))))))
private theorem p620:Nat.Prime 11111111111111111111111111111111111111111111111111111141:=pp3 23 11111111111111111111111111111111111111111111111111111141 4353517822464278060 2039673132588196058 [(2,2,2),(5,1,2),(29,1,2),(31,1,2),(347,1,2),(1447,1,2),(4447,1,2),(108439,1,2)] (mC p0 (mC p2 (mC p9 (mC p10 (mC p58 (mC p101 (mC p147 (mS p222))))))))
private theorem p621:Nat.Prime 16793118769870828260894744078083362291911658900479215041:=pp3 23 16793118769870828260894744078083362291911658900479215041 11682308501718121717 245840183901450999 [(11682308501718121717,1,2)] (mS p521)
private theorem p622:Nat.Prime 30586224633335281520502466523154931520385428689471655089:=pp3 24 30586224633335281520502466523154931520385428689471655089 3925046227419233948 88923811913215691 [(2,2,7),(653,1,2),(3194377,1,2),(470419627,1,2)] (mC p0 (mC p78 (mC p293 (mS p378))))
private theorem p623:Nat.Prime 106779347345625105024471150845003078925334221609898517309:=pp3 24 106779347345625105024471150845003078925334221609898517309 356476391645200596227 347593416750346907604 [(7873,1,2),(64980527,1,2),(696798637,1,2)] (mC p162 (mC p344 (mS p384)))
private theorem p624:Nat.Prime 111111111111111111111111111111111111111111111611111111111:=pp3 24 111111111111111111111111111111111111111111111611111111111 6123176284745855530 157008941086073469 [(2,1,17),(5,1,3),(13,1,2),(719,1,2),(3586859,1,2),(18263761,1,2)] (mC p0 (mC p2 (mC p5 (mC p80 (mC p296 (mS p327))))))
private theorem p625:Nat.Prime 141057829337235557124118617912566997179266586743300564189:=pp3 24 141057829337235557124118617912566997179266586743300564189 5722249139559799254 938518353230609292 [(2,1,2),(3,4,3),(73,1,2),(163,1,2),(941323,1,2),(3153571,1,2)] (mC p0 (mC p1 (mC p20 (mC p36 (mC p271 (mS p292))))))
private theorem p626:Nat.Prime 155149990487446570674182921423902054435627566174628116349:=pp3 24 155149990487446570674182921423902054435627566174628116349 5569646843429835516 1788324273103919807 [(2,2,2),(3,2,11),(7,1,2),(53,1,2),(61,1,2),(8837,1,2),(773600173,1,2)] (mC p0 (mC p1 (mC p3 (mC p15 (mC p17 (mC p167 (mS p385)))))))
private theorem p627:Nat.Prime 190769089392673116402629679986914969248961194664998634651:=pp3 24 190769089392673116402629679986914969248961194664998634651 11210976777053836466 238958292657878300 [(2,1,2),(281,1,2),(31513,1,2),(601319,1,2),(1052719,1,2)] (mC p0 (mC p51 (mC p192 (mC p263 (mS p273)))))
private theorem p628:Nat.Prime 1111111112111111111111111111111111111111111111111111111111:=pp2 24 1111111112111111111111111111111111111111111111111111111111 3034247554851610123463532895794836317515800844127669 [(3034247554851610123463532895794836317515800844127669,1,2)] (mS p612)
set_option maxRecDepth 16384 in
private theorem p629:Nat.Prime 7582358927382429234274926621212719646134495754498168780291:=pl2 200 7 7582358927382429234274926621212719646134495754498168780291 193309033110582860951326228433569332709391696194439 5 21 [(193309033110582860951326228433569332709391696194439,1)] (mS p609)
private theorem p630:Nat.Prime 11111111111111911111111111111111111111111111111111111111111:=pp2 25 11111111111111911111111111111111111111111111111111111111111 1578723339562174599063654888116523707257457 [(1578723339562174599063654888116523707257457,1,2)] (mS p582)
private theorem p631:Nat.Prime 13692965486663292535681779707172828395644074100920011028617:=pp3 25 13692965486663292535681779707172828395644074100920011028617 150405957317721955607 117947970897778442077 [(18803,1,2),(69247,1,2),(229819,1,2),(502633,1,2)] (mC p177 (mC p209 (mC p246 (mS p261))))
set_option maxRecDepth 16384 in
private theorem p632:Nat.Prime 23273828905906120201120820958403626248373265749129833427421:=pl2 200 8 23273828905906120201120820958403626248373265749129833427421 190769089392673116402629679986914969248961194664998634651 6 32 [(190769089392673116402629679986914969248961194664998634651,1)] (mS p627)
private theorem p633:Nat.Prime 77720914450272682880121666827010766010004272447055301642841:=pp2 25 77720914450272682880121666827010766010004272447055301642841 56151850237057439703772802211922697042787461171 [(56151850237057439703772802211922697042787461171,1,2)] (mS p595)
private theorem p634:Nat.Prime 111111511111111111111111111111111111111111111111111111111111:=pp2 25 111111511111111111111111111111111111111111111111111111111111 5215173367123362969492336512856633783552414155035177 [(5215173367123362969492336512856633783552414155035177,1,2)] (mS p613)
private theorem p635:Nat.Prime 169074740474760669232073225692503063034875384385491903245309:=pp2 25 169074740474760669232073225692503063034875384385491903245309 883634418819204996287936527008973898331443667460171 [(883634418819204996287936527008973898331443667460171,1,2)] (mS p610)
private theorem p636:Nat.Prime 192719304002324321033338137942534857223393697359378105434653:=pp2 25 192719304002324321033338137942534857223393697359378105434653 327811993537384908128843696161777892798447973461 [(327811993537384908128843696161777892798447973461,1,2)] (mS p597)
private theorem p637:Nat.Prime 1111111111111111111111111111111111111117111111111111111111111:=pp2 25 1111111111111111111111111111111111111117111111111111111111111 25178494755558738117292658180053581347685478199917903 [(25178494755558738117292658180053581347685478199917903,1,2)] (mS p615)
private theorem p638:Nat.Prime 1124922988730611827175433713913575307967358797313576015912151:=pp3 25 1124922988730611827175433713913575307967358797313576015912151 2535325933614994050107 1708344808441625949713 [(100847,1,2),(23185237,1,2),(1084324513,1,2)] (mC p220 (mC p332 (mS p388)))
private theorem p639:Nat.Prime 6574621959237343852728468113083497698882314266929651580539119:=pp2 26 6574621959237343852728468113083497698882314266929651580539119 11764208477996555504167413188166153284951479 [(11764208477996555504167413188166153284951479,1,2)] (mS p586)
private theorem p640:Nat.Prime 9776937168961169760702105480368474798336970821442473378783711:=pp3 26 9776937168961169760702105480368474798336970821442473378783711 202663484388328008021169 12141114205593730189116 [(8132503,1,2),(89793427,1,2),(277527949,1,2)] (mC p313 (mC p351 (mS p371)))
private theorem p641:Nat.Prime 11111111111111111111011111111111111111111111111111111111111111:=pp3 26 11111111111111111111011111111111111111111111111111111111111111 333333333333333333330 33333333333333333331 [(2,1,3),(3,1,2),(5,1,5),(11,1,2),(41,1,2),(101,1,2),(271,1,2),(3541,1,2),(9091,1,2),(27961,1,2)] (mC p0 (mC p1 (mC p2 (mC p4 (mC p12 (mC p25 (mC p50 (mC p138 (mC p168 (mS p190))))))))))
private theorem p642:Nat.Prime 111111111111111111111111111111111111111111111111131111111111111:=pp2 26 111111111111111111111111111111111111111111111111131111111111111 1493683930898619467202736305902809737736040743771 [(1493683930898619467202736305902809737736040743771,1,2)] (mS p601)
set_option maxRecDepth 16384 in
private theorem p643:Nat.Prime 659859597140250319942177515812659611393878830519329037334240191:=pl2 216 6 659859597140250319942177515812659611393878830519329037334240191 23273828905906120201120820958403626248373265749129833427421 4 12 [(23273828905906120201120820958403626248373265749129833427421,1)] (mS p632)
private theorem p644:Nat.Prime 1111111111111111111111111112111111111111111111111111111111111111:=pp2 27 1111111111111111111111111112111111111111111111111111111111111111 141057829337235557124118617912566997179266586743300564189 [(141057829337235557124118617912566997179266586743300564189,1,2)] (mS p625)
private theorem p645:Nat.Prime 11111111111111111111111111111111111111111111111111111171111111111:=pp2 27 11111111111111111111111111111111111111111111111111111171111111111 6574621959237343852728468113083497698882314266929651580539119 [(6574621959237343852728468113083497698882314266929651580539119,1,2)] (mS p639)
private theorem p646:Nat.Prime 15173370945291664898766334310604027345454665705239187807141266771:=pp2 27 15173370945291664898766334310604027345454665705239187807141266771 695908959249525600673501315060062106691004239 [(695908959249525600673501315060062106691004239,1,2)] (mS p591)
set_option maxRecDepth 16384 in
private theorem p647:Nat.Prime 27714103079890513437571455664131703678542910881811819568038088021:=pl2 216 7 27714103079890513437571455664131703678542910881811819568038088021 659859597140250319942177515812659611393878830519329037334240191 4 12 [(659859597140250319942177515812659611393878830519329037334240191,1)] (mS p643)
private theorem p648:Nat.Prime 115111111111111111111111111111111111111111111111111111111111111111:=pp3 28 115111111111111111111111111111111111111111111111111111111111111111 7598153663803026179490 4620249403296898990528 [(2,1,3),(3,1,2),(5,1,2),(47,1,2),(367,1,2),(1021,1,2),(188791,1,2),(76175597,1,2)] (mC p0 (mC p1 (mC p2 (mC p14 (mC p61 (mC p89 (mC p241 (mS p348))))))))
set_option maxRecDepth 16384 in
private theorem p649:Nat.Prime 163336382056253826539779455962237323219599807689691305431946381911:=pl2 224 6 163336382056253826539779455962237323219599807689691305431946381911 169659382797264295376446308921812166214250674188049447 4 12 [(169659382797264295376446308921812166214250674188049447,1)] (mS p617)
private theorem p650:Nat.Prime 1111111111111111111111111111111111111111111141111111111111111111111:=pp3 28 1111111111111111111111111111111111111111111141111111111111111111111 13470309727444902522079 4155619238583543163582 [(293,1,2),(228181,1,2),(481849,1,2),(418137887,1,2)] (mC p53 (mC p245 (mC p259 (mS p376))))
private theorem p651:Nat.Prime 1634258156185278223768139143047592048975520766457947459061013962777:=pp2 28 1634258156185278223768139143047592048975520766457947459061013962777 192719304002324321033338137942534857223393697359378105434653 [(192719304002324321033338137942534857223393697359378105434653,1,2)] (mS p636)
set_option maxRecDepth 16384 in
private theorem p652:Nat.Prime 2652908274702858665250288091073085100294411668340260343795571983753:=pl2 224 6 2652908274702858665250288091073085100294411668340260343795571983753 30586224633335281520502466523154931520385428689471655089 3 5 [(30586224633335281520502466523154931520385428689471655089,1)] (mS p622)
private theorem p653:Nat.Prime 4333889036197672869199798073027335059950409078375049857006226257361:=pp2 28 4333889036197672869199798073027335059950409078375049857006226257361 2481806154844552740308464830211332403178848350361 [(2481806154844552740308464830211332403178848350361,1,2)] (mS p602)
private theorem p654:Nat.Prime 11111101111111111111111111111111111111111111111111111111111111111111:=pp3 28 11111101111111111111111111111111111111111111111111111111111111111111 34326348293859171002310 10417386705047607096779 [(2,1,3),(3,1,2),(5,1,3),(11,1,2),(13,1,2),(47881,1,2),(5400839,1,2),(30941821,1,2)] (mC p0 (mC p1 (mC p2 (mC p4 (mC p5 (mC p199 (mC p304 (mS p336))))))))
private theorem p655:Nat.Prime 14657476333151748292208278944043490415709207071261055421698463700787:=pp2 28 14657476333151748292208278944043490415709207071261055421698463700787 15173370945291664898766334310604027345454665705239187807141266771 [(15173370945291664898766334310604027345454665705239187807141266771,1,2)] (mS p646)
private theorem p656:Nat.Prime 26003334217186037215198788438164010359702454470250299142037357544167:=pp2 28 26003334217186037215198788438164010359702454470250299142037357544167 4333889036197672869199798073027335059950409078375049857006226257361 [(4333889036197672869199798073027335059950409078375049857006226257361,1,2)] (mS p653)
private theorem p657:Nat.Prime 33286384174275882928249700640519936595455045329117504329203702942391:=pp2 29 33286384174275882928249700640519936595455045329117504329203702942391 5732453169762131753087586881836470495746995939 [(5732453169762131753087586881836470495746995939,1,2)] (mS p593)
set_option maxRecDepth 16384 in
private theorem p658:Nat.Prime 131111111111111111111111111111111111111111111111111111111111111111111:=pl2 232 9 131111111111111111111111111111111111111111111111111111111111111111111 155149990487446570674182921423902054435627566174628116349 21 437 [(155149990487446570674182921423902054435627566174628116349,1)] (mS p626)
private theorem p659:Nat.Prime 192538404745823268880760867787790338489388829346093904309821896273263:=pp3 29 192538404745823268880760867787790338489388829346093904309821896273263 355525896848683857334387 258256101701488823536051 [(3079,1,2),(50503,1,2),(2286358742892451,1,2)] (mC p135 (mC p202 (mS p491)))
private theorem p660:Nat.Prime 1111111111111111111111111111111111115111111111111111111111111111111111:=pp3 29 1111111111111111111111111111111111115111111111111111111111111111111111 2028612279581515554519011 1763714734281894847328283 [(2251,1,2),(435181,1,2),(29078971,1,2),(71215511,1,2)] (mC p119 (mC p253 (mC p334 (mS p346))))
private theorem p661:Nat.Prime 1143631773353397629978538576103772602670867217476849098620248858168239:=pp2 29 1143631773353397629978538576103772602670867217476849098620248858168239 16793118769870828260894744078083362291911658900479215041 [(16793118769870828260894744078083362291911658900479215041,1,2)] (mS p621)
private theorem p662:Nat.Prime 11111111111111111111111111111111111111111111111111111111111119111111111:=pp3 30 11111111111111111111111111111111111111111111111111111111111119111111111 387403674631855113143730 74530080088665048838395 [(2,1,3),(3,1,2),(5,1,2),(7,1,2),(13,1,2),(29,2,2),(191,1,2),(337,1,2),(2153,1,2),(1217580811,1,2)] (mC p0 (mC p1 (mC p2 (mC p3 (mC p5 (mC p9 (mC p40 (mC p57 (mC p118 (mS p389))))))))))
set_option maxRecDepth 16384 in
private theorem p663:Nat.Prime 24963124063216630641592119340018204685244344610345963328061687611977703:=pl2 240 6 24963124063216630641592119340018204685244344610345963328061687611977703 609439568633312576406715218839549365553300044997 3 5 [(609439568633312576406715218839549365553300044997,1)] (mS p598)
private theorem p664:Nat.Prime 31702443350735699663309805493928674000193591498518194145431411234080143:=pp2 30 31702443350735699663309805493928674000193591498518194145431411234080143 169074740474760669232073225692503063034875384385491903245309 [(169074740474760669232073225692503063034875384385491903245309,1,2)] (mS p635)
private theorem p665:Nat.Prime 82713866486429133061905125336571141984706235932515667433649506074812391:=pp2 30 82713866486429133061905125336571141984706235932515667433649506074812391 878943174372315594104903153415086639427991571701 [(878943174372315594104903153415086639427991571701,1,2)] (mS p599)
private theorem p666:Nat.Prime 95634620029396615813917026352169231048714269051062887350359152271879203:=pp3 30 95634620029396615813917026352169231048714269051062887350359152271879203 1212687772092502005428963 331787330547223330747241 [(71,1,2),(317,1,2),(5283001,1,2),(10198838028209,1,2)] (mC p19 (mC p56 (mC p302 (mS p461))))
private theorem p667:Nat.Prime 111111111111111111111111111111111111111111111111111112111111111111111111:=pp3 30 111111111111111111111111111111111111111111111111111112111111111111111111 701897215787215786513890 359744083523060023072887 [(2,1,3),(3,2,3),(5,1,2),(11,1,2),(13,2,2),(19,1,2),(52579,1,2),(333667,1,2),(12585557,1,2)] (mC p0 (mC p1 (mC p2 (mC p4 (mC p5 (mC p7 (mC p203 (mC p250 (mS p320)))))))))
private theorem p668:Nat.Prime 219561835375346227059389017376474950541500963349508892869105840573165293:=pp3 30 219561835375346227059389017376474950541500963349508892869105840573165293 1104253049502750173959673 739439830289208071900745 [(13,1,2),(3430982909,1,2),(24757495015969,1,2)] (mC p5 (mC p405 (mS p469)))
private theorem p669:Nat.Prime 396486706149466931079487500362062911375128718009461732333039134492331411:=pp2 30 396486706149466931079487500362062911375128718009461732333039134492331411 12537893972754594862843055261610818626933197048499 [(12537893972754594862843055261610818626933197048499,1,2)] (mS p606)
private theorem p670:Nat.Prime 891090581729799304419912985823054073082290896058400913459581019892497869:=pp3 30 891090581729799304419912985823054073082290896058400913459581019892497869 1426744055221447408977004 1165882401532881386872712 [(2,2,2),(22879033649,1,2),(15590082137099,1,2)] (mC p0 (mC p422 (mS p466)))
private theorem p671:Nat.Prime 917083117044782677023607653377609930144296968381759122305734892837355767:=pp2 30 917083117044782677023607653377609930144296968381759122305734892837355767 27714103079890513437571455664131703678542910881811819568038088021 [(27714103079890513437571455664131703678542910881811819568038088021,1,2)] (mS p647)
private theorem p672:Nat.Prime 991090100000991090100000991090100000991090100000991090100000991090100001:=pp3 30 991090100000991090100000991090100000991090100000991090100000991090100001 1289564657189564655900000 253510933401791377288934 [(2,5,23),(3,1,2),(5,5,2),(7,1,3),(11,1,3),(13,1,2),(19,1,2),(137,1,2),(3169,1,2),(9901,1,2),(52579,1,2)] (mC p0 (mC p1 (mC p2 (mC p3 (mC p4 (mC p5 (mC p7 (mC p32 (mC p137 (mC p170 (mS p203)))))))))))
private theorem p673:Nat.Prime 1111111111711111111111111111111111111111111111111111111111111111111111111:=pp2 30 1111111111711111111111111111111111111111111111111111111111111111111111111 9776937168961169760702105480368474798336970821442473378783711 [(9776937168961169760702105480368474798336970821442473378783711,1,2)] (mS p640)
private theorem p674:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111116111111:=pp2 31 11111111111111111111111111111111111111111111111111111111111111111116111111 1124922988730611827175433713913575307967358797313576015912151 [(1124922988730611827175433713913575307967358797313576015912151,1,2)] (mS p638)
set_option maxRecDepth 16384 in
private theorem p675:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111121111111111:=pl2 248 6 111111111111111111111111111111111111111111111111111111111111111121111111111 106779347345625105024471150845003078925334221609898517309 4 12 [(106779347345625105024471150845003078925334221609898517309,1)] (mS p623)
private theorem p676:Nat.Prime 987404300602014101713447201913902480410029600812847674853606734296660133879:=pp2 32 987404300602014101713447201913902480410029600812847674853606734296660133879 31702443350735699663309805493928674000193591498518194145431411234080143 [(31702443350735699663309805493928674000193591498518194145431411234080143,1,2)] (mS p664)
private theorem p677:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111114111:=pp3 32 1111111111111111111111111111111111111111111111111111111111111111111111114111 15039536428613998167347310 5057751186210710157642959 [(2,1,3),(3,1,2),(5,1,2),(137,1,2),(643,1,2),(20341,1,2),(9211171,1,2),(30373477,1,2)] (mC p0 (mC p1 (mC p2 (mC p32 (mC p77 (mC p180 (mC p315 (mS p335))))))))
set_option maxRecDepth 16384 in
private theorem p678:Nat.Prime 4404322751059738380975521183186328472230785723736939179446974919010911867337:=pl3 256 5 4404322751059738380975521183186328472230785723736939179446974919010911867337 20111684684593219247105859 3 5 8855801618779080252922825 11255883065814138994183037 [(3,1),(5285201,1),(589354193,1),(2152233121,1)] (mC p1 (mC p303 (mC p380 (mS p398))))
private theorem p679:Nat.Prime 11111111111111111111111111111111311111111111111111111111111111111111111111111:=pp2 32 11111111111111111111111111111111311111111111111111111111111111111111111111111 1302180597589168924403975912363935287034572933634435517 [(1302180597589168924403975912363935287034572933634435517,1,2)] (mS p618)
private theorem p680:Nat.Prime 28441201529434546126739530862072119658430393954496540230664667561592472551943:=pp3 32 28441201529434546126739530862072119658430393954496540230664667561592472551943 59826465708232198094245763 43550399599782483674358010 [(7,2,3),(13,4,2),(145433,1,2),(293941492653499,1,2)] (mC p3 (mC p5 (mC p227 (mS p480))))
private theorem p681:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111112111:=pp2 32 111111111111111111111111111111111111111111111111111111111111111111111111112111 991090100000991090100000991090100000991090100000991090100000991090100001 [(991090100000991090100000991090100000991090100000991090100000991090100001,1,2)] (mS p672)
private theorem p682:Nat.Prime 115092695444683870023768007442649106492882438755139259946542031259877382751421:=pp2 32 115092695444683870023768007442649106492882438755139259946542031259877382751421 13692965486663292535681779707172828395644074100920011028617 [(13692965486663292535681779707172828395644074100920011028617,1,2)] (mS p631)
private theorem p683:Nat.Prime 1065916261618563997612347573974588556323015263920866376737443506438134220175663:=pp2 33 1065916261618563997612347573974588556323015263920866376737443506438134220175663 1634258156185278223768139143047592048975520766457947459061013962777 [(1634258156185278223768139143047592048975520766457947459061013962777,1,2)] (mS p651)
set_option maxRecDepth 16384 in
private theorem p684:Nat.Prime 1111111111111111111117111111111111111111111111111111111111111111111111111111111:=pl2 264 6 1111111111111111111117111111111111111111111111111111111111111111111111111111111 219561835375346227059389017376474950541500963349508892869105840573165293 4 12 [(219561835375346227059389017376474950541500963349508892869105840573165293,1)] (mS p668)
private theorem p685:Nat.Prime 1167335615830838779794664835022764523547790862495926830132916243037818561462083:=pp3 33 1167335615830838779794664835022764523547790862495926830132916243037818561462083 110296316096154609974015293 78741242886149900165851110 [(92153,1,2),(147863,1,2),(8094537060345187,1,2)] (mC p219 (mC p228 (mS p499)))
set_option maxRecDepth 16384 in
private theorem p686:Nat.Prime 5144032921810699588477366255144032921810699588477366255144032925051440329218107:=pl2 264 5 5144032921810699588477366255144032921810699588477366255144032925051440329218107 917083117044782677023607653377609930144296968381759122305734892837355767 3 5 [(917083117044782677023607653377609930144296968381759122305734892837355767,1)] (mS p671)
set_option maxRecDepth 16384 in
private theorem p687:Nat.Prime 10838105610971117062881214106047587598838745432051735906257901775933032147144509:=pl2 264 7 10838105610971117062881214106047587598838745432051735906257901775933032147144509 77720914450272682880121666827010766010004272447055301642841 4 12 [(77720914450272682880121666827010766010004272447055301642841,1)] (mS p633)
private theorem p688:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111116111111111111111:=pp2 33 11111111111111111111111111111111111111111111111111111111111111116111111111111111 14657476333151748292208278944043490415709207071261055421698463700787 [(14657476333151748292208278944043490415709207071261055421698463700787,1,2)] (mS p655)
set_option maxRecDepth 16384 in
private theorem p689:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111911111111111111:=pl2 272 7 111111111111111111111111111111111111111111111111111111111111111111911111111111111 26003334217186037215198788438164010359702454470250299142037357544167 5 21 [(26003334217186037215198788438164010359702454470250299142037357544167,1)] (mS p656)
set_option maxRecDepth 16384 in
private theorem p690:Nat.Prime 489961862810326621439433062956101377609221608278544770434457904838814318352366347:=pl2 272 5 489961862810326621439433062956101377609221608278544770434457904838814318352366347 987404300602014101713447201913902480410029600812847674853606734296660133879 3 5 [(987404300602014101713447201913902480410029600812847674853606734296660133879,1)] (mS p676)
private theorem p691:Nat.Prime 529100529100529100529100529100529100529100529100529100531005291005291005291005291:=pp3 34 529100529100529100529100529100529100529100529100529100531005291005291005291005291 283844770639485013602949511761 82359096792708373832170625286 [(296610817020641,1,2),(956960280446321,1,2)] (mC p481 (mS p486))
set_option maxRecDepth 16384 in
private theorem p692:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111811111111111111111:=pl2 272 9 1111111111111111111111111111111111111111111111111111111111111111811111111111111111 5144032921810699588477366255144032921810699588477366255144032925051440329218107 9 77 [(5144032921810699588477366255144032921810699588477366255144032925051440329218107,1)] (mS p686)
set_option maxRecDepth 16384 in
private theorem p693:Nat.Prime 1362832776214275647243790477586773132068507213232762043002687986862136739593197877:=pl2 272 5 1362832776214275647243790477586773132068507213232762043002687986862136739593197877 1143631773353397629978538576103772602670867217476849098620248858168239 3 5 [(1143631773353397629978538576103772602670867217476849098620248858168239,1)] (mS p661)
set_option maxRecDepth 16384 in
private theorem p694:Nat.Prime 11111111111111911111111111111111111111111111111111111111111111111111111111111111111:=pl2 280 6 11111111111111911111111111111111111111111111111111111111111111111111111111111111111 1065916261618563997612347573974588556323015263920866376737443506438134220175663 4 12 [(1065916261618563997612347573974588556323015263920866376737443506438134220175663,1)] (mS p683)
private theorem p695:Nat.Prime 111111111111111111111111111111111111111111111111111111111511111111111111111111111111:=pp2 35 111111111111111111111111111111111111111111111111111111111511111111111111111111111111 529100529100529100529100529100529100529100529100529100531005291005291005291005291 [(529100529100529100529100529100529100529100529100529100531005291005291005291005291,1,2)] (mS p691)
set_option maxRecDepth 16384 in
private theorem p696:Nat.Prime 460968377226029924459537540381223051025995186170149592693307434439437542008880264529:=pl3 280 5 460968377226029924459537540381223051025995186170149592693307434439437542008880264529 8611633395286637982010770933 5 21 5947509783527726405773335005 2664123611758911576237435934 [(3,3),(8069,1),(2195062489,1),(18007572227419,1)] (mC p1 (mC p164 (mC p399 (mS p467))))
set_option maxRecDepth 16384 in
private theorem p697:Nat.Prime 705845764652440632168253806671312097579657362916148247851913852336171068093799124163:=pl2 280 6 705845764652440632168253806671312097579657362916148247851913852336171068093799124163 33286384174275882928249700640519936595455045329117504329203702942391 3 5 [(33286384174275882928249700640519936595455045329117504329203702942391,1)] (mS p657)
private theorem p698:Nat.Prime 1111111111111111111111111111111111111111111111111115111111111111111111111111111111111:=pp3 35 1111111111111111111111111111111111111111111111111115111111111111111111111111111111111 10582442587940801758220766142 1143838187650039675631491293 [(2,1,7),(7151,1,2),(2120203,1,2),(80753711,1,2),(4321646237,1,2)] (mC p0 (mC p158 (mC p286 (mC p349 (mS p406)))))
private theorem p699:Nat.Prime 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737:=pp3 36 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737 14563580828650429646716093229 2159466750251643745590713461 [(2609,1,2),(322351,1,2),(1964561,1,2),(8814537937571,1,2)] (mC p130 (mC p248 (mC p285 (mS p460))))
private theorem p700:Nat.Prime 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721:=pp3 36 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721 24623050473197115941324455440 21019331393132877904069156181 [(2,4,19),(3,1,2),(5,1,2),(7,1,2),(11,1,2),(127,1,2),(419,1,2),(3881,1,2),(203317,1,2),(31732538003,1,2)] (mC p0 (mC p1 (mC p2 (mC p3 (mC p4 (mC p30 (mC p64 (mC p140 (mC p243 (mS p425))))))))))
private theorem p701:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101:=pp3 36 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101 23476568438196541682804639850 16845119903706052351252410323 [(2,1,2),(3,1,2),(5,2,2),(7,2,2),(11,1,2),(13,1,2),(29,1,2),(37,1,2),(101,1,2),(127,1,2),(239,1,2),(281,1,2),(1933,1,2),(2689,1,2),(4649,1,2)] (mC p0 (mC p1 (mC p2 (mC p3 (mC p4 (mC p5 (mC p9 (mC p11 (mC p25 (mC p30 (mC p47 (mC p51 (mC p113 (mC p131 (mS p149)))))))))))))))
private theorem p702:Nat.Prime 111111111111111111111111151111111111111111111111111111111111111111111111111111111111111:=pp2 36 111111111111111111111111151111111111111111111111111111111111111111111111111111111111111 163336382056253826539779455962237323219599807689691305431946381911 [(163336382056253826539779455962237323219599807689691305431946381911,1,2)] (mS p649)
private theorem p703:Nat.Prime 121436889855526532138880084714374363215308820082747096747555778999432933441655039084463:=pp2 36 121436889855526532138880084714374363215308820082747096747555778999432933441655039084463 1167335615830838779794664835022764523547790862495926830132916243037818561462083 [(1167335615830838779794664835022764523547790862495926830132916243037818561462083,1,2)] (mS p685)
set_option maxRecDepth 16384 in
private theorem p704:Nat.Prime 190578356456158970685428527801254266346507487987360026920016740130766188385325763524009:=pl2 288 7 190578356456158970685428527801254266346507487987360026920016740130766188385325763524009 705845764652440632168253806671312097579657362916148247851913852336171068093799124163 4 12 [(705845764652440632168253806671312097579657362916148247851913852336171068093799124163,1)] (mS p697)
private theorem p705:Nat.Prime 1111111411111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 37 1111111411111111111111111111111111111111111111111111111111111111111111111111111111111111 2652908274702858665250288091073085100294411668340260343795571983753 [(2652908274702858665250288091073085100294411668340260343795571983753,1,2)] (mS p652)
set_option maxRecDepth 16384 in
private theorem p706:Nat.Prime 1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917:=pl2 296 5 1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917 192538404745823268880760867787790338489388829346093904309821896273263 3 5 [(192538404745823268880760867787790338489388829346093904309821896273263,1)] (mS p659)
private theorem p707:Nat.Prime 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663:=pp3 37 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663 219190739198020828592948464723 88965279002357778757279848327 [(37,1,2),(4421,1,2),(53396868667,1,2),(25094825071697,1,2)] (mC p11 (mC p146 (mC p427 (mS p470))))
private theorem p708:Nat.Prime 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179:=pp3 37 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179 2689670758950247922615520087607 1327743149900100096674612237759 [(461,1,2),(2771729,1,2),(150427999,1,2),(13993255110397,1,2)] (mC p67 (mC p290 (mC p360 (mS p465))))
private theorem p709:Nat.Prime 11111111111111111111111111111111111111111111111131111111111111111111111111111111111111111:=pp3 37 11111111111111111111111111111111111111111111111131111111111111111111111111111111111111111 278039119664462162026802561415 164488169513088363334957812447 [(3,2,3),(5,1,2),(181,1,2),(1013,1,2),(18521311,1,2),(1819422857688389,1,2)] (mC p1 (mC p2 (mC p39 (mC p88 (mC p328 (mS p488))))))
private theorem p710:Nat.Prime 111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111:=pp3 37 111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111 1091264998799608374835033283555 532014288917953316514686838726 [(5,1,2),(11466419,1,2),(1850671469,1,2),(10284971305201,1,2)] (mC p2 (mC p319 (mC p397 (mS p463))))
private theorem p711:Nat.Prime 273998037589978820176767655874565335533414727177353632916493875222596649663026642797259289:=pp3 38 273998037589978820176767655874565335533414727177353632916493875222596649663026642797259289 863752086925275904671052904344 269499021445642046471277939726 [(2,3,11),(307,1,2),(365122086851,1,2),(963213680585899,1,2)] (mC p0 (mC p54 (mC p437 (mS p487))))
private theorem p712:Nat.Prime 1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111:=pp2 38 1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111 1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917 [(1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917,1,2)] (mS p706)
private theorem p713:Nat.Prime 17777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777:=pp3 38 17777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777 2736154655431147060090012413488 1543987859661195779731121063113 [(2,4,3),(53,1,2),(79,1,2),(239,1,2),(547,1,2),(4649,1,2),(14197,1,2),(17837,1,2),(265371653,1,2)] (mC p0 (mC p15 (mC p21 (mC p47 (mC p71 (mC p149 (mC p173 (mC p176 (mS p369)))))))))
private theorem p714:Nat.Prime 21239840664478877531381595238145590128912946105625149270195647860785401149146780233318716231:=pp3 38 21239840664478877531381595238145590128912946105625149270195647860785401149146780233318716231 8113932024472142072248937535887 6009071011888413273497377137735 [(23677,1,2),(15817203599,1,2),(21665812780243669,1,2)] (mC p183 (mC p420 (mS p502)))
set_option maxRecDepth 16384 in
private theorem p715:Nat.Prime 109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449:=pl2 312 7 109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449 489961862810326621439433062956101377609221608278544770434457904838814318352366347 4 12 [(489961862810326621439433062956101377609221608278544770434457904838814318352366347,1)] (mS p690)
private theorem p716:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111:=pp2 39 111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111 121436889855526532138880084714374363215308820082747096747555778999432933441655039084463 [(121436889855526532138880084714374363215308820082747096747555778999432933441655039084463,1,2)] (mS p703)
private theorem p717:Nat.Prime 305766175598526144488500381282158909675326046199198749587487532610585318969775465462477891967:=pp3 39 305766175598526144488500381282158909675326046199198749587487532610585318969775465462477891967 12187769697484070667489135870106 11291600789381210653967049094704 [(2,1,3),(7,1,2),(131,1,2),(761,1,2),(2381,1,2),(27031,1,2),(482093,1,2),(281441357903,1,2)] (mC p0 (mC p3 (mC p31 (mC p81 (mC p125 (mC p188 (mC p260 (mS p435))))))))
private theorem p718:Nat.Prime 1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111:=pp2 39 1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737 [(2900187212014853819239301659628941869566881720478755828502614752236701957913776662737,1,2)] (mS p699)
set_option maxRecDepth 16384 in
private theorem p719:Nat.Prime 1120847502289325017842646517345907268879305157334192032762137102430687054051808965110359066387:=pl2 312 5 1120847502289325017842646517345907268879305157334192032762137102430687054051808965110359066387 4404322751059738380975521183186328472230785723736939179446974919010911867337 3 5 [(4404322751059738380975521183186328472230785723736939179446974919010911867337,1)] (mS p678)
private theorem p720:Nat.Prime 3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887:=pp2 39 3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887 7582358927382429234274926621212719646134495754498168780291 [(7582358927382429234274926621212719646134495754498168780291,1,2)] (mS p629)
private theorem p721:Nat.Prime 5556580786668467649689122978237521906142671369231871164846747999746076230501872716596579382133:=pp3 39 5556580786668467649689122978237521906142671369231871164846747999746076230501872716596579382133 26884718550524886625223899598044 4665433260252921210724728755479 [(2,2,2),(113,1,2),(3931,1,2),(16704564781,1,2),(905792771637977,1,2)] (mC p0 (mC p29 (mC p141 (mC p421 (mS p484)))))
set_option maxRecDepth 16384 in
private theorem p722:Nat.Prime 11111111111111111111114111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 320 9 11111111111111111111114111111111111111111111111111111111111111111111111111111111111111111111111 460968377226029924459537540381223051025995186170149592693307434439437542008880264529 9 77 [(460968377226029924459537540381223051025995186170149592693307434439437542008880264529,1)] (mS p696)
private theorem p723:Nat.Prime 15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873:=pp3 40 15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873 48399818863293687136281417307968 29439192817092059577229838495412 [(2,6,5),(3,1,2),(11,1,2),(13,1,2),(37,1,2),(4519,1,2),(87743,1,2),(72245137,1,2),(1663187861,1,2)] (mC p0 (mC p1 (mC p4 (mC p5 (mC p11 (mC p148 (mC p216 (mC p347 (mS p394)))))))))
set_option maxRecDepth 16384 in
private theorem p724:Nat.Prime 20583170050920424961541839389796879384239229542862984536708325006648895782130300025380647887759:=pl2 320 6 20583170050920424961541839389796879384239229542862984536708325006648895782130300025380647887759 24963124063216630641592119340018204685244344610345963328061687611977703 4 12 [(24963124063216630641592119340018204685244344610345963328061687611977703,1)] (mS p663)
private theorem p725:Nat.Prime 42584035300975960253693571659776945716273694474424185089444182110062195734932137604949770905227:=pp3 40 42584035300975960253693571659776945716273694474424185089444182110062195734932137604949770905227 192287234975625538409767460398687 82088233317609810919078965766177 [(1433,1,2),(21618749472959,1,2),(6206884948160521,1,2)] (mC p100 (mC p468 (mS p498)))
private theorem p726:Nat.Prime 111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111:=pp2 40 111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663 [(3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663,1,2)] (mS p707)
private theorem p727:Nat.Prime 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789:=pp2 40 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721 [(7721266028244918105852714970696425336707610358370107583265820521021061354847515428721,1,2)] (mS p700)
private theorem p728:Nat.Prime 1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111:=pp2 40 1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873 [(15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873,1,2)] (mS p723)
set_option maxRecDepth 16384 in
private theorem p729:Nat.Prime 4746977093525045282570034537019710249838764403456392506062382246101205346687684436679239971105961:=pl2 328 9 4746977093525045282570034537019710249838764403456392506062382246101205346687684436679239971105961 273998037589978820176767655874565335533414727177353632916493875222596649663026642797259289 27 725 [(273998037589978820176767655874565335533414727177353632916493875222596649663026642797259289,1)] (mS p711)
private theorem p730:Nat.Prime 11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111:=pp3 41 11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111 227140094395265722714009439526570 84937695113398831978271711883397 [(2,1,3),(3,1,2),(5,1,2),(11,1,2),(73,1,2),(101,1,2),(137,1,2),(353,1,2),(449,1,2),(641,1,2),(1409,1,2),(2423,1,2),(28123,1,2),(69857,1,2)] (mC p0 (mC p1 (mC p2 (mC p4 (mC p20 (mC p25 (mC p32 (mC p60 (mC p66 (mC p76 (mC p99 (mC p127 (mC p191 (mS p210))))))))))))))
set_option maxRecDepth 16384 in
private theorem p731:Nat.Prime 13893888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888889:=pl2 328 11 13893888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888889 28441201529434546126739530862072119658430393954496540230664667561592472551943 29 837 [(28441201529434546126739530862072119658430393954496540230664667561592472551943,1)] (mS p680)
set_option maxRecDepth 16384 in
private theorem p732:Nat.Prime 111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 328 6 111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 13893888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888889 4 12 [(13893888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888889,1)] (mS p731)
private theorem p733:Nat.Prime 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 42 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111 396486706149466931079487500362062911375128718009461732333039134492331411 [(396486706149466931079487500362062911375128718009461732333039134492331411,1,2)] (mS p669)
set_option maxRecDepth 16384 in
private theorem p734:Nat.Prime 1163133707059660973744404702159155289193056275041122586451341927972168345433845591336758606160076439:=pl2 336 6 1163133707059660973744404702159155289193056275041122586451341927972168345433845591336758606160076439 1362832776214275647243790477586773132068507213232762043002687986862136739593197877 4 12 [(1362832776214275647243790477586773132068507213232762043002687986862136739593197877,1)] (mS p693)
set_option maxRecDepth 16384 in
private theorem p735:Nat.Prime 2392075258114570383126784146676498859778073539926166862783331140108330168220801624241793117414072391:=pl3 336 5 2392075258114570383126784146676498859778073539926166862783331140108330168220801624241793117414072391 153744264547339689396135685883716051 5 21 5947345703485797235436565943667613 147796918843853892160699119940048438 [(110095507,1),(137974667,1),(10121152601815297379,1)] (mC p355 (mC p359 (mS p519)))
private theorem p736:Nat.Prime 2760546521863401479694832534036408471595529465049954899410195090947563452294740818259954448195206171:=pp2 42 2760546521863401479694832534036408471595529465049954899410195090947563452294740818259954448195206171 1120847502289325017842646517345907268879305157334192032762137102430687054051808965110359066387 [(1120847502289325017842646517345907268879305157334192032762137102430687054051808965110359066387,1,2)] (mS p719)
private theorem p737:Nat.Prime 5204434901765395806387504993087354285242127186750073442109883430040235252546421185711099507937995193:=pp2 42 5204434901765395806387504993087354285242127186750073442109883430040235252546421185711099507937995193 95634620029396615813917026352169231048714269051062887350359152271879203 [(95634620029396615813917026352169231048714269051062887350359152271879203,1,2)] (mS p666)
private theorem p738:Nat.Prime 9435268449871825460340052191545394624846582886844813202405737764505474262962024049986525236055945473:=pp3 42 9435268449871825460340052191545394624846582886844813202405737764505474262962024049986525236055945473 3045608562474668554133535337570744 2559618910795111500650085386641391 [(2,3,5),(19069,1,2),(249947761853,1,2),(79874274562601599,1,2)] (mC p0 (mC p178 (mC p434 (mS p508))))
private theorem p739:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111:=pp2 42 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111 109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449 [(109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449,1,2)] (mS p715)
set_option maxRecDepth 16384 in
private theorem p740:Nat.Prime 17374224089564909106698027613727257837373145525532187460444538370889810559508267982517566462929426309:=pl3 336 8 17374224089564909106698027613727257837373145525532187460444538370889810559508267982517566462929426309 66311873700006254840142870641729971 6 32 9928483815103351719633762202600414 56383389884902903120509108439129557 [(1121993,1),(8256449,1),(2397284041,1),(2985990042883,1)] (mC p276 (mC p314 (mC p400 (mS p448))))
private theorem p741:Nat.Prime 34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651:=pp2 42 34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651 891090581729799304419912985823054073082290896058400913459581019892497869 [(891090581729799304419912985823054073082290896058400913459581019892497869,1,2)] (mS p670)
private theorem p742:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111:=pp3 42 111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111 86021216772781944201726511815871913 6610613892914470135769311945232563 [(293,1,2),(5059,1,2),(135479,1,2),(164363,1,2),(2606136985899019987,1,2)] (mC p53 (mC p154 (mC p225 (mC p230 (mS p517)))))
private theorem p743:Nat.Prime 219413726522731262067754958750219413726522731262067754958750219413726522731262067768781814990345796033:=pp3 43 219413726522731262067754958750219413726522731262067754958750219413726522731262067768781814990345796033 10745466285452495758600509191688384 6727551126005594730011235747993740 [(2,6,5),(3,1,2),(17,2,2),(389,1,2),(2281,1,2),(3570817,1,2),(61120051866785381,1,2)] (mC p0 (mC p1 (mC p6 (mC p62 (mC p122 (mC p294 (mS p505)))))))
private theorem p744:Nat.Prime 475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061:=pp2 43 475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061 3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887 [(3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887,1,2)] (mS p720)
set_option maxRecDepth 16384 in
private theorem p745:Nat.Prime 763465819905820082886303794657954038902068156536698519535025061404949058318473663319995523032913919551:=pl2 344 6 763465819905820082886303794657954038902068156536698519535025061404949058318473663319995523032913919551 4746977093525045282570034537019710249838764403456392506062382246101205346687684436679239971105961 4 12 [(4746977093525045282570034537019710249838764403456392506062382246101205346687684436679239971105961,1)] (mS p729)
private theorem p746:Nat.Prime 1111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111111111:=pp3 43 1111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111111111 10911743132781914561973476925200826 150273679884484334585969101945620 [(2,1,3),(3,3,2),(827,1,2),(27528070869979,1,2),(8876036651608543,1,2)] (mC p0 (mC p1 (mC p84 (mC p471 (mS p500)))))
private theorem p747:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111:=pp3 43 11111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111 43812809360605982804507382920421013 28865937429989489062676354152928954 [(1459,1,2),(47713,1,2),(749431,1,2),(839803020408926007169,1,2)] (mC p102 (mC p198 (mC p266 (mS p528))))
private theorem p748:Nat.Prime 11111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111:=pp3 43 11111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111 24622635923627044634822794160673282 15733015984713531887947286913336098 [(2,1,3),(3,1,2),(67,1,2),(773,1,2),(85125974270347,1,2),(930822561080911,1,2)] (mC p0 (mC p1 (mC p18 (mC p82 (mC p477 (mS p485))))))
private theorem p749:Nat.Prime 14472055311593150817917044087392818101657344916553309519839153397655397517735849826662848360355137965551:=pp2 43 14472055311593150817917044087392818101657344916553309519839153397655397517735849826662848360355137965551 2392075258114570383126784146676498859778073539926166862783331140108330168220801624241793117414072391 [(2392075258114570383126784146676498859778073539926166862783331140108330168220801624241793117414072391,1,2)] (mS p735)
private theorem p750:Nat.Prime 31083014522695194737329093759772946598722341211085439488101541132399727622120985099560374718038977069031:=pp3 43 31083014522695194737329093759772946598722341211085439488101541132399727622120985099560374718038977069031 42186947883806174945882769943638505 39892000934202927593279277811405280 [(5,1,2),(7,1,2),(3041,1,2),(620929,1,2),(2138861,1,2),(298448318683021967,1,2)] (mC p2 (mC p3 (mC p134 (mC p264 (mC p287 (mS p513))))))
private theorem p751:Nat.Prime 111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111:=pp2 44 111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111 11111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111 [(11111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111,1,2)] (mS p748)
private theorem p752:Nat.Prime 354361360804152674341089120375012551780969103301814679644442382468598688347595964771569787838076989323319:=pp3 44 354361360804152674341089120375012551780969103301814679644442382468598688347595964771569787838076989323319 89752304978512465637541164191190018 47746678536442133059554071467037227 [(2,1,13),(19,1,2),(571,1,2),(19373,1,2),(221823359,1,2),(360841073,1,2),(2667508331,1,2)] (mC p0 (mC p7 (mC p73 (mC p179 (mC p366 (mC p372 (mS p402)))))))
private theorem p753:Nat.Prime 1036651270073207234575249018788839850307888329835298753649105769271996054355988318482723364823398701991529:=pp2 44 1036651270073207234575249018788839850307888329835298753649105769271996054355988318482723364823398701991529 115092695444683870023768007442649106492882438755139259946542031259877382751421 [(115092695444683870023768007442649106492882438755139259946542031259877382751421,1,2)] (mS p682)
set_option maxRecDepth 16384 in
private theorem p754:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111:=pl2 352 8 1111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111 219413726522731262067754958750219413726522731262067754958750219413726522731262067768781814990345796033 15 221 [(219413726522731262067754958750219413726522731262067754958750219413726522731262067768781814990345796033,1)] (mS p743)
private theorem p755:Nat.Prime 1587301587301587301587301587301587301587301587301587301587301587301587301873015873015873015873015873015873:=pp3 44 1587301587301587301587301587301587301587301587301587301587301587301587301873015873015873015873015873015873 172227333698819961763123036696242336 154827304542739683122449335118217881 [(2,5,5),(3,1,2),(13,1,2),(1447351,1,2),(184335990737,1,2),(517253561781461,1,2)] (mC p0 (mC p1 (mC p5 (mC p280 (mC p431 (mS p482))))))
private theorem p756:Nat.Prime 1806931239488369307069409001833936547653448667335079936999114609773263784058998641636675808301372287097091:=pp3 44 1806931239488369307069409001833936547653448667335079936999114609773263784058998641636675808301372287097091 163107656847882528818575973766390314 52834123392259108840079663808714650 [(2,1,2),(719,1,2),(797,1,2),(974923,1,2),(111619871749,1,2),(1307811963937,1,2)] (mC p0 (mC p80 (mC p83 (mC p272 (mC p430 (mS p443))))))
private theorem p757:Nat.Prime 9850808170547152185734362125732531707663129659126889615516022134592584995649331466628826954257307301918649:=pp3 45 9850808170547152185734362125732531707663129659126889615516022134592584995649331466628826954257307301918649 218852344864642721198570654002700242 130833406773331970232308666435351594 [(2,1,3),(11,1,2),(61409,1,2),(1298789,1,2),(6039227,1,2),(6815719,1,2),(3030155147,1,2)] (mC p0 (mC p4 (mC p208 (mC p279 (mC p306 (mC p307 (mS p404)))))))
private theorem p758:Nat.Prime 11111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111:=pp3 45 11111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111 333012557666128448271009688183897629 86874178148035902037753426103271140 [(3,1,2),(73,1,2),(211,1,2),(433,1,2),(1033,1,2),(2742923134207,1,2),(5873976237947,1,2)] (mC p1 (mC p20 (mC p42 (mC p65 (mC p91 (mC p447 (mS p454)))))))
set_option maxRecDepth 16384 in
private theorem p759:Nat.Prime 51591444101024014240357055604487572014154114749837945618796616318402759383881419520551564387790739984008461:=pl2 360 6 51591444101024014240357055604487572014154114749837945618796616318402759383881419520551564387790739984008461 20583170050920424961541839389796879384239229542862984536708325006648895782130300025380647887759 5 21 [(20583170050920424961541839389796879384239229542862984536708325006648895782130300025380647887759,1)] (mS p724)
private theorem p760:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111:=pp2 45 111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111 1587301587301587301587301587301587301587301587301587301587301587301587301873015873015873015873015873015873 [(1587301587301587301587301587301587301587301587301587301587301587301587301873015873015873015873015873015873,1,2)] (mS p755)
private theorem p761:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111:=pp2 45 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111 190578356456158970685428527801254266346507487987360026920016740130766188385325763524009 [(190578356456158970685428527801254266346507487987360026920016740130766188385325763524009,1,2)] (mS p704)
private theorem p762:Nat.Prime 2676178790923403502527137041699297314664395725572980050302098837106113850340674348670000157787501512843870509:=pp3 46 2676178790923403502527137041699297314664395725572980050302098837106113850340674348670000157787501512843870509 2391619357392239128106981203781614324 1150454799154189998865420957773282958 [(2,2,2),(19,1,2),(199,1,2),(1039,1,2),(6917214349,1,2),(22002833375811970291,1,2)] (mC p0 (mC p7 (mC p41 (mC p92 (mC p413 (mS p523))))))
set_option maxRecDepth 16384 in
private theorem p763:Nat.Prime 11111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 368 6 11111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111 17374224089564909106698027613727257837373145525532187460444538370889810559508267982517566462929426309 4 12 [(17374224089564909106698027613727257837373145525532187460444538370889810559508267982517566462929426309,1)] (mS p740)
private theorem p764:Nat.Prime 111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 46 111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 5204434901765395806387504993087354285242127186750073442109883430040235252546421185711099507937995193 [(5204434901765395806387504993087354285242127186750073442109883430040235252546421185711099507937995193,1,2)] (mS p737)
set_option maxRecDepth 16384 in
private theorem p765:Nat.Prime 242388985844483226682179714465774675198758968392476245879387240643785146402947450067868916036455303471010277293:=pl2 368 6 242388985844483226682179714465774675198758968392476245879387240643785146402947450067868916036455303471010277293 9850808170547152185734362125732531707663129659126889615516022134592584995649331466628826954257307301918649 3 5 [(9850808170547152185734362125732531707663129659126889615516022134592584995649331466628826954257307301918649,1)] (mS p757)
private theorem p766:Nat.Prime 1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 47 1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179 [(8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179,1,2)] (mS p708)
private theorem p767:Nat.Prime 11111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 47 11111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111 25759992393978211998585330404482509465 19604367038709278370010027217306134577 [(3,1,2),(5,1,7),(139,1,2),(347,1,2),(25385185093,1,2),(1402587170238604267699,1,2)] (mC p1 (mC p2 (mC p33 (mC p58 (mC p423 (mS p529))))))
set_option maxRecDepth 16384 in
private theorem p768:Nat.Prime 111111111111111111111111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 376 5 111111111111111111111111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111 1036651270073207234575249018788839850307888329835298753649105769271996054355988318482723364823398701991529 5 21 [(1036651270073207234575249018788839850307888329835298753649105769271996054355988318482723364823398701991529,1)] (mS p753)
set_option maxRecDepth 16384 in
private theorem p769:Nat.Prime 1111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 384 7 1111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 242388985844483226682179714465774675198758968392476245879387240643785146402947450067868916036455303471010277293 5 21 [(242388985844483226682179714465774675198758968392476245879387240643785146402947450067868916036455303471010277293,1)] (mS p765)
set_option maxRecDepth 2048 in
private theorem p770:Nat.Prime 2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603:=pp2 48 2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603 475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061 [(475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061,1,2)] (mS p744)
set_option maxRecDepth 16384 in
private theorem p771:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111:=pl2 384 6 11111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111 21239840664478877531381595238145590128912946105625149270195647860785401149146780233318716231 9 77 [(21239840664478877531381595238145590128912946105625149270195647860785401149146780233318716231,1)] (mS p714)
set_option maxRecDepth 2048 in
private theorem p772:Nat.Prime 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131:=pp3 48 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131 317327313206469732785033355733879870461 151882685073878457435353416513639998270 [(3,3,3),(13096088153,1,2),(479002122821,1,2),(1873547303035411,1,2)] (mC p1 (mC p418 (mC p438 (mS p489))))
set_option maxRecDepth 16384 in
private theorem p773:Nat.Prime 89861550309438248490550608677211020979976150744547875088850607868521768511254709868505593432199010983777294322637113:=pl2 392 6 89861550309438248490550608677211020979976150744547875088850607868521768511254709868505593432199010983777294322637113 10838105610971117062881214106047587598838745432051735906257901775933032147144509 3 5 [(10838105610971117062881214106047587598838745432051735906257901775933032147144509,1)] (mS p687)
set_option maxRecDepth 16384 in
private theorem p774:Nat.Prime 111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111:=pl2 392 6 111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111 2676178790923403502527137041699297314664395725572980050302098837106113850340674348670000157787501512843870509 4 12 [(2676178790923403502527137041699297314664395725572980050302098837106113850340674348670000157787501512843870509,1)] (mS p762)
set_option maxRecDepth 2048 in
private theorem p775:Nat.Prime 1111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 49 1111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111 34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651 [(34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651,1,2)] (mS p741)
set_option maxRecDepth 2048 in
private theorem p776:Nat.Prime 11111111111111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 50 11111111111111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111 2703127927540254645260628059163752461930 673687962754756389088081286099812360652 [(2,1,7),(5,1,11),(19,1,2),(22123,1,2),(69638521,1,2),(9234628742942358351016009,1,2)] (mC p0 (mC p2 (mC p7 (mC p181 (mC p345 (mS p538))))))
set_option maxRecDepth 2048 in
private theorem p777:Nat.Prime 27361944624349230349540633992674112946276737066213990654801432999763866417891866117457714166728915090687061165711871609:=pp3 50 27361944624349230349540633992674112946276737066213990654801432999763866417891866117457714166728915090687061165711871609 3978753690944296119799378638218786547958 3667782492059755925368981065407255533569 [(2,1,3),(3637,1,2),(89107,1,2),(38503597589,1,2),(159426541786732084129,1,2)] (mC p0 (mC p139 (mC p217 (mC p426 (mS p525)))))
set_option maxRecDepth 2048 in
private theorem p778:Nat.Prime 111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 50 111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 157226566883622125554544684702443694895193 50760184629774968679255897292514142724685 [(26927,1,2),(20194061,1,2),(82301144079827,1,2),(3513244903477697,1,2)] (mC p187 (mC p330 (mC p476 (mS p496))))
set_option maxRecDepth 2048 in
private theorem p779:Nat.Prime 178895228935802373725013703374536482461827336049678489494563016202183094257749383527041087225020143602778171347281436543:=pp2 50 178895228935802373725013703374536482461827336049678489494563016202183094257749383527041087225020143602778171347281436543 82713866486429133061905125336571141984706235932515667433649506074812391 [(82713866486429133061905125336571141984706235932515667433649506074812391,1,2)] (mS p665)
set_option maxRecDepth 2048 in
private theorem p780:Nat.Prime 1777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777:=pp3 50 1777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777 17098395514929951864895682711517367148016 2912645756397561029538267668047484505812 [(2,4,5),(3,1,2),(7,1,3),(11,1,2),(13,1,2),(31,1,2),(37,1,2),(41,1,2),(61,1,2),(73,1,2),(101,1,2),(137,1,2),(211,1,2),(241,1,2),(271,1,2),(3541,1,2),(9091,1,2),(9901,1,2),(27961,1,2)] (mC p0 (mC p1 (mC p3 (mC p4 (mC p5 (mC p10 (mC p11 (mC p12 (mC p17 (mC p20 (mC p25 (mC p32 (mC p42 (mC p48 (mC p50 (mC p138 (mC p168 (mC p170 (mS p190)))))))))))))))))))
set_option maxRecDepth 2048 in
private theorem p781:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111:=pp2 51 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111 2760546521863401479694832534036408471595529465049954899410195090947563452294740818259954448195206171 [(2760546521863401479694832534036408471595529465049954899410195090947563452294740818259954448195206171,1,2)] (mS p736)
set_option maxRecDepth 16384 in
private theorem p782:Nat.Prime 37037037037037037037037037237037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037:=pl2 408 5 37037037037037037037037037237037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037 354361360804152674341089120375012551780969103301814679644442382468598688347595964771569787838076989323319 3 5 [(354361360804152674341089120375012551780969103301814679644442382468598688347595964771569787838076989323319,1)] (mS p752)
set_option maxRecDepth 2048 in
private theorem p783:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111:=pp2 51 111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111 89861550309438248490550608677211020979976150744547875088850607868521768511254709868505593432199010983777294322637113 [(89861550309438248490550608677211020979976150744547875088850607868521768511254709868505593432199010983777294322637113,1,2)] (mS p773)
set_option maxRecDepth 2048 in
private theorem p784:Nat.Prime 833166699993334666400053322668799573418649603412650803172698793574618409651403052722788775578217689796873958541625008331667:=pp2 52 833166699993334666400053322668799573418649603412650803172698793574618409651403052722788775578217689796873958541625008331667 31083014522695194737329093759772946598722341211085439488101541132399727622120985099560374718038977069031 [(31083014522695194737329093759772946598722341211085439488101541132399727622120985099560374718038977069031,1,2)] (mS p750)
set_option maxRecDepth 2048 in
private theorem p785:Nat.Prime 848260747980979373604215648683237968340538044538901691106939329850804458296642290444043047656461402758041115490937838632433:=pp2 52 848260747980979373604215648683237968340538044538901691106939329850804458296642290444043047656461402758041115490937838632433 5556580786668467649689122978237521906142671369231871164846747999746076230501872716596579382133 [(5556580786668467649689122978237521906142671369231871164846747999746076230501872716596579382133,1,2)] (mS p721)
set_option maxRecDepth 2048 in
private theorem p786:Nat.Prime 1111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 52 1111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 37037037037037037037037037237037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037 [(37037037037037037037037037237037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037037,1,2)] (mS p782)
set_option maxRecDepth 16384 in
private theorem p787:Nat.Prime 6613756613756613756613756613756613756613756613756613756613994708994708994708994708994708994708994708994708994708994708994709:=pl2 416 8 6613756613756613756613756613756613756613756613756613756613994708994708994708994708994708994708994708994708994708994708994709 178895228935802373725013703374536482461827336049678489494563016202183094257749383527041087225020143602778171347281436543 6 32 [(178895228935802373725013703374536482461827336049678489494563016202183094257749383527041087225020143602778171347281436543,1)] (mS p779)
set_option maxRecDepth 2048 in
private theorem p788:Nat.Prime 11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 52 11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789 [(142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789,1,2)] (mS p727)
set_option maxRecDepth 16384 in
private theorem p789:Nat.Prime 34374115579528919538700491993826114159498565865327972431900346734764521959412641867588633531143804066795635867884878953969037:=pl2 416 5 34374115579528919538700491993826114159498565865327972431900346734764521959412641867588633531143804066795635867884878953969037 1163133707059660973744404702159155289193056275041122586451341927972168345433845591336758606160076439 3 5 [(1163133707059660973744404702159155289193056275041122586451341927972168345433845591336758606160076439,1)] (mS p734)
set_option maxRecDepth 2048 in
private theorem p790:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111:=pp2 52 111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111 27361944624349230349540633992674112946276737066213990654801432999763866417891866117457714166728915090687061165711871609 [(27361944624349230349540633992674112946276737066213990654801432999763866417891866117457714166728915090687061165711871609,1,2)] (mS p777)
set_option maxRecDepth 16384 in
private theorem p791:Nat.Prime 1111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111:=pl2 424 9 1111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111 6613756613756613756613756613756613756613756613756613756613994708994708994708994708994708994708994708994708994708994708994709 11 117 [(6613756613756613756613756613756613756613756613756613756613994708994708994708994708994708994708994708994708994708994708994709,1)] (mS p787)
set_option maxRecDepth 2048 in
private theorem p792:Nat.Prime 4208754208754209132996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996633:=pp2 53 4208754208754209132996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996633 305766175598526144488500381282158909675326046199198749587487532610585318969775465462477891967 [(305766175598526144488500381282158909675326046199198749587487532610585318969775465462477891967,1,2)] (mS p717)
set_option maxRecDepth 16384 in
private theorem p793:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111:=pl2 424 6 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111 833166699993334666400053322668799573418649603412650803172698793574618409651403052722788775578217689796873958541625008331667 4 12 [(833166699993334666400053322668799573418649603412650803172698793574618409651403052722788775578217689796873958541625008331667,1)] (mS p784)
set_option maxRecDepth 2048 in
private theorem p794:Nat.Prime 20400670988942553935181386350831873138589939971160585671121890882911847222034247085179235296137896736330888827557055019110013651:=pp2 53 20400670988942553935181386350831873138589939971160585671121890882911847222034247085179235296137896736330888827557055019110013651 848260747980979373604215648683237968340538044538901691106939329850804458296642290444043047656461402758041115490937838632433 [(848260747980979373604215648683237968340538044538901691106939329850804458296642290444043047656461402758041115490937838632433,1,2)] (mS p785)
set_option maxRecDepth 2048 in
private theorem p795:Nat.Prime 111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 54 111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 7569252365125195343705314026075640595780570 7213384576339254130308261661724501400256762 [(2,1,17),(5,1,2),(43,1,2),(7394873,1,2),(1240531601279,1,2),(1918871877008848053197,1,2)] (mC p0 (mC p2 (mC p13 (mC p309 (mC p441 (mS p530))))))
set_option maxRecDepth 16384 in
private theorem p796:Nat.Prime 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 432 11 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 4208754208754209132996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996633 21 437 [(4208754208754209132996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996632996633,1)] (mS p792)
set_option maxRecDepth 16384 in
private theorem p797:Nat.Prime 11111111111111111611111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 440 6 11111111111111111611111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 763465819905820082886303794657954038902068156536698519535025061404949058318473663319995523032913919551 4 12 [(763465819905820082886303794657954038902068156536698519535025061404949058318473663319995523032913919551,1)] (mS p745)
set_option maxRecDepth 2048 in
private theorem p798:Nat.Prime 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913:=pp2 55 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131 [(16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131,1,2)] (mS p772)
set_option maxRecDepth 2048 in
private theorem p799:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111:=pp3 55 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111 83372404892838639251578919293101069925086845 53286159472992129353397015335753423451307612 [(5,1,3),(4973,1,2),(1366463149,1,2),(54231622013,1,2),(45246328827330472069,1,2)] (mC p2 (mC p152 (mC p391 (mC p428 (mS p524)))))
set_option maxRecDepth 16384 in
private theorem p800:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111111:=pl3 440 7 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111111 551337192595227105053864412759417497968802184 5 21 364120336284949578287983369269947147659731745 187216856310277526765881043489470350309070439 [(2,3),(3,1),(55225361,1),(9886780061,1),(5407923481981,1),(7780044377491,1)] (mC p0 (mC p1 (mC p340 (mC p416 (mC p453 (mS p456))))))
set_option maxRecDepth 16384 in
private theorem p801:Nat.Prime 3551370004170233268186039910700444545536265613232569967438011299968845147446275089443676388428419896656803372068773490110927948070259:=pl3 448 6 3551370004170233268186039910700444545536265613232569967438011299968845147446275089443676388428419896656803372068773490110927948070259 2489655093172792107077381077279816338138857863 4 12 468371161247419757225052512998986682493614881 2021283931925372349852328564280829655645242982 [(46681,1),(168347,1),(12882619,1),(8754429305437,1),(2809064106929603,1)] (mC p197 (mC p231 (mC p322 (mC p459 (mS p492)))))
set_option maxRecDepth 2048 in
private theorem p802:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111111111111111:=pp2 56 11111111111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111111111111111 51591444101024014240357055604487572014154114749837945618796616318402759383881419520551564387790739984008461 [(51591444101024014240357055604487572014154114749837945618796616318402759383881419520551564387790739984008461,1,2)] (mS p759)
set_option maxRecDepth 2048 in
private theorem p803:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111:=pp2 56 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111 2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603 [(2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603,1,2)] (mS p770)
set_option maxRecDepth 16384 in
private theorem p804:Nat.Prime 1111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 456 10 1111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111 34374115579528919538700491993826114159498565865327972431900346734764521959412641867588633531143804066795635867884878953969037 17 285 [(34374115579528919538700491993826114159498565865327972431900346734764521959412641867588633531143804066795635867884878953969037,1)] (mS p789)
set_option maxRecDepth 2048 in
private theorem p805:Nat.Prime 11111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 57 11111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 3090557520822766979522225244630507999453134189 1632414486660874899993802203793900727041491385 [(53,1,2),(199,1,2),(369214847,1,2),(205887993019,1,2),(3854763234072192907859,1,2)] (mC p15 (mC p41 (mC p373 (mC p433 (mS p531)))))
set_option maxRecDepth 16384 in
private theorem p806:Nat.Prime 53730855696115474056593635687604506514328944597040074621412390765170369797241242945138647100038256369256021079689306700022781882815152961:=pl2 456 9 53730855696115474056593635687604506514328944597040074621412390765170369797241242945138647100038256369256021079689306700022781882815152961 42584035300975960253693571659776945716273694474424185089444182110062195734932137604949770905227 15 221 [(42584035300975960253693571659776945716273694474424185089444182110062195734932137604949770905227,1)] (mS p725)
set_option maxRecDepth 2048 in
private theorem p807:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111:=pp3 57 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111 5360540634575583889347509857055997807809376170 840972919268620260973090990272364636024099513 [(2,1,7),(5,1,3),(7,1,2),(11,1,2),(13,1,2),(73,1,2),(101,1,2),(137,1,2),(119813,1,2),(15033677,1,2),(85084381,1,2),(3459319798956457,1,2)] (mC p0 (mC p2 (mC p3 (mC p4 (mC p5 (mC p20 (mC p25 (mC p32 (mC p224 (mC p326 (mC p350 (mS p495))))))))))))
set_option maxRecDepth 2048 in
private theorem p808:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 58 1111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111 1806931239488369307069409001833936547653448667335079936999114609773263784058998641636675808301372287097091 [(1806931239488369307069409001833936547653448667335079936999114609773263784058998641636675808301372287097091,1,2)] (mS p756)
set_option maxRecDepth 2048 in
private theorem p809:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111:=pp2 58 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111 9435268449871825460340052191545394624846582886844813202405737764505474262962024049986525236055945473 [(9435268449871825460340052191545394624846582886844813202405737764505474262962024049986525236055945473,1,2)] (mS p738)
set_option maxRecDepth 2048 in
private theorem p810:Nat.Prime 111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 59 111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 64893496339850793080099266440149158851514612210 40590108935034275632617933340951004810916192609 [(2,1,7),(5,1,2),(13,1,2),(659,2,2),(3575609,1,2),(57535253,1,2),(1742746606151,1,2),(3206038237091,1,2)] (mC p0 (mC p2 (mC p5 (mC p79 (mC p295 (mC p342 (mC p445 (mS p449))))))))
set_option maxRecDepth 2048 in
private theorem p811:Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111:=pp3 59 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 149427654753654824231447193797255114212704280730 142701595804701723993175964397537109515264021616 [(2,1,19),(5,1,2),(101,1,2),(5791935967,1,2),(89831888335472531,1,2),(284351370444602249,1,2)] (mC p0 (mC p2 (mC p25 (mC p410 (mC p509 (mS p512))))))
set_option maxRecDepth 16384 in
private theorem p812:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111:=pl2 472 6 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111 53730855696115474056593635687604506514328944597040074621412390765170369797241242945138647100038256369256021079689306700022781882815152961 4 12 [(53730855696115474056593635687604506514328944597040074621412390765170369797241242945138647100038256369256021079689306700022781882815152961,1)] (mS p806)
set_option maxRecDepth 2048 in
private theorem p813:Nat.Prime 111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp3 60 111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 766083486223462393846147789828032188670763777674 76478286420382497374711796702373077848383772840 [(2,1,3),(3,3,2),(11,1,2),(1892765434069,1,2),(10007097321731681,1,2),(68090219799661289,1,2)] (mC p0 (mC p1 (mC p4 (mC p446 (mC p501 (mS p506))))))
set_option maxRecDepth 2048 in
private theorem p814:Nat.Prime 1111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pp2 60 1111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 3551370004170233268186039910700444545536265613232569967438011299968845147446275089443676388428419896656803372068773490110927948070259 [(3551370004170233268186039910700444545536265613232569967438011299968845147446275089443676388428419896656803372068773490110927948070259,1,2)] (mS p801)
set_option maxRecDepth 2048 in
private theorem p815:Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111:=pp3 61 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111 3318881854453673769247760568454255971578759663910 41117278280860887760923718430632917428800456061 [(2,1,3),(3,2,2),(5,1,7),(11,1,2),(73,1,2),(101,1,2),(851831,1,2),(125553957084454949,1,2),(4251366228194164907,1,2)] (mC p0 (mC p1 (mC p2 (mC p4 (mC p20 (mC p25 (mC p268 (mC p510 (mS p518)))))))))
set_option maxRecDepth 2048 in
private theorem p816:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111:=pp2 61 111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913 [(14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913,1,2)] (mS p798)
set_option maxRecDepth 16384 in
private theorem p817:Nat.Prime 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999:=pl3 496 6 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 42351647362715016953416125033982098102569580078125 4 12 1055953247036312283850322 0 [(5,71)] (mS p2)
set_option maxRecDepth 16384 in
private theorem p818:Nat.Prime 11111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:=pl2 496 6 11111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 20400670988942553935181386350831873138589939971160585671121890882911847222034247085179235296137896736330888827557055019110013651 4 12 [(20400670988942553935181386350831873138589939971160585671121890882911847222034247085179235296137896736330888827557055019110013651,1)] (mS p794)
set_option maxRecDepth 2048 in
private theorem p819:Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111:=pp2 62 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111 14472055311593150817917044087392818101657344916553309519839153397655397517735849826662848360355137965551 [(14472055311593150817917044087392818101657344916553309519839153397655397517735849826662848360355137965551,1,2)] (mS p749)
private theorem c31:IsCandidate 31 1111111111111811111111111111111∧1111111111111811111111111111111<2*10^(31-1):=isCand_1e1' (n:=31) (e:=8) (k:=17) p546
private theorem c32:IsCandidate 32 11111111111111111011111111111111∧11111111111111111011111111111111<2*10^(32-1):=isCand_1e1' (n:=32) (e:=0) (k:=14) p548
private theorem c33:IsCandidate 33 111111111111111111111111111116111∧111111111111111111111111111116111<2*10^(33-1):=isCand_1e1' (n:=33) (e:=6) (k:=3) p549
private theorem c34:IsCandidate 34 1111111111111111111111111111111121∧1111111111111111111111111111111121<2*10^(34-1):=isCand_1e1' (n:=34) (e:=2) (k:=1) p552
private theorem c35:IsCandidate 35 11111111111111111111111119111111111∧11111111111111111111111119111111111<2*10^(35-1):=isCand_1e1' (n:=35) (e:=9) (k:=9) p554
private theorem c36:IsCandidate 36 111111111111111111111111111111611111∧111111111111111111111111111111611111<2*10^(36-1):=isCand_1e1' (n:=36) (e:=6) (k:=5) p558
private theorem c37:IsCandidate 37 1111111111111111111111111111151111111∧1111111111111111111111111111151111111<2*10^(37-1):=isCand_1e1' (n:=37) (e:=5) (k:=7) p561
private theorem c38:IsCandidate 38 11111111111111111111111111110111111111∧11111111111111111111111111110111111111<2*10^(38-1):=isCand_1e1' (n:=38) (e:=0) (k:=9) p565
private theorem c39:IsCandidate 39 111111111611111111111111111111111111111∧111111111611111111111111111111111111111<2*10^(39-1):=isCand_1e1' (n:=39) (e:=6) (k:=29) p569
private theorem c40:IsCandidate 40 1111211111111111111111111111111111111111∧1111211111111111111111111111111111111111<2*10^(40-1):=isCand_1e1' (n:=40) (e:=2) (k:=35) p573
private theorem c41:IsCandidate 41 11111114111111111111111111111111111111111∧11111114111111111111111111111111111111111<2*10^(41-1):=isCand_1e1' (n:=41) (e:=4) (k:=33) p578
private theorem c42:IsCandidate 42 111111111111111111111101111111111111111111∧111111111111111111111101111111111111111111<2*10^(42-1):=isCand_1e1' (n:=42) (e:=0) (k:=19) p581
private theorem c43:IsCandidate 43 1777777777777777777777777777777777777777777∧1777777777777777777777777777777777777777777<2*10^(43-1):=isCand_1d' (n:=43) (d:=7) p583
private theorem c44:IsCandidate 44 11111111111111111111119111111111111111111111∧11111111111111111111119111111111111111111111<2*10^(44-1):=isCand_1e1' (n:=44) (e:=9) (k:=21) p585
private theorem c45:IsCandidate 45 111111111151111111111111111111111111111111111∧111111111151111111111111111111111111111111111<2*10^(45-1):=isCand_1e1' (n:=45) (e:=5) (k:=34) p588
private theorem c46:IsCandidate 46 1111111111111111111111111111111111111112111111∧1111111111111111111111111111111111111112111111<2*10^(46-1):=isCand_1e1' (n:=46) (e:=2) (k:=6) p592
private theorem c47:IsCandidate 47 11111111111111111131111111111111111111111111111∧11111111111111111131111111111111111111111111111<2*10^(47-1):=isCand_1e1' (n:=47) (e:=3) (k:=28) p594
private theorem c48:IsCandidate 48 111111111111111111111116111111111111111111111111∧111111111111111111111116111111111111111111111111<2*10^(48-1):=isCand_1e1' (n:=48) (e:=6) (k:=24) p596
private theorem c49:IsCandidate 49 1111181111111111111111111111111111111111111111111∧1111181111111111111111111111111111111111111111111<2*10^(49-1):=isCand_1e1' (n:=49) (e:=8) (k:=43) p600
private theorem c50:IsCandidate 50 11111111111111111111111111111111111111111111191111∧11111111111111111111111111111111111111111111191111<2*10^(50-1):=isCand_1e1' (n:=50) (e:=9) (k:=4) p604
private theorem c51:IsCandidate 51 111111111111111111111111111111111111111811111111111∧111111111111111111111111111111111111111811111111111<2*10^(51-1):=isCand_1e1' (n:=51) (e:=8) (k:=11) p608
private theorem c52:IsCandidate 52 1111111111111111111111111111111111111111211111111111∧1111111111111111111111111111111111111111211111111111<2*10^(52-1):=isCand_1e1' (n:=52) (e:=2) (k:=11) p611
private theorem c53:IsCandidate 53 11111111111111111114111111111111111111111111111111111∧11111111111111111114111111111111111111111111111111111<2*10^(53-1):=isCand_1e1' (n:=53) (e:=4) (k:=33) p614
private theorem c54:IsCandidate 54 111111211111111111111111111111111111111111111111111111∧111111211111111111111111111111111111111111111111111111<2*10^(54-1):=isCand_1e1' (n:=54) (e:=2) (k:=47) p616
private theorem c55:IsCandidate 55 1777777777777777777777777777777777777777777777777777777∧1777777777777777777777777777777777777777777777777777777<2*10^(55-1):=isCand_1d' (n:=55) (d:=7) p619
private theorem c56:IsCandidate 56 11111111111111111111111111111111111111111111111111111141∧11111111111111111111111111111111111111111111111111111141<2*10^(56-1):=isCand_1e1' (n:=56) (e:=4) (k:=1) p620
private theorem c57:IsCandidate 57 111111111111111111111111111111111111111111111611111111111∧111111111111111111111111111111111111111111111611111111111<2*10^(57-1):=isCand_1e1' (n:=57) (e:=6) (k:=11) p624
private theorem c58:IsCandidate 58 1111111112111111111111111111111111111111111111111111111111∧1111111112111111111111111111111111111111111111111111111111<2*10^(58-1):=isCand_1e1' (n:=58) (e:=2) (k:=48) p628
private theorem c59:IsCandidate 59 11111111111111911111111111111111111111111111111111111111111∧11111111111111911111111111111111111111111111111111111111111<2*10^(59-1):=isCand_1e1' (n:=59) (e:=9) (k:=44) p630
private theorem c60:IsCandidate 60 111111511111111111111111111111111111111111111111111111111111∧111111511111111111111111111111111111111111111111111111111111<2*10^(60-1):=isCand_1e1' (n:=60) (e:=5) (k:=53) p634
private theorem c61:IsCandidate 61 1111111111111111111111111111111111111117111111111111111111111∧1111111111111111111111111111111111111117111111111111111111111<2*10^(61-1):=isCand_1e1' (n:=61) (e:=7) (k:=21) p637
private theorem c62:IsCandidate 62 11111111111111111111011111111111111111111111111111111111111111∧11111111111111111111011111111111111111111111111111111111111111<2*10^(62-1):=isCand_1e1' (n:=62) (e:=0) (k:=41) p641
private theorem c63:IsCandidate 63 111111111111111111111111111111111111111111111111131111111111111∧111111111111111111111111111111111111111111111111131111111111111<2*10^(63-1):=isCand_1e1' (n:=63) (e:=3) (k:=13) p642
private theorem c64:IsCandidate 64 1111111111111111111111111112111111111111111111111111111111111111∧1111111111111111111111111112111111111111111111111111111111111111<2*10^(64-1):=isCand_1e1' (n:=64) (e:=2) (k:=36) p644
private theorem c65:IsCandidate 65 11111111111111111111111111111111111111111111111111111171111111111∧11111111111111111111111111111111111111111111111111111171111111111<2*10^(65-1):=isCand_1e1' (n:=65) (e:=7) (k:=10) p645
private theorem c66:IsCandidate 66 115111111111111111111111111111111111111111111111111111111111111111∧115111111111111111111111111111111111111111111111111111111111111111<2*10^(66-1):=isCand_1e1' (n:=66) (e:=5) (k:=63) p648
private theorem c67:IsCandidate 67 1111111111111111111111111111111111111111111141111111111111111111111∧1111111111111111111111111111111111111111111141111111111111111111111<2*10^(67-1):=isCand_1e1' (n:=67) (e:=4) (k:=22) p650
private theorem c68:IsCandidate 68 11111101111111111111111111111111111111111111111111111111111111111111∧11111101111111111111111111111111111111111111111111111111111111111111<2*10^(68-1):=isCand_1e1' (n:=68) (e:=0) (k:=61) p654
private theorem c69:IsCandidate 69 131111111111111111111111111111111111111111111111111111111111111111111∧131111111111111111111111111111111111111111111111111111111111111111111<2*10^(69-1):=isCand_1e1' (n:=69) (e:=3) (k:=67) p658
private theorem c70:IsCandidate 70 1111111111111111111111111111111111115111111111111111111111111111111111∧1111111111111111111111111111111111115111111111111111111111111111111111<2*10^(70-1):=isCand_1e1' (n:=70) (e:=5) (k:=33) p660
private theorem c71:IsCandidate 71 11111111111111111111111111111111111111111111111111111111111119111111111∧11111111111111111111111111111111111111111111111111111111111119111111111<2*10^(71-1):=isCand_1e1' (n:=71) (e:=9) (k:=9) p662
private theorem c72:IsCandidate 72 111111111111111111111111111111111111111111111111111112111111111111111111∧111111111111111111111111111111111111111111111111111112111111111111111111<2*10^(72-1):=isCand_1e1' (n:=72) (e:=2) (k:=18) p667
private theorem c73:IsCandidate 73 1111111111711111111111111111111111111111111111111111111111111111111111111∧1111111111711111111111111111111111111111111111111111111111111111111111111<2*10^(73-1):=isCand_1e1' (n:=73) (e:=7) (k:=62) p673
private theorem c74:IsCandidate 74 11111111111111111111111111111111111111111111111111111111111111111116111111∧11111111111111111111111111111111111111111111111111111111111111111116111111<2*10^(74-1):=isCand_1e1' (n:=74) (e:=6) (k:=6) p674
private theorem c75:IsCandidate 75 111111111111111111111111111111111111111111111111111111111111111121111111111∧111111111111111111111111111111111111111111111111111111111111111121111111111<2*10^(75-1):=isCand_1e1' (n:=75) (e:=2) (k:=10) p675
private theorem c76:IsCandidate 76 1111111111111111111111111111111111111111111111111111111111111111111111114111∧1111111111111111111111111111111111111111111111111111111111111111111111114111<2*10^(76-1):=isCand_1e1' (n:=76) (e:=4) (k:=3) p677
private theorem c77:IsCandidate 77 11111111111111111111111111111111311111111111111111111111111111111111111111111∧11111111111111111111111111111111311111111111111111111111111111111111111111111<2*10^(77-1):=isCand_1e1' (n:=77) (e:=3) (k:=44) p679
private theorem c78:IsCandidate 78 111111111111111111111111111111111111111111111111111111111111111111111111112111∧111111111111111111111111111111111111111111111111111111111111111111111111112111<2*10^(78-1):=isCand_1e1' (n:=78) (e:=2) (k:=3) p681
private theorem c79:IsCandidate 79 1111111111111111111117111111111111111111111111111111111111111111111111111111111∧1111111111111111111117111111111111111111111111111111111111111111111111111111111<2*10^(79-1):=isCand_1e1' (n:=79) (e:=7) (k:=57) p684
private theorem c80:IsCandidate 80 11111111111111111111111111111111111111111111111111111111111111116111111111111111∧11111111111111111111111111111111111111111111111111111111111111116111111111111111<2*10^(80-1):=isCand_1e1' (n:=80) (e:=6) (k:=15) p688
private theorem c81:IsCandidate 81 111111111111111111111111111111111111111111111111111111111111111111911111111111111∧111111111111111111111111111111111111111111111111111111111111111111911111111111111<2*10^(81-1):=isCand_1e1' (n:=81) (e:=9) (k:=14) p689
private theorem c82:IsCandidate 82 1111111111111111111111111111111111111111111111111111111111111111811111111111111111∧1111111111111111111111111111111111111111111111111111111111111111811111111111111111<2*10^(82-1):=isCand_1e1' (n:=82) (e:=8) (k:=17) p692
private theorem c83:IsCandidate 83 11111111111111911111111111111111111111111111111111111111111111111111111111111111111∧11111111111111911111111111111111111111111111111111111111111111111111111111111111111<2*10^(83-1):=isCand_1e1' (n:=83) (e:=9) (k:=68) p694
private theorem c84:IsCandidate 84 111111111111111111111111111111111111111111111111111111111511111111111111111111111111∧111111111111111111111111111111111111111111111111111111111511111111111111111111111111<2*10^(84-1):=isCand_1e1' (n:=84) (e:=5) (k:=26) p695
private theorem c85:IsCandidate 85 1111111111111111111111111111111111111111111111111115111111111111111111111111111111111∧1111111111111111111111111111111111111111111111111115111111111111111111111111111111111<2*10^(85-1):=isCand_1e1' (n:=85) (e:=5) (k:=33) p698
private theorem c86:IsCandidate 86 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111101<2*10^(86-1):=isCand_1e1' (n:=86) (e:=0) (k:=1) p701
private theorem c87:IsCandidate 87 111111111111111111111111151111111111111111111111111111111111111111111111111111111111111∧111111111111111111111111151111111111111111111111111111111111111111111111111111111111111<2*10^(87-1):=isCand_1e1' (n:=87) (e:=5) (k:=61) p702
private theorem c88:IsCandidate 88 1111111411111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111411111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(88-1):=isCand_1e1' (n:=88) (e:=4) (k:=80) p705
private theorem c89:IsCandidate 89 11111111111111111111111111111111111111111111111131111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111131111111111111111111111111111111111111111<2*10^(89-1):=isCand_1e1' (n:=89) (e:=3) (k:=40) p709
private theorem c90:IsCandidate 90 111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111<2*10^(90-1):=isCand_1e1' (n:=90) (e:=3) (k:=47) p710
private theorem c91:IsCandidate 91 1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111<2*10^(91-1):=isCand_1e1' (n:=91) (e:=5) (k:=45) p712
private theorem c92:IsCandidate 92 17777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777∧17777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777<2*10^(92-1):=isCand_1d' (n:=92) (d:=7) p713
private theorem c93:IsCandidate 93 111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111<2*10^(93-1):=isCand_1e1' (n:=93) (e:=5) (k:=22) p716
private theorem c94:IsCandidate 94 1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111<2*10^(94-1):=isCand_1e1' (n:=94) (e:=8) (k:=69) p718
private theorem c95:IsCandidate 95 11111111111111111111114111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111114111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(95-1):=isCand_1e1' (n:=95) (e:=4) (k:=72) p722
private theorem c96:IsCandidate 96 111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111<2*10^(96-1):=isCand_1e1' (n:=96) (e:=9) (k:=40) p726
private theorem c97:IsCandidate 97 1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111<2*10^(97-1):=isCand_1e1' (n:=97) (e:=8) (k:=67) p728
private theorem c98:IsCandidate 98 11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111<2*10^(98-1):=isCand_1e1' (n:=98) (e:=0) (k:=65) p730
private theorem c99:IsCandidate 99 111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(99-1):=isCand_1e1' (n:=99) (e:=5) (k:=94) p732
private theorem c100:IsCandidate 100 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(100-1):=isCand_1e1' (n:=100) (e:=2) (k:=83) p733
private theorem c101:IsCandidate 101 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111<2*10^(101-1):=isCand_1e1' (n:=101) (e:=7) (k:=6) p739
private theorem c102:IsCandidate 102 111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111<2*10^(102-1):=isCand_1e1' (n:=102) (e:=0) (k:=32) p742
private theorem c103:IsCandidate 103 1111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111111111<2*10^(103-1):=isCand_1e1' (n:=103) (e:=7) (k:=55) p746
private theorem c104:IsCandidate 104 11111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111<2*10^(104-1):=isCand_1e1' (n:=104) (e:=4) (k:=32) p747
private theorem c105:IsCandidate 105 111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111<2*10^(105-1):=isCand_1e1' (n:=105) (e:=3) (k:=53) p751
private theorem c106:IsCandidate 106 1111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111∧1111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111<2*10^(106-1):=isCand_1e1' (n:=106) (e:=8) (k:=22) p754
private theorem c107:IsCandidate 107 11111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111<2*10^(107-1):=isCand_1e1' (n:=107) (e:=6) (k:=59) p758
private theorem c108:IsCandidate 108 111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111<2*10^(108-1):=isCand_1e1' (n:=108) (e:=3) (k:=34) p760
private theorem c109:IsCandidate 109 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111∧1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111<2*10^(109-1):=isCand_1e1' (n:=109) (e:=4) (k:=10) p761
private theorem c110:IsCandidate 110 11111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(110-1):=isCand_1e1' (n:=110) (e:=3) (k:=76) p763
private theorem c111:IsCandidate 111 111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(111-1):=isCand_1e1' (n:=111) (e:=6) (k:=90) p764
private theorem c112:IsCandidate 112 1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(112-1):=isCand_1e1' (n:=112) (e:=5) (k:=102) p766
private theorem c113:IsCandidate 113 11111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(113-1):=isCand_1e1' (n:=113) (e:=0) (k:=73) p767
private theorem c114:IsCandidate 114 111111111111111111111111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111111111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(114-1):=isCand_1e1' (n:=114) (e:=3) (k:=84) p768
private theorem c115:IsCandidate 115 1111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(115-1):=isCand_1e1' (n:=115) (e:=8) (k:=89) p769
private theorem c116:IsCandidate 116 11111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111<2*10^(116-1):=isCand_1e1' (n:=116) (e:=4) (k:=38) p771
private theorem c117:IsCandidate 117 111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111<2*10^(117-1):=isCand_1e1' (n:=117) (e:=8) (k:=61) p774
private theorem c118:IsCandidate 118 1111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(118-1):=isCand_1e1' (n:=118) (e:=2) (k:=75) p775
private theorem c119:IsCandidate 119 11111111111111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(119-1):=isCand_1e1' (n:=119) (e:=7) (k:=83) p776
private theorem c120:IsCandidate 120 111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(120-1):=isCand_1e1' (n:=120) (e:=3) (k:=103) p778
private theorem c121:IsCandidate 121 1777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777∧1777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777<2*10^(121-1):=isCand_1d' (n:=121) (d:=7) p780
private theorem c122:IsCandidate 122 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111<2*10^(122-1):=isCand_1e1' (n:=122) (e:=7) (k:=27) p781
private theorem c123:IsCandidate 123 111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111<2*10^(123-1):=isCand_1e1' (n:=123) (e:=9) (k:=55) p783
private theorem c124:IsCandidate 124 1111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(124-1):=isCand_1e1' (n:=124) (e:=7) (k:=96) p786
private theorem c125:IsCandidate 125 11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(125-1):=isCand_1e1' (n:=125) (e:=7) (k:=100) p788
private theorem c126:IsCandidate 126 111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111<2*10^(126-1):=isCand_1e1' (n:=126) (e:=0) (k:=44) p790
private theorem c127:IsCandidate 127 1111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111<2*10^(127-1):=isCand_1e1' (n:=127) (e:=5) (k:=67) p791
private theorem c128:IsCandidate 128 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111<2*10^(128-1):=isCand_1e1' (n:=128) (e:=3) (k:=25) p793
private theorem c129:IsCandidate 129 111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(129-1):=isCand_1e1' (n:=129) (e:=0) (k:=109) p795
private theorem c130:IsCandidate 130 1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(130-1):=isCand_1e1' (n:=130) (e:=2) (k:=113) p796
private theorem c131:IsCandidate 131 11111111111111111611111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111611111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(131-1):=isCand_1e1' (n:=131) (e:=6) (k:=113) p797
private theorem c132:IsCandidate 132 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111<2*10^(132-1):=isCand_1e1' (n:=132) (e:=3) (k:=26) p799
private theorem c133:IsCandidate 133 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111111∧1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111111<2*10^(133-1):=isCand_1e1' (n:=133) (e:=8) (k:=11) p800
private theorem c134:IsCandidate 134 11111111111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111111111111111<2*10^(134-1):=isCand_1e1' (n:=134) (e:=4) (k:=50) p802
private theorem c135:IsCandidate 135 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111<2*10^(135-1):=isCand_1e1' (n:=135) (e:=6) (k:=42) p803
private theorem c136:IsCandidate 136 1111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(136-1):=isCand_1e1' (n:=136) (e:=8) (k:=82) p804
private theorem c137:IsCandidate 137 11111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(137-1):=isCand_1e1' (n:=137) (e:=3) (k:=89) p805
private theorem c138:IsCandidate 138 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111<2*10^(138-1):=isCand_1e1' (n:=138) (e:=0) (k:=9) p807
private theorem c139:IsCandidate 139 1111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(139-1):=isCand_1e1' (n:=139) (e:=5) (k:=75) p808
private theorem c140:IsCandidate 140 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111<2*10^(140-1):=isCand_1e1' (n:=140) (e:=0) (k:=43) p809
private theorem c141:IsCandidate 141 111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(141-1):=isCand_1e1' (n:=141) (e:=9) (k:=92) p810
private theorem c142:IsCandidate 142 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111∧1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111<2*10^(142-1):=isCand_1e1' (n:=142) (e:=2) (k:=23) p811
private theorem c143:IsCandidate 143 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111<2*10^(143-1):=isCand_1e1' (n:=143) (e:=9) (k:=37) p812
private theorem c144:IsCandidate 144 111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(144-1):=isCand_1e1' (n:=144) (e:=2) (k:=122) p813
private theorem c145:IsCandidate 145 1111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧1111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(145-1):=isCand_1e1' (n:=145) (e:=5) (k:=91) p814
private theorem c146:IsCandidate 146 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111∧11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111<2*10^(146-1):=isCand_1e1' (n:=146) (e:=0) (k:=9) p815
private theorem c147:IsCandidate 147 111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111<2*10^(147-1):=isCand_1e1' (n:=147) (e:=5) (k:=71) p816
private theorem c148:IsCandidate 148 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999∧1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999<2*10^(148-1):=isCand_1d' (n:=148) (d:=9) p817
private theorem c149:IsCandidate 149 11111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111∧11111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111<2*10^(149-1):=isCand_1e1' (n:=149) (e:=9) (k:=103) p818
private theorem c150:IsCandidate 150 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111∧111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111<2*10^(150-1):=isCand_1e1' (n:=150) (e:=0) (k:=12) p819
end A241100H3

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro n hlo hhi hno _ _
  exfalso
  interval_cases n
  · have h := A241100H3.c31; have := hno _ h.1; omega
  · have h := A241100H3.c32; have := hno _ h.1; omega
  · have h := A241100H3.c33; have := hno _ h.1; omega
  · have h := A241100H3.c34; have := hno _ h.1; omega
  · have h := A241100H3.c35; have := hno _ h.1; omega
  · have h := A241100H3.c36; have := hno _ h.1; omega
  · have h := A241100H3.c37; have := hno _ h.1; omega
  · have h := A241100H3.c38; have := hno _ h.1; omega
  · have h := A241100H3.c39; have := hno _ h.1; omega
  · have h := A241100H3.c40; have := hno _ h.1; omega
  · have h := A241100H3.c41; have := hno _ h.1; omega
  · have h := A241100H3.c42; have := hno _ h.1; omega
  · have h := A241100H3.c43; have := hno _ h.1; omega
  · have h := A241100H3.c44; have := hno _ h.1; omega
  · have h := A241100H3.c45; have := hno _ h.1; omega
  · have h := A241100H3.c46; have := hno _ h.1; omega
  · have h := A241100H3.c47; have := hno _ h.1; omega
  · have h := A241100H3.c48; have := hno _ h.1; omega
  · have h := A241100H3.c49; have := hno _ h.1; omega
  · have h := A241100H3.c50; have := hno _ h.1; omega
  · have h := A241100H3.c51; have := hno _ h.1; omega
  · have h := A241100H3.c52; have := hno _ h.1; omega
  · have h := A241100H3.c53; have := hno _ h.1; omega
  · have h := A241100H3.c54; have := hno _ h.1; omega
  · have h := A241100H3.c55; have := hno _ h.1; omega
  · have h := A241100H3.c56; have := hno _ h.1; omega
  · have h := A241100H3.c57; have := hno _ h.1; omega
  · have h := A241100H3.c58; have := hno _ h.1; omega
  · have h := A241100H3.c59; have := hno _ h.1; omega
  · have h := A241100H3.c60; have := hno _ h.1; omega
  · have h := A241100H3.c61; have := hno _ h.1; omega
  · have h := A241100H3.c62; have := hno _ h.1; omega
  · have h := A241100H3.c63; have := hno _ h.1; omega
  · have h := A241100H3.c64; have := hno _ h.1; omega
  · have h := A241100H3.c65; have := hno _ h.1; omega
  · have h := A241100H3.c66; have := hno _ h.1; omega
  · have h := A241100H3.c67; have := hno _ h.1; omega
  · have h := A241100H3.c68; have := hno _ h.1; omega
  · have h := A241100H3.c69; have := hno _ h.1; omega
  · have h := A241100H3.c70; have := hno _ h.1; omega
  · have h := A241100H3.c71; have := hno _ h.1; omega
  · have h := A241100H3.c72; have := hno _ h.1; omega
  · have h := A241100H3.c73; have := hno _ h.1; omega
  · have h := A241100H3.c74; have := hno _ h.1; omega
  · have h := A241100H3.c75; have := hno _ h.1; omega
  · have h := A241100H3.c76; have := hno _ h.1; omega
  · have h := A241100H3.c77; have := hno _ h.1; omega
  · have h := A241100H3.c78; have := hno _ h.1; omega
  · have h := A241100H3.c79; have := hno _ h.1; omega
  · have h := A241100H3.c80; have := hno _ h.1; omega
  · have h := A241100H3.c81; have := hno _ h.1; omega
  · have h := A241100H3.c82; have := hno _ h.1; omega
  · have h := A241100H3.c83; have := hno _ h.1; omega
  · have h := A241100H3.c84; have := hno _ h.1; omega
  · have h := A241100H3.c85; have := hno _ h.1; omega
  · have h := A241100H3.c86; have := hno _ h.1; omega
  · have h := A241100H3.c87; have := hno _ h.1; omega
  · have h := A241100H3.c88; have := hno _ h.1; omega
  · have h := A241100H3.c89; have := hno _ h.1; omega
  · have h := A241100H3.c90; have := hno _ h.1; omega
  · have h := A241100H3.c91; have := hno _ h.1; omega
  · have h := A241100H3.c92; have := hno _ h.1; omega
  · have h := A241100H3.c93; have := hno _ h.1; omega
  · have h := A241100H3.c94; have := hno _ h.1; omega
  · have h := A241100H3.c95; have := hno _ h.1; omega
  · have h := A241100H3.c96; have := hno _ h.1; omega
  · have h := A241100H3.c97; have := hno _ h.1; omega
  · have h := A241100H3.c98; have := hno _ h.1; omega
  · have h := A241100H3.c99; have := hno _ h.1; omega
  · have h := A241100H3.c100; have := hno _ h.1; omega
  · have h := A241100H3.c101; have := hno _ h.1; omega
  · have h := A241100H3.c102; have := hno _ h.1; omega
  · have h := A241100H3.c103; have := hno _ h.1; omega
  · have h := A241100H3.c104; have := hno _ h.1; omega
  · have h := A241100H3.c105; have := hno _ h.1; omega
  · have h := A241100H3.c106; have := hno _ h.1; omega
  · have h := A241100H3.c107; have := hno _ h.1; omega
  · have h := A241100H3.c108; have := hno _ h.1; omega
  · have h := A241100H3.c109; have := hno _ h.1; omega
  · have h := A241100H3.c110; have := hno _ h.1; omega
  · have h := A241100H3.c111; have := hno _ h.1; omega
  · have h := A241100H3.c112; have := hno _ h.1; omega
  · have h := A241100H3.c113; have := hno _ h.1; omega
  · have h := A241100H3.c114; have := hno _ h.1; omega
  · have h := A241100H3.c115; have := hno _ h.1; omega
  · have h := A241100H3.c116; have := hno _ h.1; omega
  · have h := A241100H3.c117; have := hno _ h.1; omega
  · have h := A241100H3.c118; have := hno _ h.1; omega
  · have h := A241100H3.c119; have := hno _ h.1; omega
  · have h := A241100H3.c120; have := hno _ h.1; omega
  · have h := A241100H3.c121; have := hno _ h.1; omega
  · have h := A241100H3.c122; have := hno _ h.1; omega
  · have h := A241100H3.c123; have := hno _ h.1; omega
  · have h := A241100H3.c124; have := hno _ h.1; omega
  · have h := A241100H3.c125; have := hno _ h.1; omega
  · have h := A241100H3.c126; have := hno _ h.1; omega
  · have h := A241100H3.c127; have := hno _ h.1; omega
  · have h := A241100H3.c128; have := hno _ h.1; omega
  · have h := A241100H3.c129; have := hno _ h.1; omega
  · have h := A241100H3.c130; have := hno _ h.1; omega
  · have h := A241100H3.c131; have := hno _ h.1; omega
  · have h := A241100H3.c132; have := hno _ h.1; omega
  · have h := A241100H3.c133; have := hno _ h.1; omega
  · have h := A241100H3.c134; have := hno _ h.1; omega
  · have h := A241100H3.c135; have := hno _ h.1; omega
  · have h := A241100H3.c136; have := hno _ h.1; omega
  · have h := A241100H3.c137; have := hno _ h.1; omega
  · have h := A241100H3.c138; have := hno _ h.1; omega
  · have h := A241100H3.c139; have := hno _ h.1; omega
  · have h := A241100H3.c140; have := hno _ h.1; omega
  · have h := A241100H3.c141; have := hno _ h.1; omega
  · have h := A241100H3.c142; have := hno _ h.1; omega
  · have h := A241100H3.c143; have := hno _ h.1; omega
  · have h := A241100H3.c144; have := hno _ h.1; omega
  · have h := A241100H3.c145; have := hno _ h.1; omega
  · have h := A241100H3.c146; have := hno _ h.1; omega
  · have h := A241100H3.c147; have := hno _ h.1; omega
  · have h := A241100H3.c148; have := hno _ h.1; omega
  · have h := A241100H3.c149; have := hno _ h.1; omega
  · have h := A241100H3.c150; have := hno _ h.1; omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

/-! A dyadic tail estimate reduces the least-prime 283 case to two finite prefix certificates. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R3

open Finset
open scoped BigOperators

private theorem two_pow_ge (n : ℕ) : n ≤ (2 : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b := by
  have he : b = a + (b - a) := by omega
  calc
    _ = (2 : ℕ)^a * 1 := by rw [mul_one]
    _ ≤ (2 : ℕ)^a * 2^(b - a) :=
      Nat.mul_le_mul_left _ (by
        have hp : 0 < (2 : ℕ)^(b - a) := by positivity
        omega)
    _ = _ := by rw [← pow_add, ← he]

private theorem odd_mod {r : ℕ} (hp : r.Prime) (hr : 2 < r) : r % 2 = 1 := by
  have hn : r % 2 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  omega

private theorem head_prod (S : Finset ℕ) (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ S) :
    (∏ r ∈ S, f r) = f a * ∏ r ∈ S.erase a, f r := by
  calc
    _ = ∏ r ∈ insert a (S.erase a), f r := by rw [Finset.insert_erase ha]
    _ = _ := Finset.prod_insert (by simp)

private theorem subprod_dvd (U V : Finset ℕ) (f g : ℕ → ℕ)
    (hsub : U ⊆ V) (h : ∀ r ∈ U, f r ∣ g r) :
    (∏ r ∈ U, f r) ∣ ∏ r ∈ V, g r := by
  induction U using Finset.induction_on generalizing V with
  | empty => simp
  | @insert a U ha ih =>
    have haV : a ∈ V := hsub (by simp)
    have hs : U ⊆ V.erase a := by
      intro r hr
      refine Finset.mem_erase.mpr ⟨?_, hsub (by simp [hr])⟩
      intro he
      subst r
      exact ha hr
    rw [Finset.prod_insert ha, head_prod V g haV]
    exact mul_dvd_mul (h a (by simp)) (ih _ hs (fun r hr => h r (by simp [hr])))

private theorem coprime_prod (U : Finset ℕ) (f : ℕ → ℕ) (a : ℕ)
    (h : ∀ r ∈ U, a.Coprime (f r)) : a.Coprime (∏ r ∈ U, f r) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert r U hr ih =>
    rw [Finset.prod_insert hr]
    exact (h r (by simp)).mul_right (ih (fun s hs => h s (by simp [hs])))

private theorem cancel_coprime {a b c : ℕ} (h : a.Coprime c) (hd : a ∣ b*c) :
    a ∣ b := by
  exact h.dvd_of_dvd_mul_right hd

private theorem cut_partition (S : Finset ℕ) (X : ℕ) :
    Disjoint (S.filter (fun r => r ≤ X)) (S.filter (fun r => X < r)) ∧
      (S.filter (fun r => r ≤ X)) ∪ (S.filter (fun r => X < r)) = S := by
  constructor
  · exact Finset.disjoint_left.mpr fun r hr ht =>
      (not_lt_of_ge (Finset.mem_filter.mp hr).2) (Finset.mem_filter.mp ht).2
  · ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      by_cases h : r ≤ X
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, lt_of_not_ge h⟩

private theorem prefix_dvd (S : Finset ℕ) (X e : ℕ)
    (hp : ∀ r ∈ S, 2 < r ∧ r.Prime)
    (hd : (∏ r ∈ S, (r+1)) ∣ 2^e * 8631514233 * (∏ r ∈ S, r)) :
    (∏ r ∈ S.filter (fun r => r ≤ X), (r+1)) ∣
      2^e * 8631514233 * (∏ r ∈ S.filter (fun r => r ≤ X), r) := by
  let F := S.filter (fun r => r ≤ X)
  let T := S.filter (fun r => X < r)
  obtain ⟨hdis, hcover⟩ : Disjoint F T ∧ F ∪ T = S := cut_partition S X
  have hsub : F ⊆ S := fun _ hr => (Finset.mem_filter.mp hr).1
  have hcop : (∏ r ∈ F, (r+1)).Coprime (∏ s ∈ T, s) := by
    apply coprime_prod
    intro s hs
    apply Nat.Coprime.symm
    apply coprime_prod
    intro r hr
    obtain ⟨hrs, hrp⟩ := hp r (hsub hr)
    obtain ⟨hss, hsp⟩ := hp s (Finset.mem_filter.mp hs).1
    have hrX : r ≤ X := (Finset.mem_filter.mp hr).2
    have hsX : X < s := (Finset.mem_filter.mp hs).2
    have hro := odd_mod hrp hrs
    have hso := odd_mod hsp hss
    have hlt : r+1 < s := by omega
    exact hsp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h)
  have hprod : (∏ r ∈ F, r) * (∏ r ∈ T, r) = ∏ r ∈ S, r := by
    rw [← Finset.prod_union hdis, hcover]
  apply cancel_coprime hcop
  rw [mul_assoc (2^e * 8631514233), hprod]
  exact (subprod_dvd F S (fun r => r+1) (fun r => r+1)
    hsub (fun _ _ => dvd_refl _)).trans hd

private theorem budget_factors :
    ∃ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≤ 127) ∧
      L.length = 7 ∧ L.prod = 8631514233 := by
  refine ⟨[3, 3, 31, 47, 71, 73, 127], ?_, by decide, by decide⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem remove_prime {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime) (hd : p ∣ L.prod) :
    p ∈ L ∧ ∃ M : List ℕ, (∀ q ∈ M, q.Prime) ∧
      M.length + 1 = L.length ∧ L.prod = p * M.prod := by
  induction L with
  | nil =>
    have hb := Nat.le_of_dvd (by decide : 0 < 1) (show p ∣ 1 from hd)
    have hh := hp.two_le
    omega
  | cons a L ih =>
    have ha : a.Prime := hL a (by simp)
    have htail : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
    change p ∣ a * L.prod at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · rcases (Nat.dvd_prime ha).mp hd with hone | he
      · exact (hp.ne_one hone).elim
      · subst a
        exact ⟨by simp, L, htail, rfl, rfl⟩
    · obtain ⟨hmem, M, hM, hlen, hprod⟩ := ih htail hd
      refine ⟨by simp [hmem], a :: M, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ha
        · exact hM q hq
      · simp only [List.length_cons]
        omega
      · simp only [List.prod_cons, hprod]
        ac_rfl

private theorem card_le_budget (U : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ r ∈ U, (f r).Prime) (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime) (hd : (∏ r ∈ U, f r) ∣ L.prod) :
    U.card ≤ L.length := by
  induction U using Finset.induction_on generalizing L with
  | empty => simp
  | @insert a U ha ih =>
    have hpa := hp a (by simp)
    rw [Finset.prod_insert ha] at hd
    have had : f a ∣ L.prod :=
      (show f a ∣ f a * (∏ r ∈ U, f r) from ⟨_, rfl⟩).trans hd
    obtain ⟨_, M, hM, hlen, hprod⟩ := remove_prime hpa L hL had
    obtain ⟨b, hb⟩ := hd
    have hd' : (∏ r ∈ U, f r) ∣ M.prod := by
      refine ⟨b, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hpa.pos)
      calc
        f a * M.prod = L.prod := hprod.symm
        _ = (f a * (∏ r ∈ U, f r)) * b := hb
        _ = _ := mul_assoc _ _ _
    have hc := ih (fun r hr => hp r (by simp [hr])) M hM hd'
    rw [Finset.card_insert_of_notMem ha]
    omega

private theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (e : ℕ) :
    ¬ p ∣ (2 : ℕ)^e := by
  induction e with
  | zero =>
    intro hd
    have hb := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using hd : p ∣ 1)
    have hh := hp.two_le
    omega
  | succ e ih =>
    rw [pow_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact ih hd
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h | h
      · exact hp.ne_one h
      · exact hne h

private theorem not_dvd_primes {p : ℕ} (hp : p.Prime) (U : Finset ℕ)
    (hU : ∀ r ∈ U, r.Prime) (hn : p ∉ U) : ¬ p ∣ ∏ r ∈ U, r := by
  induction U using Finset.induction_on with
  | empty =>
    intro hd
    have hb := Nat.le_of_dvd (by decide : 0 < (1 : ℕ))
      (show p ∣ 1 by simpa using hd)
    have ht := hp.two_le
    omega
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · rcases (Nat.dvd_prime (hU a (by simp))).mp hd with h | h
      · exact hp.ne_one h
      · exact hn (by simp [h])
    · exact ih (fun r hr => hU r (by simp [hr])) (fun hr => hn (by simp [hr])) hd

private theorem no_square (F : Finset ℕ) (e : ℕ)
    (hp : ∀ r ∈ F, 283 ≤ r ∧ r.Prime) {s : ℕ} (hs : s ∈ F) :
    ¬ s*s ∣ 2^e * 8631514233 * (∏ r ∈ F, r) := by
  obtain ⟨hsbig, hsp⟩ := hp s hs
  have he : 2^e * 8631514233 * (∏ r ∈ F, r) =
      s * (2^e * 8631514233 * (∏ r ∈ F.erase s, r)) := by
    rw [head_prod F (fun r => r) hs] <;> ac_rfl
  rw [he]
  rintro ⟨b, hb⟩
  have hd : s ∣ 2^e * 8631514233 * (∏ r ∈ F.erase s, r) := by
    refine ⟨b, mul_left_cancel₀ (ne_of_gt hsp.pos) ?_⟩
    simpa only [mul_assoc] using hb
  rcases hsp.dvd_mul.mp hd with hd | hd
  · rcases hsp.dvd_mul.mp hd with hd | hd
    · exact not_dvd_two_pow hsp (by omega) e hd
    · obtain ⟨L, hL, _, heq⟩ := budget_factors
      rw [← heq] at hd
      have hm := (remove_prime hsp L (fun r hr => (hL r hr).1) hd).1
      have hsmall := (hL s hm).2
      omega
  · exact not_dvd_primes hsp (F.erase s)
      (fun r hr => (hp r (Finset.mem_erase.mp hr).2).2) (by simp) hd

private theorem pow_or_odd_prime (n : ℕ) (hn : n ≠ 0) :
    (∃ a : ℕ, n = 2^a) ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 2 ∣ n
    · obtain ⟨b, rfl⟩ := hd
      have hb : b ≠ 0 := by omega
      rcases ih b (by omega) hb with ⟨a, ha⟩ | ⟨q, hq, hq2, hqd⟩
      · exact Or.inl ⟨a+1, by rw [ha, pow_succ] <;> ac_rfl⟩
      · exact Or.inr ⟨q, hq, hq2, hqd.trans ⟨2, mul_comm _ _⟩⟩
    · by_cases he : n = 1
      · exact Or.inl ⟨0, by simpa using he⟩
      · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd he
        exact Or.inr ⟨q, hq, fun heq => hd (heq ▸ hqd), hqd⟩

private theorem card_of_injection (U V : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ U, f r ∈ V)
    (hi : ∀ r ∈ U, ∀ s ∈ U, f r = f s → r = s) : U.card ≤ V.card := by
  have hs : U.image f ⊆ V := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact hf r hr
  have hc : (U.image f).card = U.card := by
    apply Finset.card_image_iff.mpr
    intro r hr s hs' he
    exact hi r hr s hs' he
  rw [← hc]
  exact Finset.card_le_card hs

private theorem shell_card (S : Finset ℕ) (k e : ℕ)
    (hp : ∀ r ∈ S, 283 ≤ r ∧ r.Prime)
    (hd : (∏ r ∈ S, (r+1)) ∣ 2^e * 8631514233 * (∏ r ∈ S, r)) :
    (S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+1))).card ≤ k+8 := by
  classical
  let F := S.filter (fun r => r ≤ 2^(k+1))
  let G := S.filter (fun r => r ≤ 2^k)
  let U := S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+1))
  have hF : ∀ r ∈ F, 283 ≤ r ∧ r.Prime :=
    fun r hr => hp r (Finset.mem_filter.mp hr).1
  have hfd : (∏ r ∈ F, (r+1)) ∣ 2^e * 8631514233 * (∏ r ∈ F, r) :=
    prefix_dvd S (2^(k+1)) e
      (fun r hr => ⟨by have := (hp r hr).1; omega, (hp r hr).2⟩) hd
  let A := F.filter (fun r => ∃ s ∈ F, s ∣ r+1)
  let M := F.filter (fun r => ∃ a : ℕ, r+1 = 2^a)
  let E := F.filter (fun r => (¬ ∃ s ∈ F, s ∣ r+1) ∧ (¬ ∃ a : ℕ, r+1 = 2^a))
  have hA : A.card ≤ G.card := by
    have hex : ∀ r : ℕ, ∃ s : ℕ, r ∈ A → s ∈ F ∧ s ∣ r+1 := by
      intro r
      by_cases hr : r ∈ A
      · obtain ⟨s, hs, hd⟩ := (Finset.mem_filter.mp hr).2
        exact ⟨s, fun _ => ⟨hs, hd⟩⟩
      · exact ⟨0, fun h => (hr h).elim⟩
    choose child hc using hex
    apply card_of_injection A G child
    · intro r hr
      have hrf : r ∈ F := (Finset.mem_filter.mp hr).1
      obtain ⟨hsf, hdiv⟩ := hc r hr
      obtain ⟨b, hb⟩ := hdiv
      have hrbig := (hF r hrf).1
      have hsbig := (hF (child r) hsf).1
      have hro := odd_mod (hF r hrf).2 (by omega)
      have hso := odd_mod (hF (child r) hsf).2 (by omega)
      have hb2 : 2 ≤ b := by
        by_contra! hn
        have hcases : b = 0 ∨ b = 1 := by omega
        rcases hcases with rfl | rfl
        · rw [mul_zero] at hb
          omega
        · rw [mul_one] at hb
          omega
      have hmul := Nat.mul_le_mul_left (child r) hb2
      have htop : r ≤ (2 : ℕ)^(k+1) := (Finset.mem_filter.mp hrf).2
      rw [pow_succ] at htop
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsf).1, by omega⟩
    · intro r hr t ht he
      by_contra hne
      have hrf : r ∈ F := (Finset.mem_filter.mp hr).1
      have htf : t ∈ F := (Finset.mem_filter.mp ht).1
      have hte : t ∈ F.erase r := Finset.mem_erase.mpr ⟨Ne.symm hne, htf⟩
      have htd : child r ∣ t+1 := by rw [he]; exact (hc t ht).2
      have herase : child r ∣ ∏ x ∈ F.erase r, (x+1) := by
        rw [head_prod (F.erase r) (fun x => x+1) hte]
        exact htd.trans ⟨_, rfl⟩
      have hpair : child r * child r ∣ ∏ x ∈ F, (x+1) := by
        rw [head_prod F (fun x => x+1) hrf]
        exact mul_dvd_mul (hc r hr).2 herase
      exact no_square F e hF (hc r hr).1 (hpair.trans hfd)
  have hM : M.card ≤ k+1 := by
    have hex : ∀ r : ℕ, ∃ a : ℕ, r ∈ M → r+1 = 2^a := by
      intro r
      by_cases hr : r ∈ M
      · obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hr).2
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => (hr h).elim⟩
    choose exponent he using hex
    have hpos : ∀ r ∈ M, 0 < exponent r := by
      intro r hr
      have hrbig := (hF r (Finset.mem_filter.mp hr).1).1
      by_contra! hn
      have hz : exponent r = 0 := by omega
      have hh := he r hr
      rw [hz, pow_zero] at hh
      omega
    have hcard : M.card ≤ (Finset.range (k+1)).card := by
      apply card_of_injection M (Finset.range (k+1)) (fun r => exponent r - 1)
      · intro r hr
        have htop : r ≤ (2 : ℕ)^(k+1) :=
          (Finset.mem_filter.mp (show r ∈ F from (Finset.mem_filter.mp hr).1)).2
        have ha : exponent r ≤ k+1 := by
          by_contra! hn
          have hh : (2 : ℕ)^(k+1) * 2 ≤ (2 : ℕ)^(exponent r) := by
            rw [← pow_succ]
            exact two_pow_mono (by omega)
          have htwo : 2 ≤ (2 : ℕ)^(k+1) := by
            simpa using (two_pow_mono (a := 1) (b := k+1) (by omega))
          have hh' := he r hr
          omega
        have hpos' := hpos r hr
        exact Finset.mem_range.mpr (by omega)
      · intro r hr s hs hi
        change exponent r - 1 = exponent s - 1 at hi
        have hrp := hpos r hr
        have hsp := hpos s hs
        have heq : exponent r = exponent s := by omega
        have hr' := he r hr
        rw [heq, ← he s hs] at hr'
        omega
    simpa using hcard
  have hE : E.card ≤ 7 := by
    have hex : ∀ r : ℕ, ∃ q : ℕ, r ∈ E → q.Prime ∧ q ≠ 2 ∧ q ∉ F ∧ q ∣ r+1 := by
      intro r
      by_cases hr : r ∈ E
      · obtain ⟨_, hnc, hnp⟩ := Finset.mem_filter.mp hr
        rcases pow_or_odd_prime (r+1) (by omega) with h | ⟨q, hq, hq2, hqd⟩
        · exact (hnp h).elim
        · exact ⟨q, fun _ => ⟨hq, hq2, fun hm => hnc ⟨q, hm, hqd⟩, hqd⟩⟩
      · exact ⟨0, fun h => (hr h).elim⟩
    choose q hq using hex
    have hdiv := (subprod_dvd E F q (fun r => r+1)
      (fun _ hr => (Finset.mem_filter.mp hr).1) (fun r hr => (hq r hr).2.2.2)).trans hfd
    have hcop : (∏ r ∈ E, q r).Coprime (2^e * (∏ s ∈ F, s)) := by
      apply Nat.Coprime.symm
      apply coprime_prod
      intro r hr
      apply Nat.Coprime.symm
      obtain ⟨hpr, hn2, hnm, _⟩ := hq r hr
      apply hpr.coprime_iff_not_dvd.mpr
      intro hh
      rcases hpr.dvd_mul.mp hh with hh | hh
      · exact not_dvd_two_pow hpr hn2 e hh
      · exact not_dvd_primes hpr F (fun s hs => (hF s hs).2) hnm hh
    have hD : (∏ r ∈ E, q r) ∣ 8631514233 :=
      cancel_coprime hcop (by
        have hh : 8631514233 * (2^e * (∏ s ∈ F, s)) =
            2^e * 8631514233 * (∏ s ∈ F, s) := by ac_rfl
        rw [hh]
        exact hdiv)
    obtain ⟨L, hL, hlen, hprod⟩ := budget_factors
    rw [← hlen]
    exact card_le_budget E q (fun r hr => (hq r hr).1) L
      (fun p h => (hL p h).1) (hprod.symm ▸ hD)
  have hcover : F ⊆ (A ∪ M) ∪ E := by
    intro r hr
    simp only [Finset.mem_union, A, M, E, Finset.mem_filter]
    by_cases ha : ∃ s ∈ F, s ∣ r+1
    · exact Or.inl (Or.inl ⟨hr, ha⟩)
    · by_cases hm : ∃ a : ℕ, r+1 = 2^a
      · exact Or.inl (Or.inr ⟨hr, hm⟩)
      · exact Or.inr ⟨hr, ha, hm⟩
  have hcover' := Finset.card_le_card hcover
  have hAM := Finset.card_union_le A M
  have hAME := Finset.card_union_le (A ∪ M) E
  have hdis : Disjoint G U := by
    apply Finset.disjoint_left.mpr
    intro r hr hu
    exact (not_lt_of_ge (Finset.mem_filter.mp hr).2) (Finset.mem_filter.mp hu).2.1
  have hgu : G ∪ U = F := by
    have hpow : (2 : ℕ)^k ≤ 2^(k+1) := two_pow_mono (by omega)
    ext r
    simp only [G, U, F, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, hg⟩ | ⟨hr, _, hu⟩)
      · exact ⟨hr, hg.trans hpow⟩
      · exact ⟨hr, hu⟩
    · rintro ⟨hr, hf⟩
      by_cases h : r ≤ (2 : ℕ)^k
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, lt_of_not_ge h, hf⟩
  have hcard : F.card = G.card + U.card := by
    rw [← hgu, Finset.card_union_of_disjoint hdis]
  change U.card ≤ k+8
  omega

private theorem tail_sum (S : Finset ℕ)
    (hs : ∀ k : ℕ, (S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+1))).card ≤ k+8)
    (m : ℕ) :
    (∑ r ∈ S.filter (fun r => 2^m < r), (1 : ℚ)/r) ≤
      (2*(m : ℚ)+18)/(2 : ℚ)^m := by
  have blocks : ∀ n k : ℕ,
      (∑ r ∈ S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+n)), (1 : ℚ)/r) ≤
        (2*(k : ℚ)+18)/(2 : ℚ)^k := by
    intro n
    induction n with
    | zero =>
      intro k
      have he : S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+0)) = ∅ := by
        ext r
        have h : ¬ ((2 : ℕ)^k < r ∧ r ≤ 2^k) := by omega
        simp [h]
      rw [he, Finset.sum_empty]
      positivity
    | succ n ih =>
      intro k
      let U := S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+1))
      let V := S.filter (fun r => 2^(k+1) < r ∧ r ≤ 2^(k+1+n))
      have he : k+n.succ = k+1+n := by omega
      have hstep : (2 : ℕ)^k ≤ 2^(k+1) := two_pow_mono (by omega)
      have htop : (2 : ℕ)^(k+1) ≤ 2^(k+1+n) := two_pow_mono (by omega)
      have hd : Disjoint U V := by
        apply Finset.disjoint_left.mpr
        intro r hr hv
        exact (not_lt_of_ge (Finset.mem_filter.mp hr).2.2) (Finset.mem_filter.mp hv).2.1
      have hu : U ∪ V = S.filter (fun r => 2^k < r ∧ r ≤ 2^(k+n.succ)) := by
        ext r
        simp only [U, V, Finset.mem_union, Finset.mem_filter, he]
        constructor
        · rintro (⟨hr, hl, hh⟩ | ⟨hr, hl, hh⟩)
          · exact ⟨hr, hl, hh.trans htop⟩
          · exact ⟨hr, hstep.trans_lt hl, hh⟩
        · rintro ⟨hr, hl, hh⟩
          by_cases h : r ≤ (2 : ℕ)^(k+1)
          · exact Or.inl ⟨hr, hl, h⟩
          · exact Or.inr ⟨hr, lt_of_not_ge h, hh⟩
      have hU : (∑ r ∈ U, (1 : ℚ)/r) ≤ ((k : ℚ)+8)/(2 : ℚ)^k := by
        have hc : (U.card : ℚ) ≤ (k : ℚ)+8 := by
          exact_mod_cast (show U.card ≤ k+8 from hs k)
        calc
          _ ≤ ∑ _r ∈ U, (1 : ℚ)/(2 : ℚ)^k := by
            apply Finset.sum_le_sum
            intro r hr
            have h : (2 : ℕ)^k ≤ r := (Finset.mem_filter.mp hr).2.1.le
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
          _ = (U.card : ℚ)/(2 : ℚ)^k := by simp [div_eq_mul_inv, nsmul_eq_mul]
          _ ≤ _ := div_le_div_of_nonneg_right hc (by positivity)
      rw [← hu, Finset.sum_union hd]
      calc
        _ ≤ ((k : ℚ)+8)/(2 : ℚ)^k +
            (2*((k+1 : ℕ) : ℚ)+18)/(2 : ℚ)^(k+1) :=
          add_le_add hU (ih (k+1))
        _ = _ := by
          push_cast
          rw [pow_succ (2 : ℚ) k]
          have hp : (2 : ℚ)^k ≠ 0 := by positivity
          field_simp [hp] <;> ring
  let n := ∑ r ∈ S, r
  have he : S.filter (fun r => 2^m < r) =
      S.filter (fun r => 2^m < r ∧ r ≤ 2^(m+n)) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hl⟩
      have hn : r ≤ n := Finset.single_le_sum (fun i _ => Nat.zero_le i) hr
      exact ⟨hr, hl, (show r ≤ m+n by omega).trans (two_pow_ge _)⟩
    · rintro ⟨hr, hl, _⟩
      exact ⟨hr, hl⟩
  rw [he]
  exact blocks n m

private theorem prod_ge_one (T : Finset ℕ) : 1 ≤ ∏ r ∈ T, (1+(1 : ℚ)/r) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r T hr ih =>
    rw [Finset.prod_insert hr]
    have hx : 0 ≤ (1 : ℚ)/r := by positivity
    simpa only [one_mul] using
      mul_le_mul (show (1 : ℚ) ≤ 1+(1 : ℚ)/r by linarith) ih
        (by norm_num) (by linarith)

private theorem prod_sub_sum (T : Finset ℕ) :
    (∏ r ∈ T, (1+(1 : ℚ)/r)) * (1-∑ r ∈ T, (1 : ℚ)/r) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r T hr ih =>
    rw [Finset.prod_insert hr, Finset.sum_insert hr]
    let x := (1 : ℚ)/r
    let s := ∑ t ∈ T, (1 : ℚ)/t
    let w := ∏ t ∈ T, (1+(1 : ℚ)/t)
    change (1+x)*w*(1-(x+s)) ≤ 1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have hw : 0 ≤ w := zero_le_one.trans (prod_ge_one T)
    calc
      _ = w*(1-s) - w*x*(x+s) := by ring
      _ ≤ w*(1-s) := sub_le_self _ (mul_nonneg (mul_nonneg hw hx) (add_nonneg hx hs))
      _ ≤ 1 := ih

private theorem tail_factor_pos (m : ℕ) (hm : 15 ≤ m) :
    0 < 1 - (2*(m : ℚ)+18)/(2 : ℚ)^m := by
  have hn : 2*m+18 < (2 : ℕ)^m := by
    have h : ∀ n : ℕ, 2*(15+n)+18 < (2 : ℕ)^(15+n) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 15+n.succ = (15+n)+1 by omega, pow_succ]
        omega
    have he : m = 15+(m-15) := by omega
    exact he ▸ h (m-15)
  have hq : 2*(m : ℚ)+18 < (2 : ℚ)^m := by exact_mod_cast hn
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by positivity)).2 (by simpa using hq)

private theorem normalized (p : ℕ) (S : Finset ℕ)
    (hp : p.Prime) (hpbig : 2 < p) (hS : ∀ r ∈ S, 0 < r)
    (balance : ((2^(8*p)+1)/257)*2^42*(∏ r ∈ S, (r+1)) =
      2^(8*p+1)*8631514233*(∏ r ∈ S, r)) :
    (∏ r ∈ S, (1+(1 : ℚ)/r)) * ((2 : ℚ)^(8*p)+1) =
      ((514*8631514233 : ℚ)/2^42) * (2 : ℚ)^(8*p) := by
  let K : ℕ := (2^(8*p)+1)/257
  have hodd := odd_mod hp hpbig
  have he : 8*p = 16*(p/2)+8 := by omega
  have hbase : (2 : ℕ)^16 ≡ 1 [MOD 257] := by decide
  have hmod : (2^(8*p)+1 : ℕ) ≡ 0 [MOD 257] := by
    rw [he, pow_add (2 : ℕ) (16*(p/2)) 8, pow_mul (2 : ℕ) 16 (p/2)]
    calc
      ((2 : ℕ)^16)^(p/2)*2^8+1 ≡ 1^(p/2)*2^8+1 [MOD 257] :=
        ((hbase.pow (p/2)).mul (by rfl)).add (by rfl)
      _ ≡ 0 [MOD 257] := by rw [one_pow]; decide
  change (2^(8*p)+1 : ℕ) % 257 = 0 at hmod
  have hK : K*257 = 2^(8*p)+1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hKq : (K : ℚ)*257 = (2 : ℚ)^(8*p)+1 := by exact_mod_cast hK
  have hprod : (∏ r ∈ S, (1+(1 : ℚ)/r)) * (∏ r ∈ S, (r : ℚ)) =
      ∏ r ∈ S, ((r : ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hn : 0 < (r : ℚ) := by exact_mod_cast hS r hr
    field_simp [ne_of_gt hn] <;> ring
  have hpos : 0 < ∏ r ∈ S, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast hS r hr)
  have cast_prod (T : Finset ℕ) (f : ℕ → ℕ) :
      ((∏ r ∈ T, f r : ℕ) : ℚ) = ∏ r ∈ T, (f r : ℚ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert r T hr ih =>
      simp only [Finset.prod_insert hr, Nat.cast_mul, ih]
  change K*2^42*(∏ r ∈ S, (r+1)) = 2^(8*p+1)*8631514233*(∏ r ∈ S, r) at balance
  have hb : (K : ℚ)*(2 : ℚ)^42*(∏ r ∈ S, ((r : ℚ)+1)) =
      (2 : ℚ)^(8*p+1)*8631514233*(∏ r ∈ S, (r : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) balance
    change ((K*2^42*(∏ r ∈ S, (r+1)) : ℕ) : ℚ) =
      ((2^(8*p+1)*8631514233*(∏ r ∈ S, r) : ℕ) : ℚ) at h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_prod,
      Nat.cast_add, Nat.cast_one] using h
  rw [← hprod, pow_succ (2 : ℚ) (8*p)] at hb
  have hc : (K : ℚ)*(2 : ℚ)^42*(∏ r ∈ S, (1+(1 : ℚ)/r)) =
      (2 : ℚ)^(8*p)*2*8631514233 := by
    apply mul_right_cancel₀ (ne_of_gt hpos)
    simpa only [mul_assoc] using hb
  rw [← hKq]
  linear_combination ((257 : ℚ)/2^42) * hc

private theorem cutoff_bound (m : ℕ) (c : ℚ) (hm : 15 ≤ m)
    (hc : c < (514*8631514233 : ℚ)/2^42) (A : Finset ℕ → Prop)
    (cert : ∀ F : Finset ℕ, (∀ r ∈ F, r ≤ 2^m) → 283 ∈ F →
      (∀ r ∈ F, 283 ≤ r ∧ r.Prime ∧ r ∉ ({257,331,661} : Finset ℕ) ∧
        (¬ 5 ∣ r+1) ∧ (¬ 19 ∣ r+1) ∧ (¬ 257 ∣ r+1)) →
      (∑ r ∈ F, (r+1).factorization 3) ≤ 2 →
      (∃ e : ℕ, (∏ r ∈ F, (r+1)) ∣ 2^e*8631514233*(∏ r ∈ F, r)) →
      A F →
      (514*8631514233 : ℚ)/2^42 ≤ (∏ r ∈ F, (1+(1 : ℚ)/r)) ∨
      (∏ r ∈ F, (1+(1 : ℚ)/r)) ≤ c*(1-(2*(m : ℚ)+18)/(2 : ℚ)^m)) :
    ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ), p.Prime → 2 < p →
      (∀ r ∈ S, 283 ≤ r ∧ r.Prime ∧ r ∉ ({257,331,661} : Finset ℕ) ∧
        (¬ 5 ∣ r+1) ∧ (¬ 19 ∣ r+1) ∧ (¬ 257 ∣ r+1)) →
      ((2^(8*p)+1)/257)*2^42*(∏ r ∈ S, (r+1)) =
        2^(8*p+1)*8631514233*(∏ r ∈ S, r) →
      (∑ r ∈ S, (r+1).factorization 3) = 2 →
      283 ∈ S → A (S.filter (fun r => r ≤ 2^m)) → p ≤ P := by
  let R : ℚ := (514*8631514233 : ℚ)/2^42
  let B : ℚ := (2*(m : ℚ)+18)/(2 : ℚ)^m
  obtain ⟨P, hP⟩ := exists_nat_gt (c/(R-c))
  refine ⟨P, ?_⟩
  intro p S hp hpbig valid balance costs mem hA
  let F := S.filter (fun r => r ≤ 2^m)
  let T := S.filter (fun r => 2^m < r)
  let V : ℚ := ∏ r ∈ F, (1+(1 : ℚ)/r)
  let W : ℚ := ∏ r ∈ S, (1+(1 : ℚ)/r)
  let Y : ℚ := (2 : ℚ)^(8*p)
  have hsub : F ⊆ S := fun _ hr => (Finset.mem_filter.mp hr).1
  have hN : ∀ r ∈ F, r ≤ 2^m := fun _ hr => (Finset.mem_filter.mp hr).2
  obtain ⟨hdis, hcover⟩ : Disjoint F T ∧ F ∪ T = S := cut_partition S (2^m)
  have hall : (∏ r ∈ S, (r+1)) ∣ 2^(8*p+1)*8631514233*(∏ r ∈ S, r) := by
    refine ⟨((2^(8*p)+1)/257)*2^42, ?_⟩
    rw [← balance] <;> ac_rfl
  have hdvd := prefix_dvd S (2^m) (8*p+1)
    (fun r hr => ⟨by have := (valid r hr).1; omega, (valid r hr).2.1⟩) hall
  have hsum : (∑ r ∈ T, (1 : ℚ)/r) ≤ B :=
    tail_sum S (fun k => shell_card S k (8*p+1)
      (fun r hr => ⟨(valid r hr).1, (valid r hr).2.1⟩) hall) m
  have hcost : (∑ r ∈ F, (r+1).factorization 3) ≤ 2 := by
    rw [← costs]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h283 : 283 ∈ F := Finset.mem_filter.mpr
    ⟨mem, (show 283 ≤ (2 : ℕ)^15 by decide).trans (two_pow_mono hm)⟩
  have hcert : R ≤ V ∨ V ≤ c*(1-B) :=
    cert F hN h283 (fun r hr => valid r (hsub hr)) hcost ⟨8*p+1, hdvd⟩ hA
  have heq : W*(Y+1) = R*Y :=
    normalized p S hp hpbig (fun r hr => by have := (valid r hr).1; omega) balance
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hWpos : 0 < W := zero_lt_one.trans_le (prod_ge_one S)
  have hWR : W < R := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh hY.le
    rw [mul_add, mul_one] at heq
    linarith
  have hV : 0 ≤ V := zero_le_one.trans (prod_ge_one F)
  have hsplit : V*(∏ r ∈ T, (1+(1 : ℚ)/r)) = W := by
    dsimp only [V, W]
    rw [← Finset.prod_union hdis, hcover]
  have hVW : V ≤ W := by
    rw [← hsplit]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (prod_ge_one T) hV
  have hsmall : V ≤ c*(1-B) := hcert.resolve_left fun h => (not_le_of_gt hWR) (h.trans hVW)
  have ht : (∏ r ∈ T, (1+(1 : ℚ)/r))*(1-B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hsum 1)
      (zero_le_one.trans (prod_ge_one T))).trans (prod_sub_sum T)
  have hwB : W*(1-B) ≤ V := by
    rw [← hsplit, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hV
  have hden : 0 < 1-B := tail_factor_pos m hm
  have hWC : W ≤ c := by
    by_contra! hh
    exact (not_lt_of_ge (hwB.trans hsmall)) (mul_lt_mul_of_pos_right hh hden)
  have hYC : Y ≤ c/(R-c) := by
    have hgap : 0 < R-c := sub_pos.mpr hc
    apply (le_div_iff₀ hgap).2
    have hh := mul_le_mul_of_nonneg_right hWC (show 0 ≤ Y+1 by linarith)
    rw [heq, mul_add, mul_one] at hh
    calc
      Y*(R-c) = R*Y - c*Y := by ring
      _ ≤ c := by
        apply sub_le_iff_le_add.mpr
        simpa only [add_comm] using hh
  have hpY : (p : ℚ) ≤ Y := by
    have hn : p ≤ (2 : ℕ)^(8*p) := (show p ≤ 8*p by omega).trans (two_pow_ge _)
    change (p : ℚ) ≤ (2 : ℚ)^(8*p)
    exact_mod_cast hn
  have hpP : (p : ℚ) < (P : ℚ) := hpY.trans_lt (hYC.trans_lt hP)
  exact le_of_lt (by exact_mod_cast hpP)

def H1 : Prop :=
  ∃ (m : ℕ) (c : ℚ), 15 ≤ m ∧ c < (514*8631514233 : ℚ)/2^42 ∧
    ∀ F : Finset ℕ, (∀ r ∈ F, r ≤ 2^m) → 283 ∈ F →
    (∀ r ∈ F, 283 ≤ r ∧ r.Prime ∧ r ∉ ({257,331,661} : Finset ℕ) ∧
      (¬ 5 ∣ r+1) ∧ (¬ 19 ∣ r+1) ∧ (¬ 257 ∣ r+1)) →
    (∑ r ∈ F, (r+1).factorization 3) ≤ 2 →
    (∃ e : ℕ, (∏ r ∈ F, (r+1)) ∣ 2^e*8631514233*(∏ r ∈ F, r)) →
    (∃ q ∈ F, q ∈ ({761,1523,7873,18541} : Finset ℕ) ∧ 127 ∣ q+1 ∧
      ∀ r ∈ F, 127 ∣ r+1 → r = q) →
    (514*8631514233 : ℚ)/2^42 ≤ (∏ r ∈ F, (1+(1 : ℚ)/r)) ∨
    (∏ r ∈ F, (1+(1 : ℚ)/r)) ≤ c*(1-(2*(m : ℚ)+18)/(2 : ℚ)^m)

def H2 : Prop :=
  ∃ (m : ℕ) (c : ℚ), 15 ≤ m ∧ c < (514*8631514233 : ℚ)/2^42 ∧
    ∀ F : Finset ℕ, (∀ r ∈ F, r ≤ 2^m) → 283 ∈ F →
    (∀ r ∈ F, 283 ≤ r ∧ r.Prime ∧ r ∉ ({257,331,661} : Finset ℕ) ∧
      (¬ 5 ∣ r+1) ∧ (¬ 19 ∣ r+1) ∧ (¬ 257 ∣ r+1)) →
    (∑ r ∈ F, (r+1).factorization 3) ≤ 2 →
    (∃ e : ℕ, (∏ r ∈ F, (r+1)) ∣ 2^e*8631514233*(∏ r ∈ F, r)) →
    ((∀ r ∈ F, 127 ∣ r+1 → 30000 ≤ r) ∧
      (∀ r ∈ F, ∀ s ∈ F, 127 ∣ r+1 → 127 ∣ s+1 → r = s)) →
    (514*8631514233 : ℚ)/2^42 ≤ (∏ r ∈ F, (1+(1 : ℚ)/r)) ∨
    (∏ r ∈ F, (1+(1 : ℚ)/r)) ≤ c*(1-(2*(m : ℚ)+18)/(2 : ℚ)^m)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  rintro ⟨m, c, hm, hc, small⟩ ⟨n, d, hn, hd, large⟩
  obtain ⟨P, hP⟩ := cutoff_bound m c hm hc
    (fun F => ∃ q ∈ F, q ∈ ({761,1523,7873,18541} : Finset ℕ) ∧ 127 ∣ q+1 ∧
      ∀ r ∈ F, 127 ∣ r+1 → r = q) small
  obtain ⟨Q, hQ⟩ := cutoff_bound n d hn hd
    (fun F => (∀ r ∈ F, 127 ∣ r+1 → 30000 ≤ r) ∧
      (∀ r ∈ F, ∀ s ∈ F, 127 ∣ r+1 → 127 ∣ s+1 → r = s)) large
  refine ⟨max P Q, ?_⟩
  intro p S
  dsimp only
  intro prime big _order ordinary balance shifts costs supplier mem least
  have hpbig : 2 < p := by omega
  have valid : ∀ r ∈ S, 283 ≤ r ∧ r.Prime ∧ r ∉ ({257,331,661} : Finset ℕ) ∧
      (¬ 5 ∣ r+1) ∧ (¬ 19 ∣ r+1) ∧ (¬ 257 ∣ r+1) := by
    intro r hr
    exact ⟨least r hr, (ordinary r hr).2.1, (ordinary r hr).2.2, shifts r hr⟩
  obtain ⟨q, hq, hqd, hu, hcase⟩ := supplier
  rcases hcase with hlarge | hsmall
  · have hA :
        (∀ r ∈ S.filter (fun r => r ≤ 2^n), 127 ∣ r+1 → 30000 ≤ r) ∧
        (∀ r ∈ S.filter (fun r => r ≤ 2^n),
          ∀ s ∈ S.filter (fun r => r ≤ 2^n), 127 ∣ r+1 → 127 ∣ s+1 → r = s) := by
      constructor
      · intro r hr hrd
        rw [hu r (Finset.mem_filter.mp hr).1 hrd]
        exact hlarge
      · intro r hr s hs hrd hsd
        exact (hu r (Finset.mem_filter.mp hr).1 hrd).trans
          (hu s (Finset.mem_filter.mp hs).1 hsd).symm
    exact (hQ p S prime hpbig valid balance costs mem hA).trans (le_max_right _ _)
  · have hqle : q ≤ 18541 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      omega
    have hXm := (show 18541 ≤ (2 : ℕ)^15 by decide).trans (two_pow_mono hm)
    have hA : ∃ q ∈ S.filter (fun r => r ≤ 2^m),
        q ∈ ({761,1523,7873,18541} : Finset ℕ) ∧ 127 ∣ q+1 ∧
        ∀ r ∈ S.filter (fun r => r ≤ 2^m), 127 ∣ r+1 → r = q :=
      ⟨q, Finset.mem_filter.mpr ⟨hq, hqle.trans hXm⟩, hsmall, hqd,
        fun r hr => hu r (Finset.mem_filter.mp hr).1⟩
    exact (hP p S prime hpbig valid balance costs mem hA).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R3

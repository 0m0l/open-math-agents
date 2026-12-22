import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Max

/-! Descending prime closure and bounds for seed and nonseed suppliers. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem child_lt {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ 1 + r) : p < r := by
  have hodd : r % 2 ≠ 0 := by
    intro hz
    have hd₂ : 2 ∣ r := ⟨r / 2, by omega⟩
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd₂).symm
  have heven : 2 ∣ 1 + r := ⟨(1 + r) / 2, by omega⟩
  obtain ⟨d, hd⟩ := hd
  have hd₂ : 2 ≤ d := by
    by_contra! hsmall
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hz | ho
    · have hzero : 1 + r = 0 := by simpa [hz] using hd
      omega
    · have heq : 1 + r = p := by simpa [ho] using hd
      have hdiv : 2 ∣ p := heq ▸ heven
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv).symm
  have hmul : p * 2 ≤ p * d := Nat.mul_le_mul_left p hd₂
  have hple := hp.two_le
  omega

private theorem mem_iff_seed_or_supplier {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (he : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) =
      2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) :
    p ∈ T ↔ p ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, p < r ∧ p ∣ 1 + r := by
  constructor
  · intro hmem
    have hd : p ∣ (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) := by
      rw [he]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hmem) _
    rcases (Nat.Prime.dvd_mul hp).mp hd with hs | ht
    · exact Or.inl hs
    · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp ht
      exact Or.inr ⟨r, hr, child_lt hp hp2 (hT r hr).1 (hT r hr).2.1 hdr, hdr⟩
  · intro hs
    have hd : p ∣ (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) := by
      rcases hs with hs | ⟨r, hr, _, hdr⟩
      · exact Dvd.dvd.mul_right hs _
      · have ht : p ∣ ∏ s ∈ T, (1 + s) :=
          dvd_trans hdr (Finset.dvd_prod_of_mem _ hr)
        exact Dvd.dvd.mul_left ht _
    rw [he] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with hc | ht
    · rcases (Nat.Prime.dvd_mul hp).mp hc with htwo | hqpow
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow htwo))).elim
      · exact (hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
          (hp.dvd_of_dvd_pow hqpow))).elim
    · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp ht
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hT r hr).1).mp hdr
      rwa [heq]

private def scan (q b : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    let S := scan q b n
    let p := b - n
    if p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧
        (p ∣ b ∨ 0 < (S.filter (fun r => p ∣ 1 + r)).card)
    then insert p S else S

private theorem scan_eq {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (he : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) =
      2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    scan q (2 ^ a + 1) (2 ^ a + 1) = T := by
  let b := 2 ^ a + 1
  have hb : 0 < b := Nat.succ_pos (2 ^ a)
  have hsource {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) :
      p ∈ T ↔ p ∣ b ∨ ∃ r ∈ T, p < r ∧ p ∣ 1 + r :=
    mem_iff_seed_or_supplier hq hT he hp hp2 hpq
  have hbound {p : ℕ} (hp : p ∈ T) : p ≤ b := by
    let hn : T.Nonempty := ⟨p, hp⟩
    let m := T.max' hn
    have hm : m ∈ T := Finset.max'_mem T hn
    have hpm : p ≤ m := Finset.le_max' T p hp
    obtain ⟨hmp, hm2, hmq⟩ := hT m hm
    rcases (hsource hmp hm2 hmq).mp hm with hd | ⟨r, hr, hmr, _⟩
    · exact hpm.trans (Nat.le_of_dvd hb hd)
    · have hrm : r ≤ m := Finset.le_max' T r hr
      exact False.elim ((not_lt_of_ge hrm) hmr)
  have hscan : ∀ n : ℕ, n ≤ b → ∀ p : ℕ,
      p ∈ scan q b n ↔ p ∈ T ∧ b < p + n := by
    intro n
    induction n with
    | zero =>
      intro _ p
      constructor
      · intro hp
        have hf : False := by simpa [scan] using hp
        exact hf.elim
      · rintro ⟨hp, ht⟩
        have hf : False := by
          have := hbound hp
          omega
        exact hf.elim
    | succ n ih =>
      intro hn p
      have hn' : n ≤ b := by omega
      let x := b - n
      have hx : x + n = b := by
        dsimp [x]
        omega
      have htest : (x.Prime ∧ x ≠ 2 ∧ x ≠ q ∧
          (x ∣ b ∨ 0 < ((scan q b n).filter (fun r => x ∣ 1 + r)).card)) ↔
          x ∈ T := by
        constructor
        · rintro ⟨hp, hp2, hpq, hs⟩
          apply (hsource hp hp2 hpq).mpr
          rcases hs with hd | hcard
          · exact Or.inl hd
          · obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
            obtain ⟨hrs, hdr⟩ := Finset.mem_filter.mp hr
            obtain ⟨hrT, hrgt⟩ := (ih hn' r).mp hrs
            exact Or.inr ⟨r, hrT, by omega, hdr⟩
        · intro hmem
          obtain ⟨hp, hp2, hpq⟩ := hT x hmem
          refine ⟨hp, hp2, hpq, ?_⟩
          rcases (hsource hp hp2 hpq).mp hmem with hd | ⟨r, hr, hlt, hd⟩
          · exact Or.inl hd
          · have hrs := (ih hn' r).mpr ⟨hr, by omega⟩
            exact Or.inr (Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrs, hd⟩⟩)
      simp only [scan]
      by_cases hmem : x ∈ T
      · rw [if_pos (htest.mpr hmem), Finset.mem_insert, ih hn' p]
        constructor
        · rintro (heq | ⟨hp, ht⟩)
          · exact ⟨heq.symm ▸ hmem, by omega⟩
          · exact ⟨hp, by omega⟩
        · rintro ⟨hp, ht⟩
          by_cases heq : p = x
          · exact Or.inl heq
          · exact Or.inr ⟨hp, by omega⟩
      · rw [if_neg (fun h => hmem (htest.mp h)), ih hn' p]
        constructor
        · rintro ⟨hp, ht⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, ht⟩
          have hne : p ≠ x := fun heq => hmem (heq ▸ hp)
          exact ⟨hp, by omega⟩
  ext p
  change p ∈ scan q b b ↔ p ∈ T
  rw [hscan b le_rfl p]
  constructor
  · exact And.left
  · intro hp
    have hple := (hT p hp).1.two_le
    exact ⟨hp, by omega⟩

def H1 : Prop := ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j →
    q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j → 2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ M : ℕ, ∀ a : ℕ, max 5 k ≤ a →
      let S := scan q (2 ^ a + 1) (2 ^ a + 1)
      (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ S, p →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 2 ^ a + 1 →
        ordCompl[2] (1 + r) ≠ 1 →
        ((Finset.range r).filter (fun p =>
          3 < p ∧ p.Prime ∧ p ≠ q ∧ ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card ≤ M

def H2 : Prop := ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j →
    q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j → 2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ M : ℕ, ∀ a : ℕ, max 5 k ≤ a →
      let S := scan q (2 ^ a + 1) (2 ^ a + 1)
      (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ S, p →
      ∀ r ∈ S, ¬ r ∣ 2 ^ a + 1 → ordCompl[2] (1 + r) ≠ 1 →
        ((Finset.range r).filter (fun p =>
          3 < p ∧ p.Prime ∧ p ≠ q ∧ ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)).card ≤ M

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q j k hq hq2 hj hk1 hk2 hne
  obtain ⟨M1, hM1⟩ := h1 q j k hq hq2 hj hk1 hk2 hne
  obtain ⟨M2, hM2⟩ := h2 q j k hq hq2 hj hk1 hk2 hne
  refine ⟨max M1 M2 + 1, ?_⟩
  intro a T ha hT he r hr
  let S := scan q (2 ^ a + 1) (2 ^ a + 1)
  have hS : S = T := scan_eq hq hT he
  have hbalance : (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ S, p := by
    simpa only [hS] using he
  obtain ⟨hrp, hr2, hrq⟩ := hT r hr
  let C := (Finset.range r).filter (fun p =>
    3 < p ∧ p.Prime ∧ p ≠ q ∧ ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r)
  have hsub :
      T.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ p ∣ 1 + r) ⊆ insert 3 C := by
    intro p hp
    obtain ⟨hpT, hm, hd⟩ := Finset.mem_filter.mp hp
    by_cases hp3 : p = 3
    · rw [hp3]
      exact Finset.mem_insert_self _ _
    · obtain ⟨hpp, hp2, hpq⟩ := hT p hpT
      have hple := hpp.two_le
      have hpC : p ∈ C := by
        dsimp only [C]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (child_lt hpp hp2 hrp hr2 hd),
            by omega, hpp, hpq, hm, hd⟩
      exact Finset.mem_insert_of_mem hpC
  have hC : C.card ≤ max M1 M2 := by
    by_cases hrm : ordCompl[2] (1 + r) = 1
    · have hempty : C ⊆ (∅ : Finset ℕ) := by
        intro p hp
        dsimp only [C] at hp
        obtain ⟨_, hp3, hpp, _, _, hd⟩ := Finset.mem_filter.mp hp
        have hp2 : p ≠ 2 := by omega
        exact (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.odd_prime_not_dvd_mers
          hpp hp2 hrm hd).elim
      calc
        C.card ≤ (∅ : Finset ℕ).card := Finset.card_le_card hempty
        _ ≤ max M1 M2 := by simp
    · by_cases hs : r ∣ 2 ^ a + 1
      · exact (hM1 a ha hbalance r hrp hr2 hrq hs hrm).trans (le_max_left M1 M2)
      · have hrS : r ∈ S := by simpa only [hS] using hr
        exact (hM2 a ha hbalance r hrS hs hrm).trans (le_max_right M1 M2)
  calc
    _ ≤ (insert 3 C).card := Finset.card_le_card hsub
    _ ≤ C.card + 1 := Finset.card_insert_le _ _
    _ ≤ max M1 M2 + 1 := Nat.add_le_add_right hC 1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

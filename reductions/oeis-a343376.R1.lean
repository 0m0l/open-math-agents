import OMAStatements.S_oeis_a343376

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma a_step {m : ℕ} (hm : 1 ≤ m) :
    OMA.S_oeis_a343376.a (m + 1) =
      if m ∣ OMA.S_oeis_a343376.a m then
        OMA.S_oeis_a343376.a m / m
      else
        OMA.S_oeis_a343376.a m + OMA.S_oeis_a343376.a (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rfl

private lemma a_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ OMA.S_oeis_a343376.a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · decide
    · decide
    · set m := n - 1
      have hm2 : 2 ≤ m := by omega
      have hn_eq : n = m + 1 := by omega
      have ih_m : 1 ≤ OMA.S_oeis_a343376.a m := ih m (by omega) (by omega)
      have ih_prev : 1 ≤ OMA.S_oeis_a343376.a (m - 1) := ih (m - 1) (by omega) (by omega)
      rw [hn_eq, a_step (by omega)]
      by_cases hd : m ∣ OMA.S_oeis_a343376.a m
      · rw [if_pos hd]
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      · rw [if_neg hd]
        omega

private lemma gcd_adj_step_of_not_dvd {m : ℕ} (hm : 1 ≤ m)
    (hndvd : ¬ m ∣ OMA.S_oeis_a343376.a m) :
    Nat.gcd (OMA.S_oeis_a343376.a m) (OMA.S_oeis_a343376.a (m + 1)) =
      Nat.gcd (OMA.S_oeis_a343376.a (m - 1)) (OMA.S_oeis_a343376.a m) := by
  rw [a_step hm, if_neg hndvd]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
    have h1 := Nat.gcd_dvd_left (OMA.S_oeis_a343376.a m)
      (OMA.S_oeis_a343376.a m + OMA.S_oeis_a343376.a (m - 1))
    have h2 := Nat.gcd_dvd_right (OMA.S_oeis_a343376.a m)
      (OMA.S_oeis_a343376.a m + OMA.S_oeis_a343376.a (m - 1))
    have hsub := Nat.dvd_sub h2 h1
    rwa [Nat.add_sub_cancel_left] at hsub
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    exact dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

private lemma post_div_linear_step {r : ℕ} (hr : OMA.S_oeis_a343376.InA343456 r)
    (hnd1 : ¬ (r + 1) ∣ OMA.S_oeis_a343376.a (r + 1)) :
    OMA.S_oeis_a343376.a (r + 2) = (r + 1) * OMA.S_oeis_a343376.a (r + 1) := by
  have har1 : OMA.S_oeis_a343376.a (r + 1) = OMA.S_oeis_a343376.a r / r := by
    rw [a_step hr.1, if_pos hr.2]
  have har : OMA.S_oeis_a343376.a r = r * OMA.S_oeis_a343376.a (r + 1) := by
    rw [har1]
    exact (Nat.mul_div_cancel' hr.2).symm
  rw [show r + 2 = (r + 1) + 1 by omega, a_step (by omega), if_neg hnd1,
    show r + 1 - 1 = r by omega, har]
  ring

private lemma p_dvd_bridge {p r s : ℕ} (hp : p.Prime)
    (hr1 : 1 ≤ r) (hrs : r < s)
    (hrp : r * p ∣ OMA.S_oeis_a343376.a r)
    (hno : ∀ m : ℕ, r < m → m < s → m ∣ OMA.S_oeis_a343376.a m → ¬ p ∣ m) :
    ∀ i : ℕ, r ≤ i → i ≤ s → p ∣ OMA.S_oeis_a343376.a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hri his
    rcases (show i = r ∨ i = r + 1 ∨ r + 2 ≤ i by omega) with rfl | rfl | hi2
    · exact dvd_trans ⟨i, mul_comm i p⟩ hrp
    · have hr_dvd : r ∣ OMA.S_oeis_a343376.a r := dvd_trans ⟨p, rfl⟩ hrp
      obtain ⟨k, hk⟩ := hrp
      rw [a_step hr1, if_pos hr_dvd, hk, show r * p * k = r * (p * k) by ring,
        Nat.mul_div_right _ (by omega)]
      exact ⟨k, rfl⟩
    · set m := i - 1
      have hi_eq : i = m + 1 := by omega
      have hrm : r < m := by omega
      have hms : m < s := by omega
      have hp_prev : p ∣ OMA.S_oeis_a343376.a (m - 1) :=
        ih (m - 1) (by omega) (by omega) (by omega)
      have hp_curr : p ∣ OMA.S_oeis_a343376.a m :=
        ih m (by omega) (by omega) (by omega)
      rw [hi_eq, a_step (by omega)]
      by_cases hm_dvd : m ∣ OMA.S_oeis_a343376.a m
      · rw [if_pos hm_dvd]
        have hnp_m : ¬ p ∣ m := hno m hrm hms hm_dvd
        have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnp_m
        have hmul : m * (OMA.S_oeis_a343376.a m / m) = OMA.S_oeis_a343376.a m :=
          Nat.mul_div_cancel' hm_dvd
        rw [← hmul] at hp_curr
        exact hcop.dvd_of_dvd_mul_left hp_curr
      · rw [if_neg hm_dvd]
        exact dvd_add hp_curr hp_prev

private lemma run_iff_entry_and_exit {p : ℕ} (hp : p.Prime) :
    (∃ r s : ℕ, r < s ∧ OMA.S_oeis_a343376.InA343456 r ∧
      OMA.S_oeis_a343376.InA343456 s ∧ p ∣ s ∧
      ∀ i : ℕ, r ≤ i → i ≤ s → p ∣ OMA.S_oeis_a343376.a i) ↔
    (∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s) := by
  constructor
  · rintro ⟨r, s, hrs, ⟨hr1, hr_dvd⟩, ⟨_, hs_dvd⟩, hps, hall⟩
    have hp1 : p ∣ OMA.S_oeis_a343376.a (r + 1) := hall (r + 1) (by omega) (by omega)
    rw [a_step hr1, if_pos hr_dvd] at hp1
    obtain ⟨k, hk⟩ := hp1
    have har : r * (OMA.S_oeis_a343376.a r / r) = OMA.S_oeis_a343376.a r :=
      Nat.mul_div_cancel' hr_dvd
    refine ⟨r, s, hr1, hrs, ⟨k, ?_⟩, hps, hs_dvd⟩
    rw [← har, hk]
    ring
  · rintro ⟨r, s, hr1, hrs, hrp, hps, hs_dvd⟩
    classical
    have hex : ∃ t : ℕ, r < t ∧ p ∣ t ∧ t ∣ OMA.S_oeis_a343376.a t :=
      ⟨s, hrs, hps, hs_dvd⟩
    set s₀ := Nat.find hex
    obtain ⟨hrs₀, hps₀, hs₀_dvd⟩ := Nat.find_spec hex
    refine ⟨r, s₀, hrs₀, ⟨hr1, dvd_trans ⟨p, rfl⟩ hrp⟩,
      ⟨by omega, hs₀_dvd⟩, hps₀, ?_⟩
    apply p_dvd_bridge hp hr1 hrs₀ hrp
    intro m hrm hms₀ hm_dvd hpm
    exact Nat.find_min hex hms₀ ⟨hrm, hpm, hm_dvd⟩

private def fastRun : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x, y => (x, y)
  | t + 1, k, x, y =>
      fastRun t (k + 1) y (if y % (k + 1) == 0 then y / (k + 1) else y + x)

private lemma fastRun_spec :
    ∀ t k : ℕ,
      fastRun t k (OMA.S_oeis_a343376.a k) (OMA.S_oeis_a343376.a (k + 1)) =
        (OMA.S_oeis_a343376.a (k + t), OMA.S_oeis_a343376.a (k + t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro k
    simp [fastRun]
  | succ t ih =>
    intro k
    unfold fastRun
    have hstep :
        (if OMA.S_oeis_a343376.a (k + 1) % (k + 1) == 0 then
          OMA.S_oeis_a343376.a (k + 1) / (k + 1)
        else
          OMA.S_oeis_a343376.a (k + 1) + OMA.S_oeis_a343376.a k) =
        OMA.S_oeis_a343376.a (k + 2) := by
      change _ = if (k + 1) ∣ OMA.S_oeis_a343376.a (k + 1) then
        OMA.S_oeis_a343376.a (k + 1) / (k + 1)
      else
        OMA.S_oeis_a343376.a (k + 1) + OMA.S_oeis_a343376.a k
      by_cases hd : (k + 1) ∣ OMA.S_oeis_a343376.a (k + 1)
      · have hb : (OMA.S_oeis_a343376.a (k + 1) % (k + 1) == 0) = true :=
          beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        rw [hb, if_pos hd]
        rfl
      · have hb : (OMA.S_oeis_a343376.a (k + 1) % (k + 1) == 0) = false :=
          beq_false_of_ne (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
        rw [hb, if_neg hd]
        rfl
    rw [hstep, ih (k + 1)]
    rw [show k + 1 + t = k + (t + 1) by omega]

private lemma step_fst {k x y x' : ℕ} (t : ℕ)
    (hxy : OMA.S_oeis_a343376.a k = x ∧ OMA.S_oeis_a343376.a (k + 1) = y)
    (hrun : (fastRun t k x y).1 = x') :
    OMA.S_oeis_a343376.a (k + t) = x' := by
  have h := fastRun_spec t k
  rw [hxy.1, hxy.2] at h
  have h1 : (fastRun t k x y).1 = OMA.S_oeis_a343376.a (k + t) := congr_arg Prod.fst h
  exact h1.symm.trans hrun

private lemma step_snd {k x y y' : ℕ} (t : ℕ)
    (hxy : OMA.S_oeis_a343376.a k = x ∧ OMA.S_oeis_a343376.a (k + 1) = y)
    (hrun : (fastRun t k x y).2 = y') :
    OMA.S_oeis_a343376.a (k + t + 1) = y' := by
  have h := fastRun_spec t k
  rw [hxy.1, hxy.2] at h
  have h2 : (fastRun t k x y).2 = OMA.S_oeis_a343376.a (k + t + 1) := congr_arg Prod.snd h
  exact h2.symm.trans hrun

private lemma primes_lt_13 {p : ℕ} (hp : p.Prime) (hlt : p < 13) :
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s := by
  have cp0 : OMA.S_oeis_a343376.a 0 = 0 ∧ OMA.S_oeis_a343376.a 1 = 1 :=
    ⟨rfl, rfl⟩
  have cp15 : OMA.S_oeis_a343376.a 15 = 70 ∧ OMA.S_oeis_a343376.a 16 = 116 :=
    ⟨step_fst 15 cp0 (by decide), step_snd 15 cp0 (by decide)⟩
  have cp30 : OMA.S_oeis_a343376.a 30 = 28858 ∧ OMA.S_oeis_a343376.a 31 = 46624 :=
    ⟨step_fst 15 cp15 (by decide), step_snd 15 cp15 (by decide)⟩
  have cp45 : OMA.S_oeis_a343376.a 45 = 88924 ∧ OMA.S_oeis_a343376.a 46 = 90945 :=
    ⟨step_fst 15 cp30 (by decide), step_snd 15 cp30 (by decide)⟩
  have cp60 : OMA.S_oeis_a343376.a 60 = 6547997 ∧ OMA.S_oeis_a343376.a 61 = 12985011 :=
    ⟨step_fst 15 cp45 (by decide), step_snd 15 cp45 (by decide)⟩
  have cp75 : OMA.S_oeis_a343376.a 75 = 10389451579 ∧ OMA.S_oeis_a343376.a 76 = 16810484027 :=
    ⟨step_fst 15 cp60 (by decide), step_snd 15 cp60 (by decide)⟩
  have cp90 : OMA.S_oeis_a343376.a 90 = 23771185856 ∧ OMA.S_oeis_a343376.a 91 = 2139406727040 :=
    ⟨step_fst 15 cp75 (by decide), step_snd 15 cp75 (by decide)⟩
  have cp105 : OMA.S_oeis_a343376.a 105 = 1313999840562112 ∧
      OMA.S_oeis_a343376.a 106 = 2126094862960640 :=
    ⟨step_fst 15 cp90 (by decide), step_snd 15 cp90 (by decide)⟩
  have cp120 : OMA.S_oeis_a343376.a 120 = 529747603431785200 ∧
      OMA.S_oeis_a343376.a 121 = 795748527708170960 :=
    ⟨step_fst 15 cp105 (by decide), step_snd 15 cp105 (by decide)⟩
  have cp135 : OMA.S_oeis_a343376.a 135 = 3159913332429749280 ∧
      OMA.S_oeis_a343376.a 136 = 426588299878016152800 :=
    ⟨step_fst 15 cp120 (by decide), step_snd 15 cp120 (by decide)⟩
  have cp150 : OMA.S_oeis_a343376.a 150 = 21894354832517039648776 ∧
      OMA.S_oeis_a343376.a 151 = 35036982664673559328055 :=
    ⟨step_fst 15 cp135 (by decide), step_snd 15 cp135 (by decide)⟩
  have cp165 : OMA.S_oeis_a343376.a 165 = 29626731197309795137702102 ∧
      OMA.S_oeis_a343376.a 166 = 47937058337868197242543645 :=
    ⟨step_fst 15 cp150 (by decide), step_snd 15 cp150 (by decide)⟩
  have cp180 : OMA.S_oeis_a343376.a 180 = 40410883247485393084865315904 ∧
      OMA.S_oeis_a343376.a 181 = 65386182609834885712388859835 :=
    ⟨step_fst 15 cp165 (by decide), step_snd 15 cp165 (by decide)⟩
  have cp195 : OMA.S_oeis_a343376.a 195 = 55120474376301273477551428595158 ∧
      OMA.S_oeis_a343376.a 196 = 89186801016873121979895647358585 :=
    ⟨step_fst 15 cp180 (by decide), step_snd 15 cp180 (by decide)⟩
  have cp210 : OMA.S_oeis_a343376.a 210 = 75184367460158184508773233469111416 ∧
      OMA.S_oeis_a343376.a 211 = 121650861973197548215463375385969775 :=
    ⟨step_fst 15 cp195 (by decide), step_snd 15 cp195 (by decide)⟩
  have cp225 : OMA.S_oeis_a343376.a 225 = 102551532336130139971240168003296566582 ∧
      OMA.S_oeis_a343376.a 226 = 165931864918242472639014023922110131685 :=
    ⟨step_fst 15 cp210 (by decide), step_snd 15 cp210 (by decide)⟩
  have cp240 : OMA.S_oeis_a343376.a 240 = 139880365290848971078956097929729985929264 ∧
      OMA.S_oeis_a343376.a 241 = 226331185399344705877163344093133605588115 :=
    ⟨step_fst 15 cp225 (by decide), step_snd 15 cp225 (by decide)⟩
  have cp255 : OMA.S_oeis_a343376.a 255 = 190796920808250332681836088816319704104082678 ∧
      OMA.S_oeis_a343376.a 256 = 308715902816571097058923440357058160132320545 :=
    ⟨step_fst 15 cp240 (by decide), step_snd 15 cp240 (by decide)⟩
  have ha10 : OMA.S_oeis_a343376.a 10 = 20 := step_fst 10 cp0 (by decide)
  have ha22 : OMA.S_oeis_a343376.a 22 = 2068 := step_fst 7 cp15 (by decide)
  have ha89 : OMA.S_oeis_a343376.a 89 = 2115635541184 :=
    step_fst 14 cp75 (by decide)
  have ha116 : OMA.S_oeis_a343376.a 116 = 261492434034413120 :=
    step_fst 11 cp105 (by decide)
  have ha134 : OMA.S_oeis_a343376.a 134 = 423428386545586403520 :=
    step_fst 14 cp120 (by decide)
  have ha140 : OMA.S_oeis_a343376.a 140 = 2142421239387370011840 :=
    step_fst 5 cp135 (by decide)
  have ha144 : OMA.S_oeis_a343376.a 144 = 4330751505333040809648 :=
    step_fst 9 cp135 (by decide)
  have ha264 : OMA.S_oeis_a343376.a 264 =
      14503076032736674286321954837282691230684634768 :=
    step_fst 9 cp255 (by decide)
  interval_cases p
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · refine ⟨10, 22, by decide, by decide, ?_, by decide, ?_⟩
    · rw [ha10]
    · rw [ha22]; decide
  · refine ⟨134, 144, by decide, by decide, ?_, by decide, ?_⟩
    · rw [ha134]; decide
    · rw [ha144]; decide
  · exfalso; revert hp; decide
  · refine ⟨116, 140, by decide, by decide, ?_, by decide, ?_⟩
    · rw [ha116]; decide
    · rw [ha140]; decide
  · exfalso; revert hp; decide
  · refine ⟨116, 140, by decide, by decide, ?_, by decide, ?_⟩
    · rw [ha116]; decide
    · rw [ha140]; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · refine ⟨89, 264, by decide, by decide, ?_, by decide, ?_⟩
    · rw [ha89]; decide
    · rw [ha264]; decide
  · exfalso; revert hp; decide

private lemma main_from_hyps
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 1 →
      ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
        p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s)
    (h2 : ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 3 →
      ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
        p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s) :
    type_of% @OMA.S_oeis_a343376.main := by
  intro p hp
  rw [run_iff_entry_and_exit hp]
  by_cases hlt : p < 13
  · exact primes_lt_13 hp hlt
  · have hge13 : 13 ≤ p := by omega
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hmod2
      · omega
      · exact hmod2
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hm1 | hm3
    · exact h1 p hp hge13 hm1
    · exact h2 p hp hge13 hm3

namespace OMA.R_oeis_a343376_R1

/-- Entry-and-exit point divisibility for primes p ≥ 13 with p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 1 →
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s

/-- Entry-and-exit point divisibility for primes p ≥ 13 with p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 3 →
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343376.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a343376.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro p hp _ _
    exact (run_iff_entry_and_exit hp).mp (hmain p hp)
  · intro p hp _ _
    exact (run_iff_entry_and_exit hp).mp (hmain p hp)

end OMA.R_oeis_a343376_R1

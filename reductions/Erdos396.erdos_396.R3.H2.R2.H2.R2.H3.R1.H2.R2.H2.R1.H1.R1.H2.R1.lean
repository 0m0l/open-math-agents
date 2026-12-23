import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ L ≥ 2, ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k + 2),
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
        S ⊆ range T ∧ T < C * S.card ∧
        ∀ u ∈ S,
          let n := B.factorial ^ (k + 1) * (u + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
            p ^ 2 ≤ 2 * n ∧
              (T < p ^ L → p ^ 2 ≤ n →
                ∃ r ≤ L, p ≤ 2 * (n / p ^ r % p))

def H2 : Prop :=
  ∀ k D : ℕ, 1 ≤ D → ∃ L ≥ 2, ∃ T₁ : ℕ, ∀ T ≥ T₁,
    D * (∑ p ∈ (range (T + 1)).filter
        (fun p => p.Prime ∧ 2 < p ∧ p ^ L ≤ T),
      (T / p ^ Nat.log p T + 1) *
        ((k + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1))) ≤ T

theorem main :
    H1 → H2 →
      OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 k hk

  have powDvd (p a b : ℕ) (hab : a ≤ b) : p ^ a ∣ p ^ b := by
    refine ⟨p ^ (b - a), ?_⟩
    rw [← pow_add, show a + (b - a) = b by omega]
  have digit (x a b : ℕ) : x % (a * b) / a = x / a % b := by
    first
    | exact Nat.mod_mul_right_div_self x a b
    | exact?
  have truncate (p j r x : ℕ) (hr : r < j) :
      (x % p ^ j) / p ^ r % p = x / p ^ r % p := by
    have hm := Nat.mod_mod_of_dvd x (powDvd p (r + 1) j (by omega))
    rw [pow_succ] at hm
    calc
      _ = (x % p ^ j) % (p ^ r * p) / p ^ r :=
        (digit (x % p ^ j) (p ^ r) p).symm
      _ = x % (p ^ r * p) / p ^ r := by rw [hm]
      _ = _ := digit x (p ^ r) p
  have productCard (s t : Finset ℕ) :
      (s.product t).card = s.card * t.card := by
    first
    | exact Finset.card_product s t
    | exact Finset.card_product
    | simpa
    | exact?

  let low (p j : ℕ) : Finset ℕ :=
    (range (p ^ j)).filter (fun a => ∀ r < j, 2 * (a / p ^ r % p) < p)
  let pat (p j b : ℕ) : Finset ℕ :=
    (low p j).filter (fun a => a % p < b)

  have peel (p j b : ℕ) (hp : 0 < p) :
      (pat p (j + 1) b).card ≤ b * (low p j).card := by
    calc
      _ ≤ ((range b).product (low p j)).card := by
        refine card_le_card_of_injOn (fun a : ℕ => (a % p, a / p)) ?_ ?_
        · intro a ha
          change a ∈ (low p (j + 1)).filter (fun x => x % p < b) at ha
          obtain ⟨ha, hb⟩ := mem_filter.mp ha
          change a ∈ (range (p ^ (j + 1))).filter
            (fun x => ∀ r < j + 1, 2 * (x / p ^ r % p) < p) at ha
          obtain ⟨ha, hd⟩ := mem_filter.mp ha
          apply mem_product.mpr
          refine ⟨mem_range.mpr hb, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
          · apply (Nat.div_lt_iff_lt_mul hp).2
            simpa only [pow_succ] using mem_range.mp ha
          · intro r hr
            have h := hd (r + 1) (by omega)
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h
        · intro a _ c _ he
          have hrem : a % p = c % p := congrArg Prod.fst he
          have hquot : a / p = c / p := congrArg Prod.snd he
          calc
            a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
            _ = c % p + p * (c / p) := by rw [hrem, hquot]
            _ = c := Nat.mod_add_div c p
      _ = _ := by
        simpa only [Finset.card_range] using productCard (range b) (low p j)

  have lowCard (p : ℕ) (hp : 0 < p) (j : ℕ) :
      (low p j).card ≤ ((p + 1) / 2) ^ j := by
    induction j with
    | zero =>
      calc
        (low p 0).card ≤ (range (p ^ 0)).card :=
          card_le_card (filter_subset _ _)
        _ = _ := by simp
    | succ j ih =>
      have he : low p (j + 1) = pat p (j + 1) ((p + 1) / 2) := by
        ext a
        change a ∈ low p (j + 1) ↔
          a ∈ (low p (j + 1)).filter (fun x => x % p < (p + 1) / 2)
        constructor
        · intro ha
          refine mem_filter.mpr ⟨ha, ?_⟩
          change a ∈ (range (p ^ (j + 1))).filter
            (fun x => ∀ r < j + 1, 2 * (x / p ^ r % p) < p) at ha
          have hz := (mem_filter.mp ha).2 0 (by omega)
          simp only [pow_zero, Nat.div_one] at hz
          omega
        · intro ha
          exact (mem_filter.mp ha).1
      calc
        (low p (j + 1)).card = (pat p (j + 1) ((p + 1) / 2)).card :=
          congrArg Finset.card he
        _ ≤ ((p + 1) / 2) * (low p j).card := peel p j _ hp
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ j := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ']

  have patCard (p : ℕ) (hp : 0 < p) (j : ℕ) :
      (pat p j (k + 1)).card ≤ (k + 1) * ((p + 1) / 2) ^ (j - 1) := by
    cases j with
    | zero =>
      have hsub : (pat p 0 (k + 1)).card ≤ (low p 0).card :=
        card_le_card (filter_subset _ _)
      have hz : (low p 0).card ≤ 1 := by simpa using lowCard p hp 0
      simpa using hsub.trans (hz.trans (show 1 ≤ k + 1 by omega))
    | succ j =>
      simpa [Nat.succ_eq_add_one] using
        (peel p j (k + 1) hp).trans (Nat.mul_le_mul_left (k + 1) (lowCard p hp j))

  obtain ⟨C, hC, hcore⟩ := h1 k hk
  let D := 2 * C
  have hD : 2 ≤ D := by dsimp [D]; omega
  obtain ⟨L, hL, T₁, hsum⟩ := h2 k D (by omega)
  refine ⟨D, hD, ?_⟩
  intro B₀
  obtain ⟨B, hB, hBcore⟩ := hcore L hL B₀
  have hBk : 2 * k + 2 ≤ B := (le_max_right _ _).trans hB
  have hB₀ : B₀ ≤ B := (le_max_left _ _).trans hB
  refine ⟨B, max_le_iff.mpr ⟨hB₀, by omega⟩, ?_⟩
  intro T₀
  obtain ⟨T, hT, S, hS, hcard, hgood⟩ := hBcore (max T₀ T₁)

  let A := B.factorial ^ (k + 1)
  let n (u : ℕ) := A * (u + 1) - 1
  have hnplus (u : ℕ) : n u + 1 = A * (u + 1) := by
    have hA : 0 < A := pow_pos (Nat.factorial_pos B) _
    exact Nat.sub_add_cancel (Nat.mul_pos hA (by omega))

  let P := (range (T + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ^ L ≤ T)
  let bad (p : ℕ) : Finset ℕ :=
    (range T).filter (fun u =>
      B < p ∧ n u % p ^ Nat.log p T ∈ pat p (Nat.log p T) (k + 1))
  let U := P.biUnion bad
  let G := S \ U

  have badCard (p : ℕ) (hpP : p ∈ P) :
      (bad p).card ≤
        (T / p ^ Nat.log p T + 1) *
          ((k + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) := by
    have hp : p.Prime := (mem_filter.mp hpP).2.1
    by_cases hpB : B < p
    · let j := Nat.log p T
      let m := p ^ j
      have hm : 0 < m := pow_pos hp.pos _
      have hnfac : ¬ p ∣ B.factorial := by
        intro hd
        have hle : p ≤ B := by
          first
          | exact hp.dvd_factorial.mp hd
          | exact?
        omega
      have hfac : p.Coprime B.factorial := hp.coprime_iff_not_dvd.mpr hnfac
      have hcop : m.Coprime A := (hfac.pow_left _).pow_right _
      have recover (a b : ℕ) (hab : a ≤ b) (hq : a / m = b / m)
          (hr : n a % m = n b % m) : a = b := by
        have hd : m ∣ n b - n a := by
          refine ⟨n b / m - n a / m, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have ha := Nat.mod_add_div (n a) m
          have hb := Nat.mod_add_div (n b) m
          omega
        have hdiff : n b - n a = A * (b - a) := by
          rw [show b - a = (b + 1) - (a + 1) by omega, Nat.mul_sub_left_distrib]
          have ha := hnplus a
          have hb := hnplus b
          omega
        rw [hdiff] at hd
        have hd' : m ∣ b - a := by
          first
          | exact hcop.dvd_of_dvd_mul_left hd
          | exact hcop.dvd_of_dvd_mul_right hd
          | exact?
        have ha := Nat.mod_add_div a m
        have hb := Nat.mod_add_div b m
        have hbr := Nat.mod_lt b hm
        have hmq : m * (a / m) = m * (b / m) :=
          congrArg (fun q : ℕ => m * q) hq
        have hlt : b - a < m := by omega
        by_contra hne
        have hle := Nat.le_of_dvd (show 0 < b - a by omega) hd'
        omega
      calc
        _ ≤ ((range (T / m + 1)).product (pat p j (k + 1))).card := by
          refine card_le_card_of_injOn (fun u : ℕ => (u / m, n u % m)) ?_ ?_
          · intro u hu
            change u ∈ (range T).filter
              (fun x => B < p ∧ n x % m ∈ pat p j (k + 1)) at hu
            obtain ⟨hu, _, hr⟩ := mem_filter.mp hu
            refine mem_product.mpr ⟨mem_range.mpr ?_, hr⟩
            exact Nat.lt_succ_of_le
              (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hu)))
          · intro u _ v _ he
            have hq : u / m = v / m := congrArg Prod.fst he
            have hr : n u % m = n v % m := congrArg Prod.snd he
            rcases le_total u v with huv | hvu
            · exact recover u v huv hq hr
            · exact (recover v u hvu hq.symm hr.symm).symm
        _ = (T / m + 1) * (pat p j (k + 1)).card := by
          simpa only [Finset.card_range] using
            productCard (range (T / m + 1)) (pat p j (k + 1))
        _ ≤ _ := Nat.mul_le_mul_left _ (patCard p hp.pos j)
    · simp [bad, hpB]

  have hloss : D * U.card ≤ T := by
    have hU : U.card ≤ ∑ p ∈ P, (bad p).card := by
      first
      | exact card_biUnion_le
      | exact card_biUnion_le _ _
      | exact?
    calc
      D * U.card ≤ D * (∑ p ∈ P, (bad p).card) := Nat.mul_le_mul_left _ hU
      _ ≤ D * (∑ p ∈ P,
          (T / p ^ Nat.log p T + 1) *
            ((k + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1))) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p hp => badCard p hp)
      _ ≤ T := hsum T ((le_max_right _ _).trans hT)
  have hsplit : S.card ≤ G.card + U.card := by
    calc
      S.card ≤ (G ∪ U).card := by
        apply card_le_card
        intro u hu
        by_cases huU : u ∈ U
        · exact mem_union.mpr (Or.inr huU)
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hu, huU⟩))
      _ ≤ _ := card_union_le _ _
  have hGcard : T < D * G.card := by
    have hdouble : 2 * T < D * S.card := by
      simpa only [D, Nat.mul_assoc] using
        Nat.mul_lt_mul_of_pos_left hcard (by decide : 0 < (2 : ℕ))
    have h := Nat.mul_le_mul_left D hsplit
    rw [Nat.mul_add] at h
    omega

  refine ⟨T, (le_max_left _ _).trans hT, G, ?_, ?_, ?_⟩
  · intro u hu
    exact hS (mem_sdiff.mp hu).1
  · exact hGcard
  · intro u hu
    change ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
      ∃ r : ℕ, p ≤ 2 * (n u / p ^ r % p)
    intro p hp hBp i hi hdiv
    have huS : u ∈ S := (mem_sdiff.mp hu).1
    obtain ⟨hsmooth, hmiddle⟩ := hgood u huS p hp hBp i hi hdiv
    change p ^ 2 ≤ 2 * n u at hsmooth
    change T < p ^ L → p ^ 2 ≤ n u →
      ∃ r ≤ L, p ≤ 2 * (n u / p ^ r % p) at hmiddle
    have hip : i < p := by omega
    have hpp : p ≤ p ^ 2 := by
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left p hp.one_lt.le
    have hin : i ≤ n u := by omega
    have hunit : n u % p = i := by
      have hz : (n u - i) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
      calc
        n u % p = ((n u - i) + i) % p := by rw [Nat.sub_add_cancel hin]
        _ = i := by simp only [Nat.add_mod, hz, zero_add, Nat.mod_eq_of_lt hip]
    by_cases hlarge : n u < p ^ 2
    · have hq : n u / p < p := (Nat.div_lt_iff_lt_mul hp.pos).2 (by
        simpa only [pow_two] using hlarge)
      have hupper : p ≤ 2 * (n u / p) := by
        by_contra hlow
        have hm := Nat.mul_le_mul_right p
          (show 2 * (n u / p) + 1 ≤ p by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hn : 2 * n u = (2 * (n u / p)) * p + 2 * i := by
          calc
            2 * n u = 2 * (n u % p + p * (n u / p)) :=
              congrArg (fun z : ℕ => 2 * z) (Nat.mod_add_div (n u) p).symm
            _ = _ := by rw [hunit, Nat.mul_add]; ac_rfl
        rw [pow_two] at hsmooth
        omega
      exact ⟨1, by simpa only [pow_one, Nat.mod_eq_of_lt hq] using hupper⟩
    · by_cases hsmall : p ^ L ≤ T
      · by_contra hnone
        have hfail (r : ℕ) : 2 * (n u / p ^ r % p) < p := by
          exact lt_of_not_ge (fun hr => hnone ⟨r, hr⟩)
        have hpT : p ≤ T := (Nat.le_of_dvd (pow_pos hp.pos L)
          (by simpa only [pow_one] using powDvd p 1 L (by omega))).trans hsmall
        have hTpos : 0 < T := lt_of_lt_of_le hp.pos hpT
        have hlog : L ≤ Nat.log p T :=
          (Nat.le_log_iff_pow_le hp.one_lt (ne_of_gt hTpos)).2 hsmall
        have hpP : p ∈ P :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega, hsmall⟩
        have hpat : n u % p ^ Nat.log p T ∈ pat p (Nat.log p T) (k + 1) := by
          apply mem_filter.mpr
          constructor
          · apply mem_filter.mpr
            refine ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
            intro r hr
            rw [truncate p (Nat.log p T) r (n u) hr]
            exact hfail r
          · change (n u % p ^ Nat.log p T) % p < k + 1
            have hd : p ∣ p ^ Nat.log p T := by
              simpa only [pow_one] using powDvd p 1 (Nat.log p T) (by omega)
            rw [Nat.mod_mod_of_dvd _ hd, hunit]
            exact Nat.lt_succ_of_le hi
        have hubad : u ∈ bad p := mem_filter.mpr ⟨hS huS, hBp, hpat⟩
        exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨p, hpP, hubad⟩)
      · obtain ⟨r, _, hr⟩ := hmiddle (lt_of_not_ge hsmall) (le_of_not_gt hlarge)
        exact ⟨r, hr⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H3_H2_R2_H3_R3_H4_R1

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H3_H2_R2_H3_R3_H4_R1

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3_H4_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ a : ℕ, 0 < a ∧
    ∀ B : ℕ, k + 1 < B → ∀ U₀ : ℕ, ∃ U : ℕ, U₀ ≤ U ∧
      (let M := B.factorial ^ 2
       let N (t : ℕ) := M * (t + 1) - 1
       ∃ G : Finset ℕ, M * U ^ 2 ≤ a * G.card ∧
         ∀ t ∈ G, t < M * U ^ 2 ∧
           ∀ i p : ℕ, i ≤ k → p.Prime → B < p →
             p ∣ N t - i → p ^ 2 ≤ 2 * N t)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ b : ℕ, 0 < b ∧
    ∀ B : ℕ, k + 1 < B → ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U →
      let M := B.factorial ^ 2
      let N (t : ℕ) := M * (t + 1) - 1
      ∀ G : Finset ℕ,
        (∀ t : ℕ, t ∈ G ↔ t < M * U ^ 2 ∧
          ∀ i p : ℕ, i ≤ k → p.Prime → B < p →
            p ∣ N t - i → p ^ 2 ≤ 2 * N t) →
        ∃ F : Finset ℕ, F ⊆ G ∧ G.card ≤ b * F.card ∧
          ∀ t ∈ F, ∀ i p : ℕ, i ≤ k → p.Prime → B < p →
            p ∣ N t - i →
            ∃ e : ℕ, p ^ e ≤ 2 * (((N t - i) / p) % p ^ e)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H4 := by
  classical
  intro hpool hcofactor
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H4
  intro _ _ hlog hlow _ k hk
  obtain ⟨a, _, ha⟩ := hpool k hk
  obtain ⟨b, _, hb⟩ := hcofactor k hk
  let C := 2 * (k + 1) * (a * b) + 1
  let B := k + 2 + C
  have hBk : k + 1 < B := by dsimp [B]; omega
  have hCB : C ≤ B := by dsimp [B]; omega
  have hC : 0 < C := by dsimp [C]; omega
  obtain ⟨U₀, hwindow⟩ := hb B hBk
  obtain ⟨U, hU, G₀, hG₀card, hG₀mem⟩ := ha B hBk (U₀ + C)
  let M := B.factorial ^ 2
  let T := M * U ^ 2
  let D := M * U
  let N (t : ℕ) := M * (t + 1) - 1
  have hCU : C ≤ U := by omega
  have hM : 0 < M := pow_pos (Nat.factorial_pos B) _
  have hT : 0 < T := Nat.mul_pos hM (pow_pos (by omega : 0 < U) _)
  have hFM : B.factorial ∣ M := ⟨B.factorial, by simp [M, pow_two]⟩
  have hBM : B ≤ M :=
    Nat.le_of_dvd hM ((Nat.dvd_factorial (by omega : 0 < B) le_rfl).trans hFM)
  have hN (t : ℕ) : k + 1 ≤ N t := by
    have hh := Nat.mul_le_mul_left M (show 1 ≤ t + 1 by omega)
    rw [Nat.mul_one] at hh
    dsimp only [N]
    omega

  let G := (range T).filter fun t =>
    ∀ i p : ℕ, i ≤ k → p.Prime → B < p → p ∣ N t - i → p ^ 2 ≤ 2 * N t
  have hGmem (t : ℕ) :
      t ∈ G ↔ t < T ∧ ∀ i p : ℕ, i ≤ k → p.Prime → B < p →
        p ∣ N t - i → p ^ 2 ≤ 2 * N t := by
    simp only [G, mem_filter, mem_range]
  have hGsub : G₀ ⊆ G := fun t ht => (hGmem t).2 (hG₀mem t ht)
  obtain ⟨F, hFG, hFcard, hFcofactor⟩ :=
    hwindow U (by omega : U₀ ≤ U) G hGmem
  have hFsize : T ≤ (a * b) * F.card := calc
    T ≤ a * G₀.card := hG₀card
    _ ≤ a * G.card := Nat.mul_le_mul_left a (card_le_card hGsub)
    _ ≤ a * (b * F.card) := Nat.mul_le_mul_left a hFcard
    _ = (a * b) * F.card := by rw [Nat.mul_assoc]

  have hnotfac (p : ℕ) (hp : p.Prime) :
      ∀ d : ℕ, d < p → ¬ p ∣ d.factorial := by
    intro d
    induction d with
    | zero =>
        intro _ hd
        have hd' : p ∣ 1 := by simpa using hd
        have := Nat.le_of_dvd (by omega : 0 < 1) hd'
        have := hp.two_le
        omega
    | succ d ih =>
        intro hdp hd
        rw [Nat.factorial_succ] at hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · have := Nat.le_of_dvd (Nat.succ_pos d) hd
          omega
        · exact ih (by omega) hd

  let P := (range D).filter fun r => (B + r + 1).Prime
  let bad (i r : ℕ) :=
    (range T).filter fun t => (B + r + 1) ^ 2 ∣ N t - i
  have hbadmem (i r t : ℕ) :
      t ∈ bad i r ↔ t < T ∧ (B + r + 1) ^ 2 ∣ N t - i := by
    simp only [bad, mem_filter, mem_range]

  -- Two bad indices in the same quotient interval must coincide.
  have hbadcard (i r : ℕ) (hi : i ≤ k) (hr : r ∈ P) :
      (bad i r).card ≤ T / (B + r + 1) ^ 2 + 1 := by
    let p := B + r + 1
    have hp : p.Prime := (mem_filter.mp hr).2
    have hpB : B < p := by dsimp [p]; omega
    have hc₁ : Nat.Coprime p B.factorial := by
      have hd := hnotfac p hp B hpB
      first | exact hp.coprime_iff_not_dvd.mpr hd | exact?
    have hc : Nat.Coprime (p ^ 2) M := by
      change Nat.Coprime (p ^ 2) (B.factorial ^ 2)
      first
      | exact (hc₁.pow_left 2).pow_right 2
      | exact (hc₁.pow_right 2).pow_left 2
      | exact?
    have hordered {x y : ℕ} (hx : x ∈ bad i r) (hy : y ∈ bad i r)
        (hxy : x ≤ y) (hq : x / p ^ 2 = y / p ^ 2) : x = y := by
      have hx' : p ^ 2 ∣ N x - i := ((hbadmem i r x).1 hx).2
      have hy' : p ^ 2 ∣ N y - i := ((hbadmem i r y).1 hy).2
      have hadd : M * (x + 1) + M * (y - x) = M * (y + 1) := by
        rw [← Nat.mul_add, show x + 1 + (y - x) = y + 1 by omega]
      have he : N y - i - (N x - i) = M * (y - x) := by
        have hxN := hN x
        have hyN := hN y
        dsimp only [N] at hxN hyN ⊢
        omega
      have hd := Nat.dvd_sub hy' hx'
      rw [he] at hd
      have hdiff : p ^ 2 ∣ y - x := by
        first
        | exact hc.dvd_of_dvd_mul_left hd
        | exact hc.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hd)
        | exact?
      have hxlo : p ^ 2 * (y / p ^ 2) ≤ x := calc
        _ = (x / p ^ 2) * p ^ 2 := by rw [← hq, Nat.mul_comm (p ^ 2)]
        _ ≤ x := Nat.div_mul_le_self x _
      have hdecomp := Nat.mod_add_div y (p ^ 2)
      have hrem := Nat.mod_lt y (pow_pos hp.pos 2)
      have hlt : y - x < p ^ 2 := by omega
      by_contra hne
      have hpos : 0 < y - x := Nat.sub_pos_of_lt (lt_of_le_of_ne hxy hne)
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hdiff)
    have hinj : Set.InjOn (fun t : ℕ => t / p ^ 2) (↑(bad i r) : Set ℕ) := by
      intro x hx y hy hq
      rcases le_total x y with hxy | hyx
      · exact hordered hx hy hxy hq
      · exact (hordered hy hx hyx hq.symm).symm
    have hmap : ∀ t ∈ bad i r, t / p ^ 2 ∈ range (T / p ^ 2 + 1) := by
      intro t ht
      have htT := ((hbadmem i r t).1 ht).1
      have hle : t / p ^ 2 ≤ T / p ^ 2 := by
        first | exact Nat.div_le_div_right (Nat.le_of_lt htT) | gcongr
      exact mem_range.mpr (by omega)
    have hcard : (bad i r).card ≤ (range (T / p ^ 2 + 1)).card := by
      first
      | exact card_le_card_of_injOn _ hmap hinj
      | exact card_le_card_of_injOn hmap hinj
      | calc
          (bad i r).card = ((bad i r).image (fun t => t / p ^ 2)).card :=
            (card_image_iff.mpr hinj).symm
          _ ≤ (range (T / p ^ 2 + 1)).card := by
            apply card_le_card
            intro _ ht
            obtain ⟨t, ht, rfl⟩ := mem_image.mp ht
            exact hmap t ht
    simpa only [card_range, p] using hcard

  have htelStep (q : ℕ) (hq : 0 < q) :
      T / (q + 1) ^ 2 + T / (q + 1) ≤ T / q := by
    have he : T / (q + 1) ^ 2 = (T / (q + 1)) / (q + 1) := by
      rw [pow_two, Nat.div_div_eq_div_mul]
    have hmul : (T / (q + 1) ^ 2) * q ≤ T / (q + 1) := calc
      _ ≤ (T / (q + 1) ^ 2) * (q + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ q)
      _ ≤ _ := by
        rw [he]
        exact Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le hq).2
    rw [Nat.add_mul]
    calc
      _ ≤ T / (q + 1) + (T / (q + 1)) * q := Nat.add_le_add_right hmul _
      _ = (T / (q + 1)) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (T / (q + 1))]
      _ ≤ T := Nat.div_mul_le_self _ _
  have htel (s : ℕ) :
      (∑ r ∈ range s, T / (B + r + 1) ^ 2) + T / (B + s) ≤ T / B := by
    induction s with
    | zero => simp
    | succ s ih =>
        change (∑ r ∈ range (s + 1), T / (B + r + 1) ^ 2) +
          T / (B + s + 1) ≤ T / B
        rw [sum_range_succ]
        have hs := htelStep (B + s) (by omega)
        omega
  have hsum : (∑ r ∈ P, (T / (B + r + 1) ^ 2 + 1)) ≤ T / B + D := calc
    _ ≤ ∑ r ∈ range D, (T / (B + r + 1) ^ 2 + 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ r ∈ range D, T / (B + r + 1) ^ 2) + D := by
      rw [sum_add_distrib]
      simp
    _ ≤ T / B + D :=
      Nat.add_le_add_right ((Nat.le_add_right _ _).trans (htel D)) D

  let S := (range (k + 1)).biUnion fun i => P.biUnion (bad i)
  have hS : S.card ≤ (k + 1) * (T / B + D) := calc
    S.card ≤ ∑ i ∈ range (k + 1), (P.biUnion (bad i)).card := by
      dsimp only [S]
      first | exact card_biUnion_le | exact card_biUnion_le _ _ | exact?
    _ ≤ ∑ _i ∈ range (k + 1), (T / B + D) := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ k := by
        have := mem_range.mp hi
        omega
      calc
        _ ≤ ∑ r ∈ P, (bad i r).card := by
          first | exact card_biUnion_le | exact card_biUnion_le _ _ | exact?
        _ ≤ ∑ r ∈ P, (T / (B + r + 1) ^ 2 + 1) :=
          sum_le_sum (fun r hr => hbadcard i r hi' hr)
        _ ≤ _ := hsum
    _ = _ := by simp

  have hscale₁ : C * (T / B) ≤ T := calc
    _ ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) hCB
    _ = (T / B) * B := Nat.mul_comm _ _
    _ ≤ T := Nat.div_mul_le_self T B
  have hscale₂ : C * D ≤ T := calc
    C * D ≤ U * D := Nat.mul_le_mul_right D hCU
    _ = T := by dsimp only [D, T]; ring
  have hscale : C * (T / B + D) ≤ 2 * T := by
    rw [Nat.mul_add]
    omega
  have hscaledS : C * S.card ≤ (2 * (k + 1)) * T := calc
    _ ≤ C * ((k + 1) * (T / B + D)) := Nat.mul_le_mul_left C hS
    _ = (k + 1) * (C * (T / B + D)) := by ring
    _ ≤ (k + 1) * (2 * T) := Nat.mul_le_mul_left _ hscale
    _ = _ := by ring
  have hSF : S.card < F.card := by
    by_contra! hFS
    have hbadscale : C * T ≤ (a * b) * ((2 * (k + 1)) * T) := calc
      C * T ≤ C * ((a * b) * F.card) := Nat.mul_le_mul_left C hFsize
      _ ≤ C * ((a * b) * S.card) :=
        Nat.mul_le_mul_left C (Nat.mul_le_mul_left (a * b) hFS)
      _ = (a * b) * (C * S.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left (a * b) hscaledS
    have hstrict : (a * b) * ((2 * (k + 1)) * T) < C * T := calc
      _ = (2 * (k + 1) * (a * b)) * T := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by dsimp only [C]; omega) hT
    exact (not_lt_of_ge hbadscale) hstrict
  have hsurv : ∃ t, t ∈ F ∧ t ∉ S := by
    by_contra h
    have hsub : F ⊆ S := by
      intro t ht
      by_contra htS
      exact h ⟨t, ht, htS⟩
    exact (not_le_of_gt hSF) (card_le_card hsub)
  obtain ⟨t, htF, htS⟩ := hsurv
  have htT : t < T := ((hGmem t).1 (hFG htF)).1
  let n := N t
  have hn : k + 1 ≤ n := hN t
  have hnD : n ≤ D ^ 2 := calc
    n ≤ M * (t + 1) := Nat.sub_le _ _
    _ ≤ M * T := Nat.mul_le_mul_left M (by omega)
    _ = D ^ 2 := by dsimp only [T, D]; ring
  have hnosq (i p : ℕ) (hi : i ≤ k) (hp : p.Prime) (hpB : B < p) :
      ¬ p ^ 2 ∣ n - i := by
    intro hd
    have hpn := Nat.le_of_dvd (by omega : 0 < n - i) hd
    have hpD : p ≤ D := by
      by_contra! hh
      have hs : D ^ 2 < p ^ 2 := by
        rw [pow_two, pow_two]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left D (le_of_lt hh))
          (Nat.mul_lt_mul_of_pos_right hh hp.pos)
      omega
    let r := p - (B + 1)
    have hrp : B + r + 1 = p := by dsimp only [r]; omega
    have hrD : r < D := by dsimp only [r]; omega
    have hrP : r ∈ P := mem_filter.mpr ⟨mem_range.mpr hrD, by rwa [hrp]⟩
    have htb : t ∈ bad i r := (hbadmem i r t).2 ⟨htT, by rwa [hrp]⟩
    exact htS (mem_biUnion.mpr
      ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨r, hrP, htb⟩⟩)

  have hpow {p x e : ℕ} (hp : p.Prime) (hx : 0 < x) :
      p ^ e ∣ x ↔ e ≤ x.factorization p := by
    have hx' : x ≠ 0 := Nat.ne_of_gt hx
    first
    | exact hp.pow_dvd_iff_le_factorization hx'
    | exact Nat.pow_dvd_iff_le_factorization hp hx'
    | exact?

  have hcarry (p : ℕ) (hp : p.Prime) :
      ((Icc 1 (Nat.log p (2 * n))).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    let I := Icc 1 (Nat.log p (2 * n))
    let J := I.filter fun j => p ^ j ≤ 2 * (n % p ^ j)
    change J.card ≤ ∑ j ∈ I, ((2 * n) / p ^ j - 2 * (n / p ^ j))
    calc
      J.card = ∑ _j ∈ J, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ J, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        apply sum_le_sum
        intro j hj
        let d := p ^ j
        have hd : 0 < d := pow_pos hp.pos _
        have hj' : d ≤ 2 * (n % d) := (mem_filter.mp hj).2
        have hmul : (2 * (n / d) + 1) * d ≤ 2 * n := by
          have hdecomp := Nat.mod_add_div n d
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (n / d) d]
          omega
        have hquot : 2 * (n / d) + 1 ≤ (2 * n) / d :=
          (Nat.le_div_iff_mul_le hd).2 hmul
        change 1 ≤ (2 * n) / d - 2 * (n / d)
        omega
      _ ≤ _ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

  -- A cofactor residue lifts by one base-p place.
  have hlift (i p e : ℕ) (hi : i ≤ k) (hip : i < p) (hp : p.Prime)
      (hd : p ∣ n - i) (he : p ^ e ≤ 2 * (((n - i) / p) % p ^ e)) :
      p ^ (e + 1) ≤ 2 * (n % p ^ (e + 1)) := by
    let q := (n - i) / p
    let d := p ^ e
    have hnq : n = p * q + i := by
      have hq : p * q = n - i := by
        simpa only [q, Nat.mod_eq_zero_of_dvd hd, zero_add] using
          Nat.mod_add_div (n - i) p
      omega
    have hdpos : 0 < d := pow_pos hp.pos _
    have hsmall : p * (q % d) + i < p * d := calc
      _ < p * (q % d) + p := Nat.add_lt_add_left hip _
      _ = p * (q % d + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ p * d := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt q hdpos))
    have hdecomp : n = (p * (q % d) + i) + (p * d) * (q / d) := calc
      n = p * q + i := hnq
      _ = p * (q % d + d * (q / d)) + i :=
        congrArg (fun x : ℕ => p * x + i) (Nat.mod_add_div q d).symm
      _ = _ := by ring
    have hz : ((p * d) * (q / d)) % (p * d) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨q / d, rfl⟩
    have hrem : n % (p * d) = p * (q % d) + i := calc
      _ = ((p * (q % d) + i) + (p * d) * (q / d)) % (p * d) :=
        congrArg (fun x : ℕ => x % (p * d)) hdecomp
      _ = _ := by
        rw [Nat.add_mod, hz, Nat.mod_eq_of_lt hsmall, Nat.add_zero,
          Nat.mod_eq_of_lt hsmall]
    have hpower : p ^ (e + 1) = p * d := by
      change p ^ (e + 1) = p * p ^ e
      rw [pow_succ, Nat.mul_comm (p ^ e) p]
    rw [hpower, hrem]
    calc
      p * d ≤ p * (2 * (q % d)) := Nat.mul_le_mul_left p he
      _ = 2 * (p * (q % d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)

  have hn₁ : n + 1 = M * (t + 1) := by
    change M * (t + 1) - 1 + 1 = M * (t + 1)
    exact Nat.sub_add_cancel (Nat.mul_pos hM (Nat.succ_pos t))
  have hMn : M ∣ n + 1 := ⟨t + 1, hn₁⟩
  have hdiff (i : ℕ) (hi : i ≤ k) : n + 1 - (n - i) = i + 1 := by omega
  have hprod : ∀ (s p : ℕ) (f : ℕ → ℕ), (∀ i < s, 0 < f i) →
      (∏ i ∈ range s, f i).factorization p = ∑ i ∈ range s, (f i).factorization p := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        intro p f hf
        have hpre (i : ℕ) (hi : i < s) : 0 < f i := hf i (by omega)
        have hpos : 0 < ∏ i ∈ range s, f i :=
          prod_pos (fun i hi => hpre i (mem_range.mp hi))
        have hs : 0 < f s := hf s (Nat.lt_succ_self s)
        rw [prod_range_succ, sum_range_succ,
          Nat.factorization_mul (Nat.ne_of_gt hpos) (Nat.ne_of_gt hs),
          Finsupp.add_apply, ih p f hpre]
  have hfacprod (s : ℕ) : (∏ i ∈ range s, (i + 1)) = s.factorial := by
    induction s with
    | zero => simp
    | succ s ih => simp only [prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]
  have hdesc (s : ℕ) : (∏ i ∈ range s, (n - i)) = n.descFactorial s := by
    induction s with
    | zero => simp
    | succ s ih => simp only [prod_range_succ, ih, Nat.descFactorial_succ, Nat.mul_comm]
  have hfall : (∏ i ∈ range (k + 1), (n - i)) =
      (k + 1).factorial * n.choose (k + 1) := by
    rw [hdesc]
    first
    | exact Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    | simpa only [Nat.mul_comm] using Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    | exact?

  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hpK
    have hv (i : ℕ) (hi : i ≤ k) :
        (n - i).factorization p ≤ (i + 1).factorization p := by
      let e := (i + 1).factorization p
      have he : p ^ e ∣ i + 1 := (hpow hp (Nat.succ_pos i)).2 le_rfl
      have hpf := Nat.dvd_factorial hp.pos (show p ≤ B by omega)
      have hif := Nat.dvd_factorial (Nat.succ_pos i) (show i + 1 ≤ B by omega)
      have hpm : p ^ (e + 1) ∣ M := by
        rw [pow_succ, Nat.mul_comm (p ^ e) p]
        exact (mul_dvd_mul (dvd_refl p) he).trans
          (by simpa only [M, pow_two] using mul_dvd_mul hpf hif)
      by_contra! hh
      have hexp : e + 1 ≤ (n - i).factorization p := Nat.succ_le_of_lt hh
      have hdn := (hpow hp (by omega : 0 < n - i)).2 hexp
      have hdi := Nat.dvd_sub (hpm.trans hMn) hdn
      rw [hdiff i hi] at hdi
      have he' : e + 1 ≤ e := (hpow (x := i + 1) hp (Nat.succ_pos i)).1 hdi
      exact (Nat.not_succ_le_self e) he'
    have hfB : (k + 1).factorial ∣ B.factorial := by
      have hle : k + 1 ≤ B := by omega
      first | exact Nat.factorial_dvd_factorial hle | exact?
    have hfn : p ^ ((k + 1).factorial.factorization p) ∣ n + 1 :=
      ((hpow hp (Nat.factorial_pos _)).2 le_rfl).trans (hfB.trans (hFM.trans hMn))
    have hchoose : 0 < n.choose (k + 1) := Nat.choose_pos hn
    calc
      _ = ((k + 1).factorial * n.choose (k + 1)).factorization p := by
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.factorial_pos _))
          (Nat.ne_of_gt hchoose), Finsupp.add_apply]
      _ = ∑ i ∈ range (k + 1), (n - i).factorization p := by
        rw [← hfall]
        exact hprod (k + 1) p (fun i => n - i) (fun i hi => by omega)
      _ ≤ ∑ i ∈ range (k + 1), (i + 1).factorization p :=
        sum_le_sum (fun i hi => hv i (by have := mem_range.mp hi; omega))
      _ = (k + 1).factorial.factorization p := by
        rw [← hprod (k + 1) p (fun i => i + 1) (fun i _ => Nat.succ_pos i), hfacprod]
      _ ≤ _ := (hlow p n _ hp (by omega) hfn).trans (hcarry p hp)
  · intro p hp hpK i hi
    have hni : 0 < n - i := by omega
    by_cases hd : p ∣ n - i
    · have hpB : B < p := by
        by_contra! hpB
        have hpn := ((Nat.dvd_factorial hp.pos hpB).trans hFM).trans hMn
        have hpi := Nat.dvd_sub hpn hd
        rw [hdiff i hi] at hpi
        have := Nat.le_of_dvd (Nat.succ_pos i) hpi
        omega
      have hv : (n - i).factorization p ≤ 1 := by
        by_contra! hh
        exact hnosq i p hi hp hpB ((hpow hp hni).2 (by omega))
      obtain ⟨e, he⟩ := hFcofactor t htF i p hi hp hpB hd
      have hj := hlift i p e hi (by omega) hp hd he
      have hjmem : e + 1 ∈ (Icc 1 (Nat.log p (2 * n))).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j)) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlog n p (e + 1) hp (by omega) hj⟩, hj⟩
      have hc : 0 < ((Icc 1 (Nat.log p (2 * n))).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := card_pos.mpr ⟨e + 1, hjmem⟩
      exact hv.trans ((show 1 ≤ _ from hc).trans (hcarry p hp))
    · have hv : (n - i).factorization p = 0 := by
        by_contra hh
        have hd' : p ^ 1 ∣ n - i := (hpow hp hni).2 (by omega)
        exact hd (by simpa only [pow_one] using hd')
      rw [hv]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3_H4_R1

import OMAReductions.R_oeis_a337648_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a337648_R1_H2_R1_H2

open OMA.S_oeis_a337648

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_getD_eq {k j : ℕ} (hj : j < k) :
    (terms k).getD j 0 = A336957 (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j < k
    · rw [terms, List.getD_append _ _ _ _ (by rw [terms_length]; exact hjk)]
      exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      rfl

private lemma coprime_prime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p q :=
  (hp.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)

private lemma coprime_prime_mul_of_lt {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h1 : c < a) (h2 : d < a) (h3 : c < b) (h4 : d < b) :
    Nat.Coprime (a * b) (c * d) :=
  ((coprime_prime_of_lt hc ha h1).symm.mul_right (coprime_prime_of_lt hd ha h2).symm).mul_left
    ((coprime_prime_of_lt hc hb h3).symm.mul_right (coprime_prime_of_lt hd hb h4).symm)

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma extendable_nil : Extendable [] := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let f : ℕ → ℕ := fun n =>
    if n = 1 then 1
    else if n = 2 then 2
    else p (n - 3) * p (n - 2)
  have hp_pos : ∀ k, 0 < p k := fun k => (nth_prime_prime k).pos
  have hp0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp_strict : StrictMono p := nth_prime_strictMono
  have hf_strict : StrictMonoOn f {n | 1 ≤ n} := by
    intro a ha b hb hab
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    dsimp only [f]
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb2 : b = 2
      · subst hb2; decide
      · rw [if_pos rfl, if_neg (by omega), if_neg hb2]
        have h1 : 2 ≤ p (b - 3) := (nth_prime_prime _).two_le
        have h2 : 2 ≤ p (b - 2) := (nth_prime_prime _).two_le
        nlinarith
    · by_cases ha2 : a = 2
      · subst ha2
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        have h1 : 2 ≤ p (b - 3) := (nth_prime_prime _).two_le
        have h2 : 2 ≤ p (b - 2) := (nth_prime_prime _).two_le
        nlinarith
      · rw [if_neg ha1, if_neg ha2, if_neg (by omega), if_neg (by omega)]
        exact Nat.mul_lt_mul_of_lt_of_lt (hp_strict (by omega)) (hp_strict (by omega))
  refine ⟨f, ⟨?_, hf_strict.injOn, ?_⟩, by simp⟩
  · intro n hn
    dsimp only [f]
    split_ifs
    · decide
    · decide
    · exact Nat.mul_pos (hp_pos _) (hp_pos _)
  · intro n hn
    have hfn : f n = p (n - 3) * p (n - 2) := by
      dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
    by_cases hn3 : n = 3
    · subst hn3
      have hf3 : f 3 = 2 * p 1 := by dsimp only [f]; simp [hp0]
      have hf2 : f 2 = 2 := by dsimp only [f]; simp
      have hf1 : f 1 = 1 := by dsimp only [f]; simp
      rw [hf3, hf2, hf1]
      constructor
      · have : 2 ∣ Nat.gcd (2 * p 1) 2 := Nat.dvd_gcd (dvd_mul_right 2 _) (dvd_refl 2)
        have hpos : 0 < Nat.gcd (2 * p 1) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
        have := Nat.le_of_dvd hpos this; omega
      · exact Nat.gcd_one_right _
    · by_cases hn4 : n = 4
      · subst hn4
        have hf4 : f 4 = p 1 * p 2 := by dsimp only [f]; simp
        have hf3 : f 3 = p 0 * p 1 := by dsimp only [f]; simp
        have hf2 : f 2 = p 0 := by dsimp only [f]; simp [hp0]
        rw [hf4, hf3, hf2]
        constructor
        · have hd : p 1 ∣ Nat.gcd (p 1 * p 2) (p 0 * p 1) :=
            Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hpos : 0 < Nat.gcd (p 1 * p 2) (p 0 * p 1) :=
            Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp_pos _) (hp_pos _))
          have hle := Nat.le_of_dvd hpos hd
          have h2 : 2 ≤ p 1 := (nth_prime_prime 1).two_le
          omega
        · exact ((coprime_prime_of_lt (nth_prime_prime 0) (nth_prime_prime 1)
            (hp_strict (by decide))).symm.mul_left
            (coprime_prime_of_lt (nth_prime_prime 0) (nth_prime_prime 2)
            (hp_strict (by decide))).symm)
      · have hfn1 : f (n - 1) = p (n - 4) * p (n - 3) := by
          dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
          have : n - 1 - 3 = n - 4 := by omega
          have : n - 1 - 2 = n - 3 := by omega
          simp_all
        have hfn2 : f (n - 2) = p (n - 5) * p (n - 4) := by
          dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
          have : n - 2 - 3 = n - 5 := by omega
          have : n - 2 - 2 = n - 4 := by omega
          simp_all
        rw [hfn, hfn1, hfn2]
        constructor
        · have hd : p (n - 3) ∣ Nat.gcd (p (n - 3) * p (n - 2)) (p (n - 4) * p (n - 3)) :=
            Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hpos : 0 < Nat.gcd (p (n - 3) * p (n - 2)) (p (n - 4) * p (n - 3)) :=
            Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp_pos _) (hp_pos _))
          have hle := Nat.le_of_dvd hpos hd
          have h2 : 2 ≤ p (n - 3) := (nth_prime_prime (n - 3)).two_le
          omega
        · exact coprime_prime_mul_of_lt
            (nth_prime_prime _) (nth_prime_prime _) (nth_prime_prime _) (nth_prime_prime _)
            (hp_strict (by omega)) (hp_strict (by omega))
            (hp_strict (by omega)) (hp_strict (by omega))

private lemma extendable_terms (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero => exact extendable_nil
  | succ k ih =>
    rcases ih with ⟨f, hval, hpref⟩
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f (k + 1), f, hval, ?_⟩
      intro j hj
      rw [List.length_append, terms_length, List.length_singleton] at hj
      by_cases hjk : j < k
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hjk)]
        exact hpref j (by rw [terms_length]; exact hjk)
      · have hjeq : j = k := by omega
        subst hjeq
        rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
        simp [terms_length]
    exact Nat.sInf_mem hne

private lemma A336957_le_of_extendable {k m : ℕ} (h : Extendable (terms k ++ [m])) :
    A336957 (k + 1) ≤ m := by
  unfold A336957
  rw [Nat.add_sub_cancel, terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
  exact Nat.sInf_le h

private lemma not_dvd_of_lt_pos {q x : ℕ} (hx : 0 < x) (hlt : x < q) : ¬ q ∣ x :=
  fun hd => by have := Nat.le_of_dvd hx hd; omega

private lemma extendable_append_mul {i p r : ℕ} (hi : 3 ≤ i) (hp : p.Prime) (hr : r.Prime)
    (hfirst : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j)
    (hr1 : r ∣ A336957 (i - 1)) (hr2 : ¬ r ∣ A336957 (i - 2)) :
    Extendable (terms (i - 1) ++ [r * p]) := by
  obtain ⟨g, ⟨hg_pos, hg_inj, hg_gcd⟩, hg_pref⟩ := extendable_terms (i - 1)
  have hg_eq : ∀ j, 1 ≤ j → j < i → g j = A336957 j := by
    intro j hj1 hji
    have h1 := hg_pref (j - 1) (by rw [terms_length]; omega)
    rw [Nat.sub_add_cancel hj1, terms_getD_eq (by omega), Nat.sub_add_cancel hj1] at h1
    exact h1
  have hA_pos : ∀ j, 1 ≤ j → j < i → 0 < A336957 j := fun j hj1 hji => by
    rw [← hg_eq j hj1 hji]; exact hg_pos j hj1
  let M : ℕ := max (max r p) (∑ j ∈ Finset.range i, A336957 j)
  let q : ℕ → ℕ := fun t => Nat.nth Nat.Prime (M + 1 + t)
  have hq_prime : ∀ t, (q t).Prime := fun t => nth_prime_prime (M + 1 + t)
  have hq_strict : StrictMono q := fun a b hab => nth_prime_strictMono (by omega)
  have hq_gt_M : ∀ t, M < q t := fun t => by
    have := Nat.add_two_le_nth_prime (M + 1 + t); dsimp only [q]; omega
  have hq_gt_r : ∀ t, r < q t := fun t => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_p : ∀ t, p < q t := fun t => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_A : ∀ t j, j < i → A336957 j < q t := fun t j hj =>
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj))
      (le_max_right _ _)) (hq_gt_M t)
  let f : ℕ → ℕ := fun n =>
    if n < i then A336957 n
    else if n = i then r * p
    else if n = i + 1 then p * q 0
    else q (n - i - 2) * q (n - i - 1)
  have hq_not_dvd_A : ∀ t j, 1 ≤ j → j < i → ¬ q t ∣ A336957 j :=
    fun t j hj1 hji => not_dvd_of_lt_pos (hA_pos j hj1 hji) (hq_gt_A t j hji)
  have hq_not_dvd_rp : ∀ t, ¬ q t ∣ r * p := fun t hd => by
    rcases (hq_prime t).dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hr).mp h; have := hq_gt_r t; omega
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hp).mp h; have := hq_gt_p t; omega
  have hq_not_dvd_pq0 : ∀ t, 0 < t → ¬ q t ∣ p * q 0 := fun t ht hd => by
    rcases (hq_prime t).dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hp).mp h; have := hq_gt_p t; omega
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) (hq_prime 0)).mp h
      have := hq_strict ht; omega
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact hA_pos n hn h1
    · exact Nat.mul_pos hr.pos hp.pos
    · exact Nat.mul_pos hp.pos (hq_prime 0).pos
    · exact Nat.mul_pos (hq_prime _).pos (hq_prime _).pos
  · intro a ha b hb hab
    change 1 ≤ a at ha; change 1 ≤ b at hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm hb ha (Ne.symm hne) (by omega)
    dsimp only [f] at hab
    by_cases hb1 : b < i
    · rw [if_pos (lt_trans hlt hb1), if_pos hb1] at hab
      rw [← hg_eq a ha (lt_trans hlt hb1), ← hg_eq b hb hb1] at hab
      exact hne (hg_inj ha hb hab)
    · by_cases hb2 : b = i
      · subst hb2
        rw [if_pos hlt, if_neg (lt_irrefl _), if_pos rfl] at hab
        exact hfirst a ha hlt (hab ▸ dvd_mul_left p r)
      · by_cases hb3 : b = i + 1
        · subst hb3
          have hfb : f (i + 1) = p * q 0 := by
            dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hd : q 0 ∣ f a := by
            change q 0 ∣ _
            have heq : f a = p * q 0 := by
              change f a = f (i + 1) at hab
              rw [hab, hfb]
            rw [heq]; exact dvd_mul_left _ _
          dsimp only [f] at hd
          by_cases ha1 : a < i
          · rw [if_pos ha1] at hd; exact hq_not_dvd_A 0 a ha ha1 hd
          · rw [if_neg ha1, if_pos (by omega)] at hd; exact hq_not_dvd_rp 0 hd
        · have hb_ge : i + 2 ≤ b := by omega
          have hfb : f b = q (b - i - 2) * q (b - i - 1) := by
            dsimp only [f]; rw [if_neg hb1, if_neg hb2, if_neg hb3]
          by_cases ha_ge : i + 2 ≤ a
          · have hfa : f a = q (a - i - 2) * q (a - i - 1) := by
              dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have heq : q (a - i - 2) * q (a - i - 1) = q (b - i - 2) * q (b - i - 1) := by
              change f a = f b at hab; rw [← hfa, ← hfb, hab]
            have hlt_prod : q (a - i - 2) * q (a - i - 1) < q (b - i - 2) * q (b - i - 1) :=
              Nat.mul_lt_mul_of_lt_of_lt (hq_strict (by omega)) (hq_strict (by omega))
            omega
          · have hd : q (b - i - 1) ∣ f a := by
              have heq : f a = q (b - i - 2) * q (b - i - 1) := by
                change f a = f b at hab; rw [hab, hfb]
              rw [heq]; exact dvd_mul_left _ _
            dsimp only [f] at hd
            by_cases ha1 : a < i
            · rw [if_pos ha1] at hd; exact hq_not_dvd_A _ a ha ha1 hd
            · by_cases ha2 : a = i
              · rw [if_neg ha1, if_pos ha2] at hd; exact hq_not_dvd_rp _ hd
              · rw [if_neg ha1, if_neg ha2, if_pos (by omega)] at hd
                exact hq_not_dvd_pq0 _ (by omega) hd
  · intro n hn
    by_cases hn1 : n < i
    · have hfn : f n = g n := by dsimp only [f]; rw [if_pos hn1, hg_eq n (by omega) hn1]
      have hfn1 : f (n - 1) = g (n - 1) := by dsimp only [f]; rw [if_pos (by omega), hg_eq (n - 1) (by omega) (by omega)]
      have hfn2 : f (n - 2) = g (n - 2) := by dsimp only [f]; rw [if_pos (by omega), hg_eq (n - 2) (by omega) (by omega)]
      rw [hfn, hfn1, hfn2]; exact hg_gcd n hn
    · by_cases hn2 : n = i
      · subst hn2
        have hfn : f n = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
        have hfn1 : f (n - 1) = A336957 (n - 1) := by dsimp only [f]; rw [if_pos (by omega)]
        have hfn2 : f (n - 2) = A336957 (n - 2) := by dsimp only [f]; rw [if_pos (by omega)]
        rw [hfn, hfn1, hfn2]
        constructor
        · have hd : r ∣ Nat.gcd (r * p) (A336957 (n - 1)) := Nat.dvd_gcd (dvd_mul_right r p) hr1
          have hpos : 0 < Nat.gcd (r * p) (A336957 (n - 1)) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos)
          have := Nat.le_of_dvd hpos hd; have := hr.two_le; omega
        · exact ((hr.coprime_iff_not_dvd).mpr hr2).mul_left
            ((hp.coprime_iff_not_dvd).mpr (hfirst (n - 2) (by omega) (by omega)))
      · by_cases hn3 : n = i + 1
        · subst hn3
          have hfn : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hfn1 : f i = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
          have hfn2 : f (i - 1) = A336957 (i - 1) := by dsimp only [f]; rw [if_pos (by omega)]
          rw [show i + 1 - 1 = i by omega, show i + 1 - 2 = i - 1 by omega, hfn, hfn1, hfn2]
          constructor
          · have hd : p ∣ Nat.gcd (p * q 0) (r * p) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
            have hpos : 0 < Nat.gcd (p * q 0) (r * p) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos (hq_prime 0).pos)
            have := Nat.le_of_dvd hpos hd; have := hp.two_le; omega
          · exact ((hp.coprime_iff_not_dvd).mpr (hfirst (i - 1) (by omega) (by omega))).mul_left
              (((hq_prime 0).coprime_iff_not_dvd).mpr (hq_not_dvd_A 0 (i - 1) (by omega) (by omega)))
        · by_cases hn4 : n = i + 2
          · subst hn4
            have hfn : f (i + 2) = q 0 * q 1 := by
              dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              simp
            have hfn1 : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
            have hfn2 : f i = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
            rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega, hfn, hfn1, hfn2]
            constructor
            · have hd : q 0 ∣ Nat.gcd (q 0 * q 1) (p * q 0) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos : 0 < Nat.gcd (q 0 * q 1) (p * q 0) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime 0).pos (hq_prime 1).pos)
              have := Nat.le_of_dvd hpos hd; have := (hq_prime 0).two_le; omega
            · exact coprime_prime_mul_of_lt (hq_prime 0) (hq_prime 1) hr hp
                (hq_gt_r 0) (hq_gt_p 0) (hq_gt_r 1) (hq_gt_p 1)
          · by_cases hn5 : n = i + 3
            · subst hn5
              have hfn : f (i + 3) = q 1 * q 2 := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                simp
              have hfn1 : f (i + 2) = q 0 * q 1 := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                simp
              have hfn2 : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
              rw [show i + 3 - 1 = i + 2 by omega, show i + 3 - 2 = i + 1 by omega, hfn, hfn1, hfn2]
              constructor
              · have hd : q 1 ∣ Nat.gcd (q 1 * q 2) (q 0 * q 1) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
                have hpos : 0 < Nat.gcd (q 1 * q 2) (q 0 * q 1) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime 1).pos (hq_prime 2).pos)
                have := Nat.le_of_dvd hpos hd; have := (hq_prime 1).two_le; omega
              · exact coprime_prime_mul_of_lt (hq_prime 1) (hq_prime 2) hp (hq_prime 0)
                  (hq_gt_p 1) (hq_strict (by decide)) (hq_gt_p 2) (hq_strict (by decide))
            · have hfn : f n = q (n - i - 2) * q (n - i - 1) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hfn1 : f (n - 1) = q (n - i - 3) * q (n - i - 2) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have : n - 1 - i - 2 = n - i - 3 := by omega
                have : n - 1 - i - 1 = n - i - 2 := by omega
                simp_all
              have hfn2 : f (n - 2) = q (n - i - 4) * q (n - i - 3) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have : n - 2 - i - 2 = n - i - 4 := by omega
                have : n - 2 - i - 1 = n - i - 3 := by omega
                simp_all
              rw [hfn, hfn1, hfn2]
              constructor
              · have hd : q (n - i - 2) ∣ Nat.gcd (q (n - i - 2) * q (n - i - 1)) (q (n - i - 3) * q (n - i - 2)) :=
                  Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
                have hpos : 0 < Nat.gcd (q (n - i - 2) * q (n - i - 1)) (q (n - i - 3) * q (n - i - 2)) :=
                  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime _).pos (hq_prime _).pos)
                have := Nat.le_of_dvd hpos hd; have := (hq_prime (n - i - 2)).two_le; omega
              · exact coprime_prime_mul_of_lt (hq_prime _) (hq_prime _) (hq_prime _) (hq_prime _)
                  (hq_strict (by omega)) (hq_strict (by omega))
                  (hq_strict (by omega)) (hq_strict (by omega))
  · intro j hj
    rw [List.length_append, terms_length, List.length_singleton] at hj
    by_cases hji : j < i - 1
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hji), terms_getD_eq hji]
      dsimp only [f]; rw [if_pos (by omega)]
    · have hjeq : j = i - 1 := by omega
      subst hjeq
      rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
      simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
      dsimp only [f]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), if_neg (lt_irrefl _), if_pos rfl]

end OMA.P_oeis_a337648_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a337648_R1_H2_R1.H2 := by
  intro p i hp hi hpi hfirst
  obtain ⟨g, ⟨hg_pos, _, hg_gcd⟩, hg_pref⟩ := OMA.P_oeis_a337648_R1_H2_R1_H2.extendable_terms i
  have hg_eq : ∀ j, 1 ≤ j → j ≤ i → g j = OMA.S_oeis_a337648.A336957 j := by
    intro j hj1 hji
    have h1 := hg_pref (j - 1) (by rw [OMA.P_oeis_a337648_R1_H2_R1_H2.terms_length]; omega)
    rw [Nat.sub_add_cancel hj1, OMA.P_oeis_a337648_R1_H2_R1_H2.terms_getD_eq (by omega),
      Nat.sub_add_cancel hj1] at h1
    exact h1
  have ⟨hg1, hg2⟩ := hg_gcd i (by omega)
  rw [hg_eq i (by omega) le_rfl, hg_eq (i - 1) (by omega) (by omega)] at hg1
  rw [hg_eq i (by omega) le_rfl, hg_eq (i - 2) (by omega) (by omega)] at hg2
  obtain ⟨b, hb_prime, hb_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (OMA.S_oeis_a337648.A336957 i) (OMA.S_oeis_a337648.A336957 (i - 1)) ≠ 1)
  have hbi : b ∣ OMA.S_oeis_a337648.A336957 i := hb_dvd.trans (Nat.gcd_dvd_left _ _)
  have hb1 : b ∣ OMA.S_oeis_a337648.A336957 (i - 1) := hb_dvd.trans (Nat.gcd_dvd_right _ _)
  have hb2 : ¬ b ∣ OMA.S_oeis_a337648.A336957 (i - 2) := fun hd => by
    have : b ∣ Nat.gcd (OMA.S_oeis_a337648.A336957 i) (OMA.S_oeis_a337648.A336957 (i - 2)) :=
      Nat.dvd_gcd hbi hd
    rw [hg2] at this
    exact hb_prime.not_dvd_one this
  have hbp_ne : b ≠ p := fun heq => hfirst (i - 1) (by omega) (by omega) (heq ▸ hb1)
  have hbp_dvd : b * p ∣ OMA.S_oeis_a337648.A336957 i :=
    ((hb_prime.coprime_iff_not_dvd).mpr fun hd =>
      hbp_ne ((Nat.prime_dvd_prime_iff_eq hb_prime hp).mp hd)).mul_dvd_of_dvd_of_dvd hbi hpi
  have hAi_pos : 0 < OMA.S_oeis_a337648.A336957 i := by
    rw [← hg_eq i (by omega) le_rfl]; exact hg_pos i (by omega)
  have hbp_le : b * p ≤ OMA.S_oeis_a337648.A336957 i := Nat.le_of_dvd hAi_pos hbp_dvd
  have hle_of_r : ∀ r : ℕ, r.Prime → r ∣ OMA.S_oeis_a337648.A336957 (i - 1) →
      ¬ r ∣ OMA.S_oeis_a337648.A336957 (i - 2) → OMA.S_oeis_a337648.A336957 i ≤ r * p := by
    intro r hr hr1 hr2
    have hext := OMA.P_oeis_a337648_R1_H2_R1_H2.extendable_append_mul hi hp hr hfirst hr1 hr2
    have hle := OMA.P_oeis_a337648_R1_H2_R1_H2.A336957_le_of_extendable hext
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hle
  have hAi_eq : OMA.S_oeis_a337648.A336957 i = b * p :=
    le_antisymm (hle_of_r b hb_prime hb1 hb2) hbp_le
  refine ⟨b, hb_prime, hAi_eq, fun r hr hr1 hr2 => ?_⟩
  have h1 : b * p ≤ r * p := hAi_eq ▸ hle_of_r r hr hr1 hr2
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

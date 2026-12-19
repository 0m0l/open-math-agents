import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1
-- Credit: @dr-jun

namespace Erdos470Step87293

open scoped BigOperators

private def D0 : ℕ := 1464999375

private def base7 : List ℕ := [1, 3, 5, 7, 15, 21, 23]

private def tail112 : List ℕ :=
  [25, 35, 69, 75, 105, 115, 125, 161, 175, 211, 345, 375, 483, 525, 529, 575, 625, 633, 805, 875,
   1055, 1477, 1587, 1725, 1875, 2415, 2625, 2645, 2875, 3165, 3703, 4025, 4375, 4431, 4853, 5275,
   7385, 7935, 8625, 11109, 12075, 13125, 13225, 14375, 14559, 15825, 18515, 20125, 22155, 24265,
   26375, 33971, 36925, 39675, 43125, 55545, 60375, 66125, 72795, 79125, 92575, 100625, 101913,
   110775, 111619, 121325, 131875, 169855, 184625, 198375, 277725, 301875, 330625, 334857, 363975,
   395625, 462875, 509565, 553875, 558095, 606625, 781333, 849275, 923125, 991875, 1388625,
   1674285, 1819875, 2314375, 2343999, 2547825, 2769375, 2790475, 3033125, 3906665, 4246375,
   6943125, 8371425, 9099375, 11719995, 12739125, 13952375, 19533325, 21231875, 41857125,
   58599975, 63695625, 69761875, 97666625, 209285625, 292999875, 488333125]

private def all119 : List ℕ := tail112.reverse ++ base7

private def Covers (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ B ⊆ S, ∑ x ∈ B, x = s

private def ListCovers (L : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = s

private def checkBase7 : Bool :=
  (List.range 40).all (fun k => base7.sublists.any (fun sub => decide (sub.sum = k + 18)))

private lemma checkBase7_true : checkBase7 = true := by decide

private lemma base7_listCovers : ListCovers base7 18 57 := by
  intro s hs1 hs2
  have hk : s - 18 ∈ List.range 40 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp checkBase7_true (s - 18) hk
  obtain ⟨sub, hmem, heq⟩ := List.any_eq_true.mp h1
  refine ⟨sub, List.mem_sublists.mp hmem, ?_⟩
  have hsub := of_decide_eq_true heq
  omega

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (18 + d ≤ hi + 1) && checkTail (hi + d) ds

private lemma checkTail_true : checkTail 57 tail112 = true := by decide

private lemma listCovers_append (ds acc : List ℕ) (hi : ℕ)
    (hacc : ListCovers acc 18 hi) (hchk : checkTail hi ds = true) :
    ListCovers (ds.reverse ++ acc) 18 (hi + ds.sum) := by
  induction ds generalizing acc hi with
  | nil =>
    simpa using hacc
  | cons d ds ih =>
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hstep : ListCovers (d :: acc) 18 (hi + d) := by
      intro s hs1 hs2
      by_cases hle : s ≤ hi
      · obtain ⟨sub, hsub, hsum⟩ := hacc s hs1 hle
        exact ⟨sub, hsub.trans (List.sublist_cons_self d acc), hsum⟩
      · have hs_lo : 18 ≤ s - d := by omega
        have hs_hi : s - d ≤ hi := by omega
        obtain ⟨sub, hsub, hsum⟩ := hacc (s - d) hs_lo hs_hi
        refine ⟨d :: sub, List.Sublist.cons_cons d hsub, ?_⟩
        rw [List.sum_cons, hsum]
        omega
    have hih := ih (d :: acc) (hi + d) hstep hchk.2
    simpa [List.reverse_cons, List.append_assoc, List.sum_cons, add_assoc] using hih

private lemma sum_toFinset_of_nodup :
    ∀ {sub : List ℕ}, sub.Nodup → (∑ x ∈ sub.toFinset, x) = sub.sum
  | [], _ => by simp
  | a :: t, h => by
    rcases List.nodup_cons.mp h with ⟨hat, ht⟩
    have hat' : a ∉ t.toFinset := by simpa using hat
    rw [List.toFinset_cons, Finset.sum_insert hat', List.sum_cons, sum_toFinset_of_nodup ht]

private lemma all119_nodup : all119.Nodup := by decide

private lemma all119_proper :
    all119.all (fun d => decide (d ≠ 0 ∧ D0 % d = 0 ∧ d < D0)) = true := by decide

private lemma tail112_sum : 57 + tail112.sum = 1464962719 := by decide

private lemma d0_covers : Covers D0.properDivisors 18 1464962719 := by
  have hlc : ListCovers all119 18 1464962719 := by
    rw [← tail112_sum]
    exact listCovers_append tail112 base7 57 base7_listCovers checkTail_true
  intro s hs1 hs2
  obtain ⟨sub, hsub, hsum⟩ := hlc s hs1 hs2
  refine ⟨sub.toFinset, ?_, ?_⟩
  · intro x hx
    have hx_mem : x ∈ all119 := hsub.subset (List.mem_toFinset.mp hx)
    have hp := List.all_eq_true.mp all119_proper x hx_mem
    obtain ⟨_, hdvd, hlt⟩ := of_decide_eq_true hp
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, hlt⟩
  · rw [sum_toFinset_of_nodup (all119_nodup.sublist hsub), hsum]

private lemma lift_span {S : Finset ℕ} {L q : ℕ}
    (h18 : 18 ≤ L) (hS : Covers S 18 L) (hq : 18 * q + 18 ≤ L)
    (hdisj : ∀ d ∈ S, q * d ∉ S) (hq_pos : 0 < q) :
    Covers (S ∪ S.image (q * ·)) 18 (L * (q + 1)) := by
  intro s hs1 hs2
  by_cases hle : s ≤ L
  · obtain ⟨B, hBS, hBsum⟩ := hS s hs1 hle
    exact ⟨B, Finset.Subset.trans hBS Finset.subset_union_left, hBsum⟩
  · set u := min L ((s - 18) / q)
    have hq18_le : 18 ≤ (s - 18) / q := by
      rw [Nat.le_div_iff_mul_le hq_pos]
      omega
    have hu_lo : 18 ≤ u := le_min h18 hq18_le
    have hu_hi : u ≤ L := min_le_left _ _
    set t := s - q * u
    have hqu_le : q * u ≤ s - 18 := by
      calc
        q * u ≤ q * ((s - 18) / q) := Nat.mul_le_mul_left q (min_le_right _ _)
        _ ≤ s - 18 := Nat.mul_div_le (s - 18) q
    have ht_lo : 18 ≤ t := by omega
    have ht_hi : t ≤ L := by
      by_cases hdiv : (s - 18) / q ≤ L
      · have hu_eq : u = (s - 18) / q := min_eq_right hdiv
        have hrem : s - 18 < q * ((s - 18) / q) + q := by
          have := Nat.lt_div_mul_add hq_pos (a := s - 18)
          rw [mul_comm] at this
          exact this
        dsimp only [t]
        rw [hu_eq]
        omega
      · have hu_eq : u = L := min_eq_left (le_of_not_ge hdiv)
        have hs2' : s ≤ q * L + L := by
          calc
            s ≤ L * (q + 1) := hs2
            _ = q * L + L := by ring
        dsimp only [t]
        rw [hu_eq]
        omega
    obtain ⟨B1, hB1S, hB1sum⟩ := hS t ht_lo ht_hi
    obtain ⟨B2, hB2S, hB2sum⟩ := hS u hu_lo hu_hi
    have hdisj_B : Disjoint B1 (B2.image (q * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      obtain ⟨y, hyB2, rfl⟩ := hx2
      exact hdisj y (hB2S hyB2) (hB1S hx1)
    refine ⟨B1 ∪ B2.image (q * ·), Finset.union_subset_union hB1S (Finset.image_subset_image hB2S), ?_⟩
    rw [Finset.sum_union hdisj_B, Finset.sum_image, hB1sum, ← Finset.mul_sum, hB2sum]
    · omega
    · intro a _ b _ hab
      exact mul_left_cancel₀ hq_pos.ne' hab

private def modPowAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := modPowAux ((a * a) % m) m fuel (e / 2)
      if e % 2 = 0 then h else (a * h) % m

private lemma zmod_pow_eq_modPowAux :
    ∀ (fuel a m e : ℕ), e < 2 ^ fuel →
      ((modPowAux a m fuel e : ℕ) : ZMod m) = ((a : ℕ) : ZMod m) ^ e
  | 0, a, m, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | fuel + 1, a, m, e, he => by
    by_cases he0 : e = 0
    · subst he0
      simp [modPowAux]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hih := zmod_pow_eq_modPowAux fuel ((a * a) % m) m (e / 2) hhalf
      have haa : (((a * a) % m : ℕ) : ZMod m) = ((a : ℕ) : ZMod m) ^ 2 := by
        simp only [ZMod.natCast_mod, Nat.cast_mul, sq]
      rw [haa] at hih
      have hexp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rw [modPowAux, if_neg he0]
      split_ifs with hev
      · conv_rhs => rw [hexp, hev, add_zero, pow_mul]
        exact hih
      · have hmod1 : e % 2 = 1 := by omega
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [hih]
        conv_rhs => rw [hexp, hmod1, pow_add, pow_one, pow_mul, mul_comm]

private lemma zmod_cast_ne_one_of_mod_ne_one {x m : ℕ} (hm : 1 < m) (hmod : x % m ≠ 1) :
    ((x : ℕ) : ZMod m) ≠ 1 := by
  intro hcon
  have : NeZero m := ⟨by omega⟩
  have hcon' : ((x : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hcon
  have hval := congrArg ZMod.val hcon'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm] at hval
  exact hmod hval

private lemma prime_P0 : Nat.Prime 3050303783 := by
  apply lucas_primality 3050303783 ((5 : ℕ) : ZMod 3050303783)
  · rw [show 3050303783 - 1 = 3050303782 by norm_num]
    rw [← zmod_pow_eq_modPowAux 32 5 3050303783 3050303782 (by norm_num)]
    have hval : modPowAux 5 3050303783 32 3050303782 = 1 := by decide
    rw [hval]
    norm_num
  · intro q hq hdvd
    rw [show 3050303783 - 1 = 3050303782 by norm_num] at hdvd ⊢
    have hfac : 3050303782 = 2 * (1621 * 940871) := by norm_num
    rw [hfac] at hdvd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp1621 : Nat.Prime 1621 := by norm_num
    have hp940871 : Nat.Prime 940871 := by norm_num
    have hcases : q = 2 ∨ q = 1621 ∨ q = 940871 := by
      rcases hq.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.dvd_prime hp2).mp h2 |>.resolve_left hq.ne_one)
      · rcases hq.dvd_mul.mp hrest with h1621 | h940871
        · exact Or.inr (Or.inl ((Nat.dvd_prime hp1621).mp h1621 |>.resolve_left hq.ne_one))
        · exact Or.inr (Or.inr ((Nat.dvd_prime hp940871).mp h940871 |>.resolve_left hq.ne_one))
    rcases hcases with rfl | rfl | rfl
    · rw [← zmod_pow_eq_modPowAux 32 5 3050303783 (3050303782 / 2) (by norm_num)]
      exact zmod_cast_ne_one_of_mod_ne_one (by norm_num) (by decide)
    · rw [← zmod_pow_eq_modPowAux 32 5 3050303783 (3050303782 / 1621) (by norm_num)]
      exact zmod_cast_ne_one_of_mod_ne_one (by norm_num) (by decide)
    · rw [← zmod_pow_eq_modPowAux 32 5 3050303783 (3050303782 / 940871) (by norm_num)]
      exact zmod_cast_ne_one_of_mod_ne_one (by norm_num) (by decide)

private lemma dvd_prime_mul {p m d : ℕ} (hp : p.Prime) (hd : d ∣ p * m) :
    ∃ a b, (a = 1 ∨ a = p) ∧ b ∣ m ∧ d = a * b := by
  by_cases hpd : p ∣ d
  · obtain ⟨b, rfl⟩ := hpd
    refine ⟨p, b, Or.inr rfl, ?_, rfl⟩
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
  · refine ⟨1, d, Or.inl rfl, ?_, by ring⟩
    exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd

private def divs24 : List ℕ :=
  [1, 827, 179, 148033, 97, 80219, 17363, 14359201,
   7, 5789, 1253, 1036231, 679, 561533, 121541, 100514407,
   49, 40523, 8771, 7253617, 4753, 3930731, 850787, 703600849]

private lemma mem_divs24_of_dvd {d : ℕ} (hd : d ∣ 703600849) : d ∈ divs24 := by
  have heq : (703600849 : ℕ) = 7 * (7 * (97 * (179 * 827))) := by norm_num
  rw [heq] at hd
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := dvd_prime_mul (by norm_num : Nat.Prime 7) hd
  obtain ⟨a2, b2, ha2, hb2, rfl⟩ := dvd_prime_mul (by norm_num : Nat.Prime 7) hb1
  obtain ⟨a3, b3, ha3, hb3, rfl⟩ := dvd_prime_mul (by norm_num : Nat.Prime 97) hb2
  obtain ⟨a4, a5, ha4, ha5, rfl⟩ := dvd_prime_mul (by norm_num : Nat.Prime 179) hb3
  have ha5' : a5 = 1 ∨ a5 = 827 := (Nat.dvd_prime (by norm_num : Nat.Prime 827)).mp ha5
  rcases ha1 with rfl | rfl <;>
  rcases ha2 with rfl | rfl <;>
  rcases ha3 with rfl | rfl <;>
  rcases ha4 with rfl | rfl <;>
  rcases ha5' with rfl | rfl <;>
  simp [divs24]

private lemma divs24_no_mod :
    divs24.all (fun x => decide ((x + 1464981056) % 18319 ≠ 0)) = true := by decide

private lemma sigma_D0 : ArithmeticFunction.sigma 1 D0 = 2929962112 := by
  have hc1 : Nat.Coprime 3 (5 ^ 4) := by norm_num
  have hc2 : Nat.Coprime (3 * 5 ^ 4) 7 := by norm_num
  have hc3 : Nat.Coprime (3 * 5 ^ 4 * 7) (23 ^ 2) := by norm_num
  have hc4 : Nat.Coprime (3 * 5 ^ 4 * 7 * 23 ^ 2) 211 := by norm_num
  have hD0 : D0 = 3 * 5 ^ 4 * 7 * 23 ^ 2 * 211 := by norm_num [D0]
  rw [hD0,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc4,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc3,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1]
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp211 : Nat.Prime 211 := by norm_num
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp3 (i := 1)
  have hs5 : ArithmeticFunction.sigma 1 (5 ^ 4) = 781 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp5]
    simp [Finset.sum_range_succ]
  have hs7 : ArithmeticFunction.sigma 1 7 = 8 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp7 (i := 1)
  have hs23 : ArithmeticFunction.sigma 1 (23 ^ 2) = 553 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp23]
    simp [Finset.sum_range_succ]
  have hs211 : ArithmeticFunction.sigma 1 211 = 212 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp211 (i := 1)
  rw [hs3, hs5, hs7, hs23, hs211]
  norm_num

private lemma coprime_D0_of_prime_gt {q : ℕ} (hq : q.Prime) (hgt : 211 < q) : Nat.Coprime D0 q := by
  refine hq.coprime_iff_not_dvd.mpr ?_ |>.symm
  intro hdvd
  have hD0 : D0 = 3 * 5 ^ 4 * 7 * 23 ^ 2 * 211 := by norm_num [D0]
  rw [hD0] at hdvd
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp211 : Nat.Prime 211 := by norm_num
  have hlt : ∀ {p : ℕ}, p.Prime → p ≤ 211 → ¬ q ∣ p := fun hp hle hqp => by
    have := (Nat.dvd_prime hp).mp hqp
    rcases this with h1 | rfl
    · exact hq.ne_one h1
    · omega
  rcases hq.dvd_mul.mp hdvd with hd1 | h211
  · rcases hq.dvd_mul.mp hd1 with hd2 | h23
    · rcases hq.dvd_mul.mp hd2 with hd3 | h7
      · rcases hq.dvd_mul.mp hd3 with h3 | h5
        · exact hlt hp3 (by omega) h3
        · exact hlt hp5 (by omega) (hq.dvd_of_dvd_pow h5)
      · exact hlt hp7 (by omega) h7
    · exact hlt hp23 (by omega) (hq.dvd_of_dvd_pow h23)
  · exact hlt hp211 (by omega) h211

private lemma slot_eq {s : ℕ × ℕ × Bool} {x : ℕ × ℕ} (hs : s.2.2 = true)
    (h : x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) :
    x = (s.1, s.2.1) := by
  ext
  · exact h.2.1.symm
  · exact (h.2.2.2 hs).symm

end Erdos470Step87293

open Erdos470Step87293 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h121183 xs ys hcond hpair m hn_lt hn_weird hn_prim
  rcases hcond with ⟨hslots, hfold, hlen⟩
  by_cases h121 :
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 121183)
  · exact h121183 xs ys ⟨hslots, h121, hlen⟩ hpair hn_lt hn_weird hn_prim
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons] at hfold h121
  rcases hfold with ⟨hq1_ge, _, hq1_prime, hq1_odd, hf1_pos, hq2_ge, _, hq2_prime, hq2_odd, hf2_pos, _⟩
  have hq1_lt : q1 < 121183 := by
    by_contra hge
    have hge' : 121183 ≤ q1 := Nat.le_of_not_lt hge
    exact h121 ⟨hge', by omega, hq1_prime, hq1_odd, hf1_pos, hq2_ge, by omega, hq2_prime, hq2_odd, hf2_pos, trivial⟩
  -- Unpack xs = [(3,1),(5,4),(7,1),(23,2),(211,1)]
  rcases hslots with _ | ⟨hx1, hslots1⟩
  rcases hslots1 with _ | ⟨hx2, hslots2⟩
  rcases hslots2 with _ | ⟨hx3, hslots3⟩
  rcases hslots3 with _ | ⟨hx4, hslots4⟩
  rcases hslots4 with _ | ⟨hx5, hslots5⟩
  cases hslots5
  have he1 := slot_eq (s := (3, 1, true)) rfl hx1
  have he2 := slot_eq (s := (5, 4, true)) rfl hx2
  have he3 := slot_eq (s := (7, 1, true)) rfl hx3
  have he4 := slot_eq (s := (23, 2, true)) rfl hx4
  have he5 := slot_eq (s := (211, 1, true)) rfl hx5
  subst he1 he2 he3 he4 he5
  have hm_eq : m = D0 * q1 ^ f1 * q2 ^ f2 := by
    simp [m, D0]
    ring
  rw [hm_eq] at hn_lt hn_weird hn_prim
  set n : ℕ := D0 * q1 ^ f1 * q2 ^ f2
  have hD0_val : D0 = 1464999375 := rfl
  have hf1_eq : f1 = 1 := by
    by_contra hf1_ne
    have hf1_2 : 2 ≤ f1 := by omega
    have hp1 : 87293 ^ 2 ≤ q1 ^ f1 :=
      (Nat.pow_le_pow_left hq1_ge 2).trans (Nat.pow_le_pow_right (by omega) hf1_2)
    have hp2 : 87295 ≤ q2 ^ f2 := by
      calc 87295 ≤ q2 := by omega
        _ = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ f2 := Nat.pow_le_pow_right (by omega) hf2_pos
    have hmul : D0 * 87293 ^ 2 * 87295 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left D0 hp1) hp2
    have hbig : 10 ^ 21 ≤ D0 * 87293 ^ 2 * 87295 := by decide
    exact absurd (lt_of_le_of_lt (hbig.trans hmul) hn_lt) (lt_irrefl _)
  have hf2_eq : f2 = 1 := by
    by_contra hf2_ne
    have hf2_2 : 2 ≤ f2 := by omega
    have hp1 : 87293 ≤ q1 ^ f1 := by
      calc 87293 ≤ q1 := hq1_ge
        _ = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ f1 := Nat.pow_le_pow_right (by omega) hf1_pos
    have hp2 : 87295 ^ 2 ≤ q2 ^ f2 :=
      (Nat.pow_le_pow_left (by omega : 87295 ≤ q2) 2).trans (Nat.pow_le_pow_right (by omega) hf2_2)
    have hmul : D0 * 87293 * 87295 ^ 2 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left D0 hp1) hp2
    have hbig : 10 ^ 21 ≤ D0 * 87293 * 87295 ^ 2 := by decide
    exact absurd (lt_of_le_of_lt (hbig.trans hmul) hn_lt) (lt_irrefl _)
  have hn_val : n = D0 * q1 * q2 := by
    dsimp [n]
    rw [hf1_eq, hf2_eq, pow_one, pow_one]
  have hn_pos : 0 < n := by
    rw [hn_val]
    have : 0 < D0 := by decide
    positivity
  have hq1_cop_D0 : Nat.Coprime D0 q1 := coprime_D0_of_prime_gt hq1_prime (by omega)
  have hq2_cop_D0 : Nat.Coprime D0 q2 := coprime_D0_of_prime_gt hq2_prime (by omega)
  have hq1_cop_q2 : Nat.Coprime q1 q2 :=
    (Nat.coprime_primes hq1_prime hq2_prime).mpr (by omega)
  have hcop_D0q1_q2 : Nat.Coprime (D0 * q1) q2 := hq2_cop_D0.mul_left hq1_cop_q2
  have hsigma : ArithmeticFunction.sigma 1 n = 2929962112 * (q1 + 1) * (q2 + 1) := by
    rw [hn_val, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_D0q1_q2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hq1_cop_D0,
      sigma_D0]
    have hsq1 : ArithmeticFunction.sigma 1 q1 = q1 + 1 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hq1_prime (i := 1)
    have hsq2 : ArithmeticFunction.sigma 1 q2 = q2 + 1 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hq2_prime (i := 1)
    rw [hsq1, hsq2]
  have hsum_prop : (∑ d ∈ n.properDivisors, d) + n = ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  set e : ℕ := ArithmeticFunction.sigma 1 n - 2 * n
  have he_pos : 0 < e := by
    have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
    omega
  -- Lift divisor subset-sum interval [18, 1464962719] twice
  have hS1 : Covers (D0.properDivisors ∪ D0.properDivisors.image (q1 * ·)) 18 (1464962719 * (q1 + 1)) := by
    refine lift_span (by decide) d0_covers (by omega) ?_ (by omega)
    intro d hd hqd
    rw [Nat.mem_properDivisors] at hd hqd
    have hq1_dvd : q1 ∣ D0 := dvd_trans (dvd_mul_right q1 d) hqd.1
    exact hq1_prime.not_dvd_one ((hq1_cop_D0.symm.dvd_of_dvd_mul_left (by simpa using hq1_dvd)))
  set S1 := D0.properDivisors ∪ D0.properDivisors.image (q1 * ·)
  have hq2_ub : q2 < 7819575 := by
    have hmul_le : 1464999375 * 87293 * q2 ≤ n := by
      rw [hn_val, hD0_val]
      exact Nat.mul_le_mul_right q2 (Nat.mul_le_mul_left 1464999375 hq1_ge)
    omega
  have hS2 : Covers (S1 ∪ S1.image (q2 * ·)) 18 (1464962719 * (q1 + 1) * (q2 + 1)) := by
    have hL1_lo : 18 * q2 + 18 ≤ 1464962719 * (q1 + 1) := by omega
    refine lift_span (by omega) hS1 hL1_lo ?_ (by omega)
    intro d _ hqd
    have hqd_dvd : q2 * d ∣ D0 * q1 := by
      rcases Finset.mem_union.mp hqd with h0 | him
      · rw [Nat.mem_properDivisors] at h0
        exact dvd_mul_of_dvd_left h0.1 q1
      · obtain ⟨d0, hd0, heq⟩ := Finset.mem_image.mp him
        rw [← heq]
        rw [Nat.mem_properDivisors] at hd0
        rw [mul_comm q1 d0]
        exact mul_dvd_mul_right hd0.1 q1
    have hq2_dvd : q2 ∣ D0 * q1 := dvd_trans (dvd_mul_right q2 d) hqd_dvd
    have hq2_1 : q2 ∣ Nat.gcd (D0 * q1) q2 := Nat.dvd_gcd hq2_dvd dvd_rfl
    rw [hcop_D0q1_q2] at hq2_1
    exact hq2_prime.not_dvd_one hq2_1
  have hS2_sub : S1 ∪ S1.image (q2 * ·) ⊆ n.properDivisors := by
    have hS1_sub : ∀ x ∈ S1, x ∣ D0 * q1 ∧ x < D0 * q1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with h0 | him
      · rw [Nat.mem_properDivisors] at h0
        refine ⟨dvd_mul_of_dvd_left h0.1 q1, ?_⟩
        exact lt_of_lt_of_le h0.2 (Nat.le_mul_of_pos_right D0 (by omega))
      · obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp him
        rw [Nat.mem_properDivisors] at hd0
        refine ⟨by rw [mul_comm]; exact mul_dvd_mul_right hd0.1 q1, ?_⟩
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right hd0.2 (by omega)
    intro x hx
    rw [Nat.mem_properDivisors, hn_val]
    rcases Finset.mem_union.mp hx with h1 | him
    · obtain ⟨hdvd, hlt⟩ := hS1_sub x h1
      refine ⟨dvd_mul_of_dvd_left hdvd q2, ?_⟩
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right (D0 * q1) (by omega))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
      obtain ⟨hdvd, hlt⟩ := hS1_sub y hy
      refine ⟨by rw [mul_comm]; exact mul_dvd_mul_right hdvd q2, ?_⟩
      rw [mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have he_le : e ≤ 1464962719 * (q1 + 1) * (q2 + 1) := by
    have hsig_eq : ArithmeticFunction.sigma 1 n = 2929962112 * (q1 + 1) * (q2 + 1) := hsigma
    have hn_eq2 : n = 1464999375 * q1 * q2 := hn_val
    have he_eq : e = ArithmeticFunction.sigma 1 n - 2 * n := rfl
    have h2n_le : 2 * n ≤ ArithmeticFunction.sigma 1 n := by omega
    have hq1_nn : (0 : ℤ) ≤ q1 := Nat.cast_nonneg _
    have hq2_nn : (0 : ℤ) ≤ q2 := Nat.cast_nonneg _
    zify [h2n_le] at he_eq ⊢
    rw [hsig_eq, hn_eq2] at he_eq
    push_cast at he_eq
    nlinarith
  have he_lt : e < 18 := by
    by_contra hge18
    have h18 : 18 ≤ e := Nat.le_of_not_lt hge18
    obtain ⟨B, hBS2, hBsum⟩ := hS2 e h18 he_le
    have hBn : B ⊆ n.properDivisors := Finset.Subset.trans hBS2 hS2_sub
    have hsum_diff : ∑ x ∈ n.properDivisors \ B, x = n := by
      have hpart := Finset.sum_sdiff hBn (f := id)
      dsimp only [id_eq] at hpart
      have h2n_le : 2 * n ≤ ArithmeticFunction.sigma 1 n := by omega
      omega
    exact hn_weird.2 ⟨hn_pos, n.properDivisors \ B, Finset.sdiff_subset, hsum_diff⟩
  have he_mod4 : e % 4 = 2 := by
    have hsig4 : ArithmeticFunction.sigma 1 n % 4 = 0 := by
      rw [hsigma]
      have : (2929962112 : ℕ) = 4 * 732490528 := by decide
      rw [this, mul_assoc, mul_assoc]
      exact Nat.mul_mod_right 4 _
    have h2n4 : (2 * n) % 4 = 2 := by
      rw [hn_val]
      have hD0_odd : D0 = 2 * 732499687 + 1 := by decide
      obtain ⟨k1, rfl⟩ := hq1_odd
      obtain ⟨k2, rfl⟩ := hq2_odd
      rw [hD0_odd]
      have hexp : 2 * ((2 * 732499687 + 1) * (2 * k1 + 1) * (2 * k2 + 1)) =
          4 * (732499687 * (2 * k1 + 1) * (2 * k2 + 1) + k1 * (2 * k2 + 1) + k2) + 2 := by ring
      rw [hexp]
      omega
    omega
  have he_dvd7 : 7 ∣ e := by
    have hsig7 : 7 ∣ ArithmeticFunction.sigma 1 n := by
      rw [hsigma]
      have : (2929962112 : ℕ) = 7 * 418566016 := by decide
      rw [this, mul_assoc, mul_assoc]
      exact dvd_mul_right 7 _
    have h2n7 : 7 ∣ 2 * n := by
      rw [hn_val]
      have : D0 = 7 * 209285625 := by decide
      rw [this]
      exact ⟨2 * 209285625 * q1 * q2, by ring⟩
    exact Nat.dvd_sub hsig7 h2n7
  have he_eq14 : e = 14 := by
    obtain ⟨k, hk⟩ := he_dvd7
    omega
  -- Plug e = 14 into Diophantine equation
  have h2n_le : 2 * n ≤ ArithmeticFunction.sigma 1 n := by omega
  have hdioph :
      ((18319 * (q1 : ℤ) - 1464981056) * (18319 * (q2 : ℤ) - 1464981056) : ℤ) =
        2146196331426711767 := by
    have hsig_nat : ArithmeticFunction.sigma 1 n = 2 * n + 14 := by omega
    have hsig : (ArithmeticFunction.sigma 1 n : ℤ) = 2 * (n : ℤ) + 14 := by
      exact_mod_cast hsig_nat
    rw [hsigma, hn_val] at hsig
    have hD0z : (D0 : ℤ) = 1464999375 := rfl
    push_cast at hsig
    rw [hD0z] at hsig
    have hid :
        2 * ((18319 * (q1 : ℤ) - 1464981056) * (18319 * (q2 : ℤ) - 1464981056)) =
          18319 * (2 * (1464999375 * (q1 : ℤ) * q2) + 14 -
            2929962112 * ((q1 : ℤ) + 1) * ((q2 : ℤ) + 1)) +
          2 * 2146196331426711767 := by ring
    rw [← hsig] at hid
    linarith
  set d1 : ℕ := 18319 * q1 - 1464981056
  set d2 : ℕ := 18319 * q2 - 1464981056
  have hd1_pos : 0 < d1 := by omega
  have hd1_lt : d1 < 754970321 := by omega
  have hd2_ge : 1464981056 ≤ 18319 * q2 := by omega
  have hd1_ge : 1464981056 ≤ 18319 * q1 := by omega
  have hmul_d : d1 * d2 = 703600849 * 3050303783 := by
    dsimp [d1, d2]
    zify [hd1_ge, hd2_ge]
    rw [hdioph]
  have hd1_dvd : d1 ∣ 703600849 * 3050303783 := ⟨d2, hmul_d.symm⟩
  have hd1_not_P0 : ¬ 3050303783 ∣ d1 := by
    intro hdiv
    have := Nat.le_of_dvd hd1_pos hdiv
    omega
  have hd1_cop_P0 : Nat.Coprime d1 3050303783 :=
    (prime_P0.coprime_iff_not_dvd.mpr hd1_not_P0).symm
  have hd1_dvd_M0 : d1 ∣ 703600849 := hd1_cop_P0.dvd_of_dvd_mul_right hd1_dvd
  have hmem := mem_divs24_of_dvd hd1_dvd_M0
  have hno := List.all_eq_true.mp divs24_no_mod d1 hmem
  have hne0 : (d1 + 1464981056) % 18319 ≠ 0 := of_decide_eq_true hno
  have heq0 : d1 + 1464981056 = 18319 * q1 := by omega
  rw [heq0] at hne0
  exact hne0 (Nat.mul_mod_right 18319 q1)

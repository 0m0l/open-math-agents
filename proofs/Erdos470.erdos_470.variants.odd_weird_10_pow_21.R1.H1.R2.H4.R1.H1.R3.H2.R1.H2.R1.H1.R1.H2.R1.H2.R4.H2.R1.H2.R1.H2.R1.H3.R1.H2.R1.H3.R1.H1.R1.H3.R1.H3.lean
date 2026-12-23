import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1
-- Credit: @dr-jun

namespace Erdos470Step2903

open scoped BigOperators

private def D0 : ℕ := 113591595

private def base8 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31]

private def tail119 : List ℕ :=
  [39, 43, 57, 65, 69, 93, 95, 115, 129, 155, 195, 215, 247, 285, 299, 345, 403, 437, 465, 559,
   589, 645, 713, 741, 817, 897, 989, 1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139, 2185,
   2451, 2795, 2945, 2967, 3565, 3705, 3999, 4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657,
   8385, 8835, 9269, 10621, 10695, 12255, 12857, 13547, 14835, 17043, 17329, 18791, 19995, 22971,
   25327, 27807, 28405, 30659, 31863, 38285, 38571, 40641, 46345, 51987, 53105, 56373, 64285,
   67735, 75981, 85215, 86645, 91977, 93955, 114855, 126635, 139035, 153295, 159315, 176111,
   192855, 203205, 244283, 259935, 281865, 329251, 379905, 398567, 459885, 528333, 582521,
   732849, 880555, 987753, 1195701, 1221415, 1646255, 1747563, 1992835, 2641665, 2912605,
   3664245, 4938765, 5978505, 7572773, 8737815, 22718319, 37863865]

private def all127 : List ℕ := tail119.reverse ++ base8

private def Covers (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ B ⊆ S, ∑ x ∈ B, x = s

private def ListCovers (L : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = s

private def base8Witnesses : List (List ℕ) :=
  [[31], [1, 31], [1, 13, 19], [3, 31], [1, 3, 31], [5, 31], [1, 5, 31], [15, 23],
   [1, 15, 23], [1, 3, 5, 31], [3, 15, 23], [19, 23], [1, 19, 23], [13, 31], [1, 13, 31],
   [15, 31], [1, 15, 31], [1, 3, 13, 31], [3, 15, 31], [19, 31], [1, 19, 31], [1, 5, 15, 31],
   [3, 19, 31], [23, 31], [1, 23, 31], [1, 5, 19, 31], [3, 23, 31], [1, 3, 23, 31], [5, 23, 31],
   [1, 5, 23, 31], [1, 3, 15, 19, 23], [3, 5, 23, 31], [13, 19, 31], [1, 13, 19, 31],
   [15, 19, 31], [1, 15, 19, 31], [13, 23, 31], [1, 13, 23, 31], [15, 23, 31], [1, 15, 23, 31],
   [1, 3, 13, 23, 31], [3, 15, 23, 31], [19, 23, 31], [1, 19, 23, 31], [1, 5, 15, 23, 31],
   [3, 19, 23, 31], [1, 3, 19, 23, 31], [5, 19, 23, 31], [1, 5, 19, 23, 31]]

private def isSublistBool : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a = b then isSublistBool as bs else isSublistBool (a :: as) bs

private lemma sublist_of_isSublistBool :
    ∀ {xs ys : List ℕ}, isSublistBool xs ys = true → xs.Sublist ys
  | [], _, _ => List.nil_sublist _
  | _ :: _, [], h => by simp [isSublistBool] at h
  | a :: as, b :: bs, h => by
    simp only [isSublistBool] at h
    split_ifs at h with hab
    · subst hab
      exact List.Sublist.cons_cons a (sublist_of_isSublistBool h)
    · exact (sublist_of_isSublistBool h).trans (List.sublist_cons_self b bs)

private def checkWits (lo : ℕ) : List (List ℕ) → Bool
  | [] => true
  | w :: ws => isSublistBool w base8 && decide (w.sum = lo) && checkWits (lo + 1) ws

private lemma checkBase8_true : checkWits 31 base8Witnesses = true := by decide

private lemma base8_of_checkWits :
    ∀ (ws : List (List ℕ)) (lo : ℕ),
      checkWits lo ws = true →
      ∀ s, lo ≤ s → s < lo + ws.length → ∃ sub : List ℕ, sub.Sublist base8 ∧ sub.sum = s
  | [], _, _, _, hs1, hs2 => by simp at hs2; omega
  | w :: ws, lo, h, s, hs1, hs2 => by
    simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hsub, hsum⟩, hrest⟩
    by_cases heq : s = lo
    · subst heq
      exact ⟨w, sublist_of_isSublistBool hsub, hsum⟩
    · exact base8_of_checkWits ws (lo + 1) hrest s (by omega) (by simp at hs2; omega)

private lemma base8_listCovers : ListCovers base8 31 79 := by
  intro s hs1 hs2
  have hlen : base8Witnesses.length = 49 := rfl
  exact base8_of_checkWits base8Witnesses 31 checkBase8_true s hs1 (by omega)

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (31 + d ≤ hi + 1) && checkTail (hi + d) ds

private lemma checkTail_true : checkTail 79 tail119 = true := by decide

private lemma listCovers_append (ds acc : List ℕ) (hi : ℕ)
    (hacc : ListCovers acc 31 hi) (hchk : checkTail hi ds = true) :
    ListCovers (ds.reverse ++ acc) 31 (hi + ds.sum) := by
  induction ds generalizing acc hi with
  | nil => simpa using hacc
  | cons d ds ih =>
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hstep : ListCovers (d :: acc) 31 (hi + d) := by
      intro s hs1 hs2
      by_cases hle : s ≤ hi
      · obtain ⟨sub, hsub, hsum⟩ := hacc s hs1 hle
        exact ⟨sub, hsub.trans (List.sublist_cons_self d acc), hsum⟩
      · obtain ⟨sub, hsub, hsum⟩ := hacc (s - d) (by omega) (by omega)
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

private def checkStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && checkStrictAsc (b :: t)

private lemma strictAsc_gt :
    ∀ {a : ℕ} {t : List ℕ}, checkStrictAsc (a :: t) = true → ∀ x ∈ t, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: bs, h, x, hx => by
    simp only [checkStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (strictAsc_gt h.2 x hx')

private lemma nodup_of_strictAsc :
    ∀ {L : List ℕ}, checkStrictAsc L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: bs, h => by
    have hgt := strictAsc_gt h
    have htail : checkStrictAsc (b :: bs) = true := by
      simp only [checkStrictAsc, Bool.and_eq_true] at h
      exact h.2
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_strictAsc htail⟩
    exact absurd (hgt a hmem) (lt_irrefl a)

private lemma all127_nodup : all127.Nodup := by
  have hchk : checkStrictAsc (base8 ++ tail119) = true := by decide
  have hnd := nodup_of_strictAsc hchk
  have hperm : (base8 ++ tail119).Perm all127 := by
    dsimp [all127]
    exact List.perm_append_comm.trans ((List.reverse_perm tail119).symm.append List.Perm.rfl)
  exact hperm.nodup_iff.mp hnd

private lemma all127_proper :
    all127.all (fun d => decide (d ≠ 0 ∧ D0 % d = 0 ∧ d < D0)) = true := by decide

private lemma tail119_sum : 79 + tail119.sum = 113490614 := by decide

private lemma d0_covers : Covers D0.properDivisors 31 113490614 := by
  have hlc : ListCovers all127 31 113490614 := by
    rw [← tail119_sum]
    exact listCovers_append tail119 base8 79 base8_listCovers checkTail_true
  intro s hs1 hs2
  obtain ⟨sub, hsub, hsum⟩ := hlc s hs1 hs2
  refine ⟨sub.toFinset, ?_, ?_⟩
  · intro x hx
    have hx_mem : x ∈ all127 := hsub.subset (List.mem_toFinset.mp hx)
    have hp := List.all_eq_true.mp all127_proper x hx_mem
    obtain ⟨_, hdvd, hlt⟩ := of_decide_eq_true hp
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, hlt⟩
  · rw [sum_toFinset_of_nodup (all127_nodup.sublist hsub), hsum]

private lemma lift_span {S : Finset ℕ} {L q : ℕ}
    (h31 : 31 ≤ L) (hS : Covers S 31 L) (hq : 31 * q + 31 ≤ L)
    (hdisj : ∀ d ∈ S, q * d ∉ S) (hq_pos : 0 < q) :
    Covers (S ∪ S.image (q * ·)) 31 (L * (q + 1)) := by
  intro s hs1 hs2
  by_cases hle : s ≤ L
  · obtain ⟨B, hBS, hBsum⟩ := hS s hs1 hle
    exact ⟨B, Finset.Subset.trans hBS Finset.subset_union_left, hBsum⟩
  · set u := min L ((s - 31) / q)
    have hq31_le : 31 ≤ (s - 31) / q := by
      rw [Nat.le_div_iff_mul_le hq_pos]
      omega
    have hu_lo : 31 ≤ u := le_min h31 hq31_le
    have hu_hi : u ≤ L := min_le_left _ _
    set t := s - q * u
    have hqu_le : q * u ≤ s - 31 := by
      calc
        q * u ≤ q * ((s - 31) / q) := Nat.mul_le_mul_left q (min_le_right _ _)
        _ ≤ s - 31 := Nat.mul_div_le (s - 31) q
    have ht_lo : 31 ≤ t := by omega
    have ht_hi : t ≤ L := by
      by_cases hdiv : (s - 31) / q ≤ L
      · have hu_eq : u = (s - 31) / q := min_eq_right hdiv
        have hrem : s - 31 < q * ((s - 31) / q) + q := by
          have := Nat.lt_div_mul_add hq_pos (a := s - 31)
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

private lemma mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ (qs : List ℕ), (∀ x ∈ qs, x.Prime) → q ∣ qs.prod → q ∈ qs
  | [], _, hd => absurd hd (by simp [hq.ne_one])
  | x :: xs, hqs, hd => by
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hx : x.Prime := hqs x (by simp)
      exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime hx).mp hqx |>.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr
        (Or.inr (mem_of_prime_dvd_list_prod hq xs (fun y hy => hqs y (by simp [hy])) hqxs))

private lemma lucas_cert (p a : ℕ) (hp : 1 < p) (qs : List ℕ)
    (hlt : p - 1 < 2 ^ 55)
    (hpow1 : modPowAux a p 55 (p - 1) = 1)
    (hfac : qs.prod = p - 1)
    (hqs_prime : ∀ q ∈ qs, q.Prime)
    (hqs_ne1 : qs.all (fun q => decide ((modPowAux a p 55 ((p - 1) / q)) % p ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p ((a : ℕ) : ZMod p)
  · rw [← zmod_pow_eq_modPowAux 55 a p (p - 1) hlt, hpow1]
    norm_num
  · intro q hq hdvd
    rw [← hfac] at hdvd
    have hmem := mem_of_prime_dvd_list_prod hq qs hqs_prime hdvd
    have hne := of_decide_eq_true (List.all_eq_true.mp hqs_ne1 q hmem)
    have hdiv_lt : (p - 1) / q < 2 ^ 55 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [← zmod_pow_eq_modPowAux 55 a p ((p - 1) / q) hdiv_lt]
    exact zmod_cast_ne_one_of_mod_ne_one hp hne

private lemma prime_10477 : Nat.Prime 10477 := by
  refine lucas_cert 10477 2 (by norm_num) [2, 2, 3, 3, 3, 97]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 97) with rfl | rfl | rfl <;> norm_num

private lemma prime_167633 : Nat.Prime 167633 := by
  refine lucas_cert 167633 3 (by norm_num) [2, 2, 2, 2, 10477]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 10477) with rfl | rfl
  · norm_num
  · exact prime_10477

private lemma prime_129077411 : Nat.Prime 129077411 := by
  refine lucas_cert 129077411 6 (by norm_num) [2, 5, 7, 11, 167633]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 167633) with
    rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_167633

private lemma prime_258154823 : Nat.Prime 258154823 := by
  refine lucas_cert 258154823 5 (by norm_num) [2, 129077411]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 129077411) with rfl | rfl
  · norm_num
  · exact prime_129077411

private lemma prime_456934036711 : Nat.Prime 456934036711 := by
  refine lucas_cert 456934036711 3 (by norm_num) [2, 3, 5, 59, 258154823]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 59 ∨ q = 258154823) with
    rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_258154823

private lemma prime_1090273 : Nat.Prime 1090273 := by
  refine lucas_cert 1090273 5 (by norm_num) [2, 2, 2, 2, 2, 3, 41, 277]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 277) with
    rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_1057564811 : Nat.Prime 1057564811 := by
  refine lucas_cert 1057564811 2 (by norm_num) [2, 5, 97, 1090273]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 5 ∨ q = 97 ∨ q = 1090273) with
    rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1090273

private lemma prime_4337 : Nat.Prime 4337 := by
  refine lucas_cert 4337 3 (by norm_num) [2, 2, 2, 2, 271]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 271) with rfl | rfl <;> norm_num

private lemma prime_22621793 : Nat.Prime 22621793 := by
  refine lucas_cert 22621793 3 (by norm_num) [2, 2, 2, 2, 2, 163, 4337]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 163 ∨ q = 4337) with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4337

private lemma prime_45243587 : Nat.Prime 45243587 := by
  refine lucas_cert 45243587 2 (by norm_num) [2, 22621793]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 22621793) with rfl | rfl
  · norm_num
  · exact prime_22621793

private lemma prime_10039 : Nat.Prime 10039 := by
  refine lucas_cert 10039 3 (by norm_num) [2, 3, 7, 239]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 239) with
    rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_162109 : Nat.Prime 162109 := by
  refine lucas_cert 162109 2 (by norm_num) [2, 2, 3, 3, 3, 19, 79]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 79) with
    rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_1081591249 : Nat.Prime 1081591249 := by
  refine lucas_cert 1081591249 11 (by norm_num) [2, 2, 2, 2, 3, 139, 162109]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 139 ∨ q = 162109) with
    rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_162109

private lemma prime_20089 : Nat.Prime 20089 := by
  refine lucas_cert 20089 7 (by norm_num) [2, 2, 2, 3, 3, 3, 3, 31]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 31) with rfl | rfl | rfl <;> norm_num

private lemma prime_62155367 : Nat.Prime 62155367 := by
  refine lucas_cert 62155367 10 (by norm_num) [2, 7, 13, 17, 20089]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 20089) with
    rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20089

private lemma prime_38536327541 : Nat.Prime 38536327541 := by
  refine lucas_cert 38536327541 2 (by norm_num) [2, 2, 5, 31, 62155367]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 5 ∨ q = 31 ∨ q = 62155367) with
    rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62155367

private lemma prime_77072655083 : Nat.Prime 77072655083 := by
  refine lucas_cert 77072655083 2 (by norm_num) [2, 38536327541]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 38536327541) with rfl | rfl
  · norm_num
  · exact prime_38536327541

private lemma prime_403244131394257 : Nat.Prime 403244131394257 := by
  refine lucas_cert 403244131394257 5 (by norm_num) [2, 2, 2, 2, 3, 109, 77072655083]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 109 ∨ q = 77072655083) with
    rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_77072655083

private lemma prime_21017 : Nat.Prime 21017 := by
  refine lucas_cert 21017 3 (by norm_num) [2, 2, 2, 37, 71]
    (by norm_num) (by decide) (by norm_num) ?_ (by decide)
  intro q hq
  rcases (by simpa using hq : q = 2 ∨ q = 37 ∨ q = 71) with rfl | rfl | rfl <;> norm_num

private lemma dvd_prime_mul {p m d : ℕ} (hp : p.Prime) (hd : d ∣ p * m) :
    ∃ a b, (a = 1 ∨ a = p) ∧ b ∣ m ∧ d = a * b := by
  by_cases hpd : p ∣ d
  · obtain ⟨b, rfl⟩ := hpd
    refine ⟨p, b, Or.inr rfl, ?_, rfl⟩
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
  · refine ⟨1, d, Or.inl rfl, ?_, by ring⟩
    exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd

private lemma dvd_two_primes {p1 p2 d : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hd : d ∣ p1 * p2) :
    d ∈ [1, p1, p2, p1 * p2] := by
  obtain ⟨a1, a2, ha1, ha2, rfl⟩ := dvd_prime_mul hp1 hd
  have ha2' := (Nat.dvd_prime hp2).mp ha2
  rcases ha1 with rfl | rfl <;> rcases ha2' with rfl | rfl <;> simp

private lemma dvd_three_primes {p1 p2 p3 d : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hd : d ∣ p1 * p2 * p3) :
    d ∈ [1, p1, p2, p1 * p2, p3, p1 * p3, p2 * p3, p1 * p2 * p3] := by
  rw [mul_assoc] at hd
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := dvd_prime_mul hp1 hd
  obtain ⟨a2, a3, ha2, ha3, rfl⟩ := dvd_prime_mul hp2 hb1
  have ha3' := (Nat.dvd_prime hp3).mp ha3
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> rcases ha3' with rfl | rfl <;> simp [mul_assoc]

private lemma sigma_D0 : ArithmeticFunction.sigma 1 D0 = 227082240 := by
  have hc1 : Nat.Coprime 3 5 := by norm_num
  have hc2 : Nat.Coprime (3 * 5) 13 := by norm_num
  have hc3 : Nat.Coprime (3 * 5 * 13) 19 := by norm_num
  have hc4 : Nat.Coprime (3 * 5 * 13 * 19) 23 := by norm_num
  have hc5 : Nat.Coprime (3 * 5 * 13 * 19 * 23) 31 := by norm_num
  have hc6 : Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) 43 := by norm_num
  have hD0 : D0 = 3 * 5 * 13 * 19 * 23 * 31 * 43 := by norm_num [D0]
  rw [hD0,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc6,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc5,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc4,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc3,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1]
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3) (i := 1)
  have hs5 : ArithmeticFunction.sigma 1 5 = 6 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5) (i := 1)
  have hs13 : ArithmeticFunction.sigma 1 13 = 14 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13) (i := 1)
  have hs19 : ArithmeticFunction.sigma 1 19 = 20 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19) (i := 1)
  have hs23 : ArithmeticFunction.sigma 1 23 = 24 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23) (i := 1)
  have hs31 : ArithmeticFunction.sigma 1 31 = 32 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31) (i := 1)
  have hs43 : ArithmeticFunction.sigma 1 43 = 44 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43) (i := 1)
  rw [hs3, hs5, hs13, hs19, hs23, hs31, hs43]
  norm_num

private lemma coprime_D0_of_prime_gt {q : ℕ} (hq : q.Prime) (hgt : 43 < q) : Nat.Coprime D0 q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hD0 : D0 = 3 * 5 * 13 * 19 * 23 * 31 * 43 := by norm_num [D0]
  rw [hD0] at hdvd
  have hlt : ∀ {p : ℕ}, p.Prime → p ≤ 43 → ¬ q ∣ p := fun hp hle hqp => by
    rcases (Nat.dvd_prime hp).mp hqp with h1 | rfl
    · exact hq.ne_one h1
    · omega
  rcases hq.dvd_mul.mp hdvd with hd1 | h43
  · rcases hq.dvd_mul.mp hd1 with hd2 | h31
    · rcases hq.dvd_mul.mp hd2 with hd3 | h23
      · rcases hq.dvd_mul.mp hd3 with hd4 | h19
        · rcases hq.dvd_mul.mp hd4 with hd5 | h13
          · rcases hq.dvd_mul.mp hd5 with h3 | h5
            · exact hlt (by norm_num) (by omega) h3
            · exact hlt (by norm_num) (by omega) h5
          · exact hlt (by norm_num) (by omega) h13
        · exact hlt (by norm_num) (by omega) h19
      · exact hlt (by norm_num) (by omega) h23
    · exact hlt (by norm_num) (by omega) h31
  · exact hlt (by norm_num) (by omega) h43

private lemma slot_eq {s : ℕ × ℕ × Bool} {x : ℕ × ℕ} (hs : s.2.2 = true)
    (h : x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) :
    x = (s.1, s.2.1) := by
  ext
  · exact h.2.1.symm
  · exact (h.2.2.2 hs).symm

private lemma properDivisors_mul_subset {S : Finset ℕ} {M q : ℕ} (hq : 0 < q)
    (hS : ∀ d ∈ S, d ∣ M ∧ d < M) :
    ∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | him
  · obtain ⟨hdvd, hlt⟩ := hS x h
    exact ⟨dvd_mul_of_dvd_left hdvd q, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right M hq)⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    obtain ⟨hdvd, hlt⟩ := hS y hy
    refine ⟨by rw [mul_comm]; exact mul_dvd_mul_right hdvd q, ?_⟩
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hlt hq

private lemma lift_step {S : Finset ℕ} {M L q : ℕ}
    (hL : 31 ≤ L) (hS : Covers S 31 L) (hS_sub : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hq_pos : 0 < q) (hq_le : 31 * q + 31 ≤ L) (hcop : Nat.Coprime M q) (hqp : q.Prime) :
    ∃ S' : Finset ℕ, (∀ x ∈ S', x ∣ M * q ∧ x < M * q) ∧ Covers S' 31 (L * (q + 1)) := by
  refine ⟨S ∪ S.image (q * ·), properDivisors_mul_subset hq_pos hS_sub,
    lift_span hL hS hq_le ?_ hq_pos⟩
  intro d _ hqd
  have hqdvd : q ∣ M := dvd_trans (dvd_mul_right q d) (hS_sub (q * d) hqd).1
  have hq1 : q ∣ Nat.gcd M q := Nat.dvd_gcd hqdvd dvd_rfl
  rw [hcop] at hq1
  exact hqp.not_dvd_one hq1

private lemma le_pow_of_le {a b k : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) (hk : 0 < k) : a ≤ b ^ k :=
  hab.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ b) hk)

private lemma unpack8 {q1_val : ℕ} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true),
       (43, 1, true), (q1_val, 1, false)] xs) :
    ∃ e8 : ℕ, xs = [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1_val, e8)] ∧
      q1_val.Prime ∧ 1 ≤ e8 := by
  cases h with | cons hx1 h1 =>
  cases h1 with | cons hx2 h2 =>
  cases h2 with | cons hx3 h3 =>
  cases h3 with | cons hx4 h4 =>
  cases h4 with | cons hx5 h5 =>
  cases h5 with | cons hx6 h6 =>
  cases h6 with | cons hx7 h7 =>
  cases h7 with | cons hx8 h8 =>
  cases h8 with | nil =>
  have he1 := slot_eq (s := (3, 1, true)) rfl hx1
  have he2 := slot_eq (s := (5, 1, true)) rfl hx2
  have he3 := slot_eq (s := (13, 1, true)) rfl hx3
  have he4 := slot_eq (s := (19, 1, true)) rfl hx4
  have he5 := slot_eq (s := (23, 1, true)) rfl hx5
  have he6 := slot_eq (s := (31, 1, true)) rfl hx6
  have he7 := slot_eq (s := (43, 1, true)) rfl hx7
  rcases hx8 with ⟨hq1p, hq1eq, he8pos, _⟩
  change q1_val = _ at hq1eq
  refine ⟨_, ?_, hq1eq ▸ hq1p, he8pos⟩
  rw [he1, he2, he3, he4, he5, he6, he7]
  refine congrArg (fun z => [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), z]) ?_
  exact Prod.ext hq1eq.symm rfl

private lemma e30_of_closes_case (q1_val : ℕ) (hq1_lo : 2903 ≤ q1_val) (hq1_hi : q1_val ≤ 2953)
    (xs ys : List (ℕ × ℕ))
    (hslots : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true),
       (43, 1, true), (q1_val, 1, false)] xs)
    (hfold : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) (q1_val + 2))
    (hlen : ys.length = 2)
    (hn_lt : ((xs ++ ys).map fun (p, e) => p ^ e).prod < 10 ^ 21)
    (hn_weird : Nat.Weird ((xs ++ ys).map fun (p, e) => p ^ e).prod) :
    ∃ q2 q3 : ℕ, q1_val + 2 ≤ q2 ∧ q2 < q3 ∧
      ((7569408 * ((q1_val : ℤ) + 1) * ((q2 : ℤ) + 1) * ((q3 : ℤ) + 1) -
        7572773 * (q1_val : ℤ) * q2 * q3 : ℤ) = 1) := by
  rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons] at hfold
  rcases hfold with ⟨hq2_ge, _, hq2_prime, _, hf2_pos, hq3_ge, _, hq3_prime, _, hf3_pos, _⟩
  obtain ⟨e8, rfl, hq1_prime', he8_pos⟩ := unpack8 hslots
  have hm_eq : ((([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1),
      (q1_val, e8)] : List (ℕ × ℕ)) ++ [(q2, f2), (q3, f3)]).map fun (p, e) => p ^ e).prod =
      D0 * q1_val ^ e8 * q2 ^ f2 * q3 ^ f3 := by
    simp [D0]
    ring
  rw [hm_eq] at hn_lt hn_weird
  set n : ℕ := D0 * q1_val ^ e8 * q2 ^ f2 * q3 ^ f3
  have he8_eq : e8 = 1 := by
    by_contra he8_ne
    have he8_2 : 2 ≤ e8 := by omega
    have hp1 : 2903 ^ 2 ≤ q1_val ^ e8 :=
      (Nat.pow_le_pow_left hq1_lo 2).trans (Nat.pow_le_pow_right (by omega) he8_2)
    have hp2 : 2905 ≤ q2 ^ f2 := le_pow_of_le (by omega) (by decide) hf2_pos
    have hp3 : 2907 ≤ q3 ^ f3 := le_pow_of_le (by omega) (by decide) hf3_pos
    have hmul : D0 * 2903 ^ 2 * 2905 * 2907 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left D0 hp1) hp2) hp3
    have hbig : 10 ^ 21 ≤ D0 * 2903 ^ 2 * 2905 * 2907 := by decide
    exact absurd (lt_of_le_of_lt (hbig.trans hmul) hn_lt) (lt_irrefl _)
  have hf2_eq : f2 = 1 := by
    by_contra hf2_ne
    have hf2_2 : 2 ≤ f2 := by omega
    have hp1 : 2903 ≤ q1_val ^ e8 :=
      le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1_val) he8_pos)
    have hp2 : 2905 ^ 2 ≤ q2 ^ f2 :=
      (Nat.pow_le_pow_left (by omega : 2905 ≤ q2) 2).trans (Nat.pow_le_pow_right (by omega) hf2_2)
    have hp3 : 2907 ≤ q3 ^ f3 := le_pow_of_le (by omega) (by decide) hf3_pos
    have hmul : D0 * 2903 * 2905 ^ 2 * 2907 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left D0 hp1) hp2) hp3
    have hbig : 10 ^ 21 ≤ D0 * 2903 * 2905 ^ 2 * 2907 := by decide
    exact absurd (lt_of_le_of_lt (hbig.trans hmul) hn_lt) (lt_irrefl _)
  have hf3_eq : f3 = 1 := by
    by_contra hf3_ne
    have hf3_2 : 2 ≤ f3 := by omega
    have hp1 : 2903 ≤ q1_val ^ e8 :=
      le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q1_val) he8_pos)
    have hp2 : 2905 ≤ q2 ^ f2 := le_pow_of_le (by omega) (by decide) hf2_pos
    have hp3 : 2907 ^ 2 ≤ q3 ^ f3 :=
      (Nat.pow_le_pow_left (by omega : 2907 ≤ q3) 2).trans (Nat.pow_le_pow_right (by omega) hf3_2)
    have hmul : D0 * 2903 * 2905 * 2907 ^ 2 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left D0 hp1) hp2) hp3
    have hbig : 10 ^ 21 ≤ D0 * 2903 * 2905 * 2907 ^ 2 := by decide
    exact absurd (lt_of_le_of_lt (hbig.trans hmul) hn_lt) (lt_irrefl _)
  have hn_val : n = D0 * q1_val * q2 * q3 := by
    dsimp [n]
    rw [he8_eq, hf2_eq, hf3_eq, pow_one, pow_one, pow_one]
  have hn_pos : 0 < n := by
    rw [hn_val]
    have : 0 < D0 := by decide
    positivity
  have hD0_val : D0 = 113591595 := rfl
  have hq3_ub : q3 < 1043934092 := by
    have hmul_le : 113591595 * 2903 * 2905 * q3 ≤ n := by
      rw [hn_val, hD0_val]
      exact Nat.mul_le_mul_right q3 (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 hq1_lo) (by omega))
    omega
  have hq1_cop_D0 : Nat.Coprime D0 q1_val := coprime_D0_of_prime_gt hq1_prime' (by omega)
  have hq2_cop_D0 : Nat.Coprime D0 q2 := coprime_D0_of_prime_gt hq2_prime (by omega)
  have hq3_cop_D0 : Nat.Coprime D0 q3 := coprime_D0_of_prime_gt hq3_prime (by omega)
  have hq1_cop_q2 : Nat.Coprime q1_val q2 := (Nat.coprime_primes hq1_prime' hq2_prime).mpr (by omega)
  have hq1_cop_q3 : Nat.Coprime q1_val q3 := (Nat.coprime_primes hq1_prime' hq3_prime).mpr (by omega)
  have hq2_cop_q3 : Nat.Coprime q2 q3 := (Nat.coprime_primes hq2_prime hq3_prime).mpr (by omega)
  have hcop_D0q1_q2 : Nat.Coprime (D0 * q1_val) q2 := hq2_cop_D0.mul_left hq1_cop_q2
  have hcop_D0q1q2_q3 : Nat.Coprime (D0 * q1_val * q2) q3 :=
    (hq3_cop_D0.mul_left hq1_cop_q3).mul_left hq2_cop_q3
  have hsigma : ArithmeticFunction.sigma 1 n =
      227082240 * (q1_val + 1) * (q2 + 1) * (q3 + 1) := by
    rw [hn_val, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_D0q1q2_q3,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_D0q1_q2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hq1_cop_D0,
      sigma_D0]
    have hsq1 : ArithmeticFunction.sigma 1 q1_val = q1_val + 1 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hq1_prime' (i := 1)
    have hsq2 : ArithmeticFunction.sigma 1 q2 = q2 + 1 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hq2_prime (i := 1)
    have hsq3 : ArithmeticFunction.sigma 1 q3 = q3 + 1 := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hq3_prime (i := 1)
    rw [hsq1, hsq2, hsq3]
  have hsum_prop : (∑ d ∈ n.properDivisors, d) + n = ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  set e : ℕ := ArithmeticFunction.sigma 1 n - 2 * n
  have he_pos : 0 < e := by
    have hab : n < ∑ d ∈ n.properDivisors, d := hn_weird.1
    omega
  have hL1_31 : 31 ≤ 113490614 * (q1_val + 1) :=
    le_trans (by decide : 31 ≤ 113490614) (Nat.le_mul_of_pos_right 113490614 (by omega))
  have hq2_le31 : 31 * q2 + 31 ≤ 113490614 * (q1_val + 1) := by
    calc
      31 * q2 + 31 ≤ 31 * 1043934092 := by omega
      _ ≤ 113490614 * (2903 + 1) := by decide
      _ ≤ 113490614 * (q1_val + 1) := Nat.mul_le_mul_left 113490614 (by omega)
  have hL2_31 : 31 ≤ 113490614 * (q1_val + 1) * (q2 + 1) :=
    hL1_31.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hq3_le31 : 31 * q3 + 31 ≤ 113490614 * (q1_val + 1) * (q2 + 1) := by
    calc
      31 * q3 + 31 ≤ 31 * 1043934092 := by omega
      _ ≤ 113490614 * (2903 + 1) * (2905 + 1) := by decide
      _ ≤ 113490614 * (q1_val + 1) * (q2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 113490614 (by omega)) (by omega)
  obtain ⟨S1, hS1_sub, hS1⟩ := lift_step (M := D0) (by decide) d0_covers
    (fun _ hx => Nat.mem_properDivisors.mp hx) (by omega) (by omega) hq1_cop_D0 hq1_prime'
  obtain ⟨S2, hS2_sub, hS2⟩ := lift_step hL1_31 hS1 hS1_sub
    (by omega) hq2_le31 hcop_D0q1_q2 hq2_prime
  obtain ⟨S3, hS3_sub_raw, hS3⟩ := lift_step hL2_31 hS2 hS2_sub
    (by omega) hq3_le31 hcop_D0q1q2_q3 hq3_prime
  have hS3_sub : S3 ⊆ n.properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors, hn_val]
    exact hS3_sub_raw x hx
  have he_le : e ≤ 113490614 * (q1_val + 1) * (q2 + 1) * (q3 + 1) := by
    set P : ℕ := (q1_val + 1) * (q2 + 1) * (q3 + 1)
    set Q : ℕ := q1_val * q2 * q3
    have hsigP : ArithmeticFunction.sigma 1 n = 227082240 * P := by rw [hsigma]; dsimp [P]; ring
    have hnQ : n = 113591595 * Q := by rw [hn_val, hD0_val]; dsimp [Q]; ring
    have h1 : 2903 * (q1_val + 1) ≤ 2904 * q1_val := by omega
    have h2 : 2905 * (q2 + 1) ≤ 2906 * q2 := by omega
    have h3 : 2907 * (q3 + 1) ≤ 2908 * q3 := by omega
    have hmul3 : (2903 * 2905 * 2907) * P ≤ (2904 * 2906 * 2908) * Q := by
      dsimp [P, Q]
      calc
        (2903 * 2905 * 2907) * ((q1_val + 1) * (q2 + 1) * (q3 + 1))
            = (2903 * (q1_val + 1)) * (2905 * (q2 + 1)) * (2907 * (q3 + 1)) := by ring
        _ ≤ (2904 * q1_val) * (2906 * q2) * (2908 * q3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = (2904 * 2906 * 2908) * (q1_val * q2 * q3) := by ring
    have hc : (2904 * 2906 * 2908) * 113591626 ≤ (2903 * 2905 * 2907) * 227183190 := by decide
    have hprod : (2903 * 2905 * 2907) * (113591626 * P) ≤
        (2903 * 2905 * 2907) * (227183190 * Q) := by
      calc
        (2903 * 2905 * 2907) * (113591626 * P)
            = 113591626 * ((2903 * 2905 * 2907) * P) := by ring
        _ ≤ 113591626 * ((2904 * 2906 * 2908) * Q) := Nat.mul_le_mul_left _ hmul3
        _ = ((2904 * 2906 * 2908) * 113591626) * Q := by ring
        _ ≤ ((2903 * 2905 * 2907) * 227183190) * Q := Nat.mul_le_mul_right _ hc
        _ = (2903 * 2905 * 2907) * (227183190 * Q) := by ring
    have hkey : 113591626 * P ≤ 227183190 * Q :=
      Nat.le_of_mul_le_mul_left hprod (by decide)
    have htarget : 113490614 * (q1_val + 1) * (q2 + 1) * (q3 + 1) = 113490614 * P := by
      dsimp [P]; ring
    rw [htarget]
    dsimp [e]
    omega
  have he_lt : e < 31 := by
    by_contra hge31
    obtain ⟨B, hBS3, hBsum⟩ := hS3 e (by omega) he_le
    have hBn : B ⊆ n.properDivisors := Finset.Subset.trans hBS3 hS3_sub
    have hsum_diff : ∑ x ∈ n.properDivisors \ B, x = n := by
      have hpart := Finset.sum_sdiff hBn (f := id)
      dsimp only [id_eq] at hpart
      have h2n_le : 2 * n ≤ ArithmeticFunction.sigma 1 n := by omega
      omega
    exact hn_weird.2 ⟨hn_pos, n.properDivisors \ B, Finset.sdiff_subset, hsum_diff⟩
  have he_dvd30 : 30 ∣ e := by
    have hsig30 : 30 ∣ ArithmeticFunction.sigma 1 n := by
      rw [hsigma]
      have : (227082240 : ℕ) = 30 * 7569408 := by decide
      rw [this, mul_assoc, mul_assoc, mul_assoc]
      exact dvd_mul_right 30 _
    have h2n30 : 30 ∣ 2 * n := by
      rw [hn_val]
      have : D0 = 15 * 7572773 := by decide
      rw [this]
      exact ⟨7572773 * q1_val * q2 * q3, by ring⟩
    exact Nat.dvd_sub hsig30 h2n30
  have he_eq30 : e = 30 := by
    obtain ⟨k, hk⟩ := he_dvd30
    omega
  refine ⟨q2, q3, hq2_ge, by omega, ?_⟩
  have hsig_nat : ArithmeticFunction.sigma 1 n = 2 * n + 30 := by omega
  have hsig : (ArithmeticFunction.sigma 1 n : ℤ) = 2 * (n : ℤ) + 30 := by exact_mod_cast hsig_nat
  rw [hsigma, hn_val] at hsig
  have hD0z : (D0 : ℤ) = 113591595 := rfl
  push_cast at hsig
  rw [hD0z] at hsig
  linarith

private lemma dioph_elim (q1 q2 q3 A C rhs : ℕ) (divs : List ℕ)
    (hq2_pos : 0 < q2) (hq23 : q2 < q3)
    (hA_pos : 0 < A) (hA : A = 7569408 * (q1 + 1))
    (hC_pos : 0 < C) (hC : C = 7572773 * q1 - A) (hAC : A ≤ 7572773 * q1)
    (hrhs_eq : rhs = A ^ 2 + C * (A - 1))
    (heq : 7569408 * ((q1 : ℤ) + 1) * ((q2 : ℤ) + 1) * ((q3 : ℤ) + 1) -
      7572773 * (q1 : ℤ) * q2 * q3 = 1)
    (hmem : ∀ d, d ∣ rhs → d ∈ divs)
    (hno : divs.all (fun d => decide ((d + A) % C ≠ 0)) = true) : False := by
  set x : ℤ := (C : ℤ) * q2 - A
  set y : ℤ := (C : ℤ) * q3 - A
  have hxy : x * y = (rhs : ℤ) := by
    have hCz : (C : ℤ) = 7572773 * (q1 : ℤ) - (A : ℤ) := by
      zify [hAC] at hC
      exact hC
    have hAz : (A : ℤ) = 7569408 * ((q1 : ℤ) + 1) := by exact_mod_cast hA
    have hrhs_z : (rhs : ℤ) = (A : ℤ) ^ 2 + (C : ℤ) * ((A : ℤ) - 1) := by
      zify [hA_pos] at hrhs_eq
      exact hrhs_eq
    dsimp [x, y]
    rw [hrhs_z, hCz, hAz]
    linear_combination -(7572773 * (q1 : ℤ) - 7569408 * ((q1 : ℤ) + 1)) * heq
  have hx_lt_y : x < y := by
    have hCz_pos : (0 : ℤ) < C := by exact_mod_cast hC_pos
    have hq_lt : (q2 : ℤ) < q3 := by exact_mod_cast hq23
    dsimp [x, y]
    nlinarith
  have hrhs_gt : (A : ℤ) ^ 2 < rhs := by
    have hrhs_z : (rhs : ℤ) = (A : ℤ) ^ 2 + (C : ℤ) * ((A : ℤ) - 1) := by
      zify [hA_pos] at hrhs_eq
      exact hrhs_eq
    have hCz_pos : (0 : ℤ) < C := by exact_mod_cast hC_pos
    have hAz_ge : (2 : ℤ) ≤ A := by
      have : 2 ≤ A := by omega
      exact_mod_cast this
    nlinarith
  have hx_pos : 0 < x := by
    by_contra hx_le
    have hx_le' : x ≤ 0 := by omega
    by_cases hy_nonneg : 0 ≤ y
    · have : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_le' hy_nonneg
      linarith [sq_nonneg (A : ℤ)]
    · have hy_neg : y < 0 := Int.lt_of_not_ge hy_nonneg
      have hnx_lt : -x < A := by
        have hCz_pos : (0 : ℤ) < C := by exact_mod_cast hC_pos
        have hq2_z : (0 : ℤ) < q2 := by exact_mod_cast hq2_pos
        dsimp [x]
        nlinarith
      have hny_lt : -y < -x := by linarith
      have hmul_lt : (-x) * (-y) < (A : ℤ) ^ 2 := by nlinarith
      have hmul_eq : x * y = (-x) * (-y) := by ring
      linarith
  have hAx : A ≤ C * q2 := by
    have : (A : ℤ) ≤ (C : ℤ) * q2 := by dsimp [x] at hx_pos; omega
    exact_mod_cast this
  have hAy : A ≤ C * q3 := by
    have : (A : ℤ) ≤ (C : ℤ) * q3 := by
      have := lt_trans hx_pos hx_lt_y
      dsimp [y] at this
      omega
    exact_mod_cast this
  set d : ℕ := C * q2 - A
  set d' : ℕ := C * q3 - A
  have hmul : d * d' = rhs := by
    dsimp [d, d']
    zify [hAx, hAy]
    exact hxy
  have hmem_d := hmem d ⟨d', hmul.symm⟩
  have hne0 := of_decide_eq_true (List.all_eq_true.mp hno d hmem_d)
  have heq0 : d + A = C * q2 := by omega
  rw [heq0] at hne0
  exact hne0 (Nat.mul_mod_right C q2)

end Erdos470Step2903

open Erdos470Step2903 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys ⟨hslots, hfold, hlen⟩ _ m hn_lt hn_weird _
    obtain ⟨q2, q3, hq2_ge, hq23, heq⟩ :=
      e30_of_closes_case 2903 (by decide) (by decide) xs ys hslots hfold hlen hn_lt hn_weird
    refine dioph_elim 2903 q2 q3 21981560832 2199187 483237358173735776621
      [1, 1057564811, 456934036711, 1057564811 * 456934036711]
      (by omega) hq23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq
      (fun d hd => dvd_two_primes prime_1057564811 prime_456934036711 hd) (by decide)
  · intro xs ys ⟨hslots, hfold, hlen⟩ _ m hn_lt hn_weird _
    obtain ⟨q2, q3, hq2_ge, hq23, heq⟩ :=
      e30_of_closes_case 2927 (by decide) (by decide) xs ys hslots hfold hlen hn_lt hn_weird
    refine dioph_elim 2927 q2 q3 22163226624 2279947 491259145368831866357
      [1, 10039, 45243587, 10039 * 45243587, 1081591249, 10039 * 1081591249,
       45243587 * 1081591249, 10039 * 45243587 * 1081591249]
      (by omega) hq23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq
      (fun d hd => dvd_three_primes prime_10039 prime_45243587 prime_1081591249 hd) (by decide)
  · intro xs ys ⟨hslots, hfold, hlen⟩ _ m hn_lt hn_weird _
    obtain ⟨q2, q3, hq2_ge, hq23, heq⟩ :=
      e30_of_closes_case 2953 (by decide) (by decide) xs ys hslots hfold hlen hn_lt hn_weird
    refine dioph_elim 2953 q2 q3 22360031232 2367437 500023932661272862771
      [1, 59, 21017, 59 * 21017, 403244131394257, 59 * 403244131394257,
       21017 * 403244131394257, 59 * 21017 * 403244131394257]
      (by omega) hq23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq
      (fun d hd => dvd_three_primes (by norm_num) prime_21017 prime_403244131394257 hd) (by decide)

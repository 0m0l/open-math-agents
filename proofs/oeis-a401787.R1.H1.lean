import OMAReductions.R_oeis_a401787_R1
import Mathlib

-- Step oeis-a401787.R1.H1: hypothesis H1 of reduction oeis-a401787.R1
-- Credit: @58trgrgy2s-oss
-- For 5 ≤ n ≤ 200, p = A007530(n) lies in [821, 1168241] (first 200 quadruplets certified by trial division,
-- first 5 pinned by small-factor certificates); a 14-term chain of quadruplets with ratio < 2 plus p ≡ 11 (mod 30) gives q.

namespace OMA.P_oeis_a401787_R1_H1

open OMA.S_oeis_a401787

def pw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt n (d * d) ||
      (!(Nat.beq (n % d) 0) && !(Nat.beq (n % (d + 2)) 0) && pw n f (d + 6))

theorem pw_sound (n : ℕ) : ∀ (f d : ℕ), d % 6 = 5 → pw n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → (e % 6 = 1 ∨ e % 6 = 5) → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [pw] at h
  | succ f ih =>
    intro d hd h e hde hen he6
    simp only [pw, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.beq_eq, ne_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · have hc : e = d ∨ e = d + 2 ∨ d + 6 ≤ e := by omega
      rcases hc with rfl | rfl | hc
      · exact h1
      · exact h2
      · exact ih (d + 6) (by omega) h3 e hc hen he6

def pt (n : ℕ) : Bool :=
  Nat.ble 5 n && !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && pw n 400 5

theorem pt_sound (n : ℕ) (h : pt n = true) : n.Prime := by
  simp only [pt, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, Nat.beq_eq,
    ne_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hw⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm5 : 5 ≤ n.minFac := by
    have := hmp.two_le
    rcases (show n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ 5 ≤ n.minFac by omega) with
      h | h | h | h
    · exact absurd h hm2
    · exact absurd h hm3
    · exfalso; rw [h] at hmp; norm_num at hmp
    · exact h
  have h6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by
    have a2 : ¬ 2 ∣ n.minFac := fun hd =>
      hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd).symm
    have a3 : ¬ 3 ∣ n.minFac := fun hd =>
      hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd).symm
    omega
  exact pw_sound n 400 5 rfl hw n.minFac hm5 (by nlinarith) h6
    (Nat.mod_eq_zero_of_dvd hdvd)

def qB (q : ℕ) : Bool := pt q && pt (q + 2) && pt (q + 6) && pt (q + 8)

theorem qB_sound (q : ℕ) (h : qB q = true) : IsPrimeQuadruplet q := by
  simp only [qB, Bool.and_eq_true] at h
  exact ⟨pt_sound _ h.1.1.1, pt_sound _ h.1.1.2, pt_sound _ h.1.2, pt_sound _ h.2⟩

/-- small-factor certificate of non-primality -/
def hasSmall (x : ℕ) : Bool := Nat.blt x 2 || (List.range' 2 29).any (fun d => Nat.beq (x % d) 0 && Nat.blt d x)

theorem hasSmall_sound (x : ℕ) (h : hasSmall x = true) : ¬ x.Prime := by
  simp only [hasSmall, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true,
    Nat.beq_eq, List.mem_range'_1] at h
  rcases h with h | ⟨d, ⟨hd1, hd2⟩, hm, hdx⟩
  · intro hp; have := hp.two_le; omega
  · intro hp
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hm
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

theorem aux30 (r : ℕ) (hr : r < 30) (a1 : r % 2 ≠ 0) (a2 : r % 3 ≠ 0) (a3 : (r + 2) % 3 ≠ 0)
    (a4 : r % 5 ≠ 0) (a5 : (r + 2) % 5 ≠ 0) (a6 : (r + 6) % 5 ≠ 0) (a7 : (r + 8) % 5 ≠ 0) :
    r = 11 := by
  interval_cases r <;> simp_all

theorem mod30 (q : ℕ) (hq : IsPrimeQuadruplet q) (h5 : 5 < q) : q % 30 = 11 := by
  obtain ⟨h0, h2, h6, h8⟩ := hq
  have c2 : (q) % 2 ≠ 0 := fun hm => by
    rcases h0.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c3a : (q) % 3 ≠ 0 := fun hm => by
    rcases h0.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c3b : (q + 2) % 3 ≠ 0 := fun hm => by
    rcases h2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c5a : (q) % 5 ≠ 0 := fun hm => by
    rcases h0.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c5b : (q + 2) % 5 ≠ 0 := fun hm => by
    rcases h2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c5c : (q + 6) % 5 ≠ 0 := fun hm => by
    rcases h6.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have c5d : (q + 8) % 5 ≠ 0 := fun hm => by
    rcases h8.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  have k2 : q % 30 % 2 = q % 2 := Nat.mod_mod_of_dvd q (by norm_num)
  have k3 : q % 30 % 3 = q % 3 := Nat.mod_mod_of_dvd q (by norm_num)
  have k5 : q % 30 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by norm_num)
  have k3b : (q % 30 + 2) % 3 = (q + 2) % 3 := by omega
  have k5b : (q % 30 + 2) % 5 = (q + 2) % 5 := by omega
  have k5c : (q % 30 + 6) % 5 = (q + 6) % 5 := by omega
  have k5d : (q % 30 + 8) % 5 = (q + 8) % 5 := by omega
  exact aux30 (q % 30) (Nat.mod_lt q (by norm_num)) (k2 ▸ c2) (k3 ▸ c3a) (k3b ▸ c3b) (k5 ▸ c5a)
    (k5b ▸ c5b) (k5c ▸ c5c) (k5d ▸ c5d)

def L : List ℕ := [5,11,101,191,821,1481,1871,2081,3251,3461,5651,9431,13001,15641,15731,16061,18041,18911,19421,21011,22271,25301,31721,34841,43781,51341,55331,62981,67211,69491,72221,77261,79691,81041,82721,88811,97841,99131,101111,109841,116531,119291,122201,135461,144161,157271,165701,166841,171161,187631,194861,195731,201491,201821,217361,225341,240041,243701,247601,247991,257861,260411,266681,268811,276041,284741,285281,294311,295871,299471,300491,301991,326141,334421,340931,346391,347981,354251,358901,361211,375251,388691,389561,392261,394811,397541,397751,402131,402761,412031,419051,420851,427241,442571,444341,452531,463451,465161,467471,470081,477011,490571,495611,500231,510611,518801,536441,536771,539501,549161,559211,563411,570041,572651,585911,594821,597671,607301,622241,626621,632081,632321,633461,633791,654161,657491,661091,663581,664661,666431,680291,681251,691721,705161,715151,734471,736361,739391,768191,773021,795791,803441,814061,822161,823721,829721,833711,837071,845981,854921,855731,857951,875261,876011,881471,889871,907391,930071,938051,946661,954971,958541,959471,976301,978071,983441,1002341,1003361,1006301,1006331,1008851,1015361,1022381,1022501,1023941,1027751,1043591,1063961,1065011,1068251,1068701,1091261,1093061,1093991,1100831,1117601,1117811,1118861,1120541,1121831,1122131,1126661,1137881,1146791,1155611,1156031,1157831,1163711,1167701,1168241]

def W : List ℕ := [821,1481,2081,3461,5651,9431,18041,34841,69491,135461,268811,536771,1068701,2020721]

theorem L_all : L.all qB = true := by decide +kernel

theorem L_nodup : L.Nodup := by decide +kernel

theorem L_len : L.length = 200 := by decide +kernel

theorem L_le : L.all (fun x => Nat.ble x 1168241) = true := by decide +kernel

def okW : List ℕ → Bool
  | a :: b :: rest => Nat.blt a b && Nat.blt b (2 * a + 16) && qB b && okW (b :: rest)
  | _ => true

theorem W_ok : okW W = true := by decide +kernel

/-- chain covering: for a quadruplet p in [head, last) there is a witness. -/
theorem chain_cover : ∀ (a : ℕ) (rest : List ℕ), okW (a :: rest) = true →
    ∀ p, IsPrimeQuadruplet p → 5 < p → a ≤ p → p < (a :: rest).getLast (by simp) →
    ∃ q, p + 8 < q ∧ q < 2 * (p + 8) ∧ IsPrimeQuadruplet q := by
  intro a rest
  induction rest generalizing a with
  | nil => intro _ p _ _ h1 h2; simp at h2; omega
  | cons b rest ih =>
    intro hok p hp h5 hap hlast
    simp only [okW, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨hab, hb2⟩, hqb⟩, hrest⟩ := hok
    by_cases hpb : p < b
    · have hb := qB_sound b hqb
      have m1 := mod30 p hp h5
      have m2 := mod30 b hb (by omega)
      exact ⟨b, by omega, by omega, hb⟩
    · exact ih b hrest p hp h5 (by omega) (by simpa using hlast)

theorem cover (p : ℕ) (hp : IsPrimeQuadruplet p) (h1 : 821 ≤ p) (h2 : p ≤ 1168241) :
    ∃ q, p + 8 < q ∧ q < 2 * (p + 8) ∧ IsPrimeQuadruplet q := by
  have hW : W = 821 :: W.tail := rfl
  have := chain_cover 821 W.tail (by rw [← hW]; exact W_ok) p hp (by omega) h1
    (by have : (821 :: W.tail).getLast (by simp) = 2020721 := rfl
        rw [this]; omega)
  exact this

def smallCert (m : ℕ) : Bool :=
  [5, 11, 101, 191, 821].contains m || hasSmall m || hasSmall (m + 2) || hasSmall (m + 6) || hasSmall (m + 8)

theorem small_all : (List.range 822).all smallCert = true := by decide +kernel

theorem small_iff (m : ℕ) (hm : m < 822) :
    IsPrimeQuadruplet m ↔ m ∈ [5, 11, 101, 191, 821] := by
  constructor
  · intro hq
    have := List.all_eq_true.mp small_all m (List.mem_range.mpr hm)
    simp only [smallCert, Bool.or_eq_true] at this
    rcases this with (((h | h) | h) | h) | h
    · simpa using h
    · exact absurd hq.1 (hasSmall_sound _ h)
    · exact absurd hq.2.1 (hasSmall_sound _ h)
    · exact absurd hq.2.2.1 (hasSmall_sound _ h)
    · exact absurd hq.2.2.2 (hasSmall_sound _ h)
  · intro h
    apply qB_sound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.P_oeis_a401787_R1_H1
namespace OMA.P_oeis_a401787_R1_H1
theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h


open OMA.S_oeis_a401787

theorem main : OMA.R_oeis_a401787_R1.H1 := by
  classical
  intro n h5 h200
  have hcnt : 200 ≤ Nat.count IsPrimeQuadruplet 1168242 := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : L.toFinset ⊆ (Finset.range 1168242).filter IsPrimeQuadruplet := by
      intro x hx
      rw [List.mem_toFinset] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, qB_sound x (List.all_eq_true.mp L_all x hx)⟩
      have := List.all_eq_true.mp L_le x hx
      simp at this; omega
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup L_nodup, L_len] at this
    exact this
  have hcard : ∀ k < 200, ∀ hf : (Set.ofPred IsPrimeQuadruplet).Finite, k < hf.toFinset.card := by
    intro k hk hf
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk hcnt) (Nat.count_le_card hf _)
  set x := Nat.nth IsPrimeQuadruplet (n - 1) with hx
  have hxP : IsPrimeQuadruplet x := Nat.nth_mem _ (hcard _ (by omega))
  have hxB : x < 1168242 := Nat.nth_lt_of_lt_count (by omega)
  have h4 : Nat.nth IsPrimeQuadruplet 4 = 821 := by
    have := nth_of_list IsPrimeQuadruplet [5, 11, 101, 191, 821] 822 (by decide) (by decide)
      small_iff 4 (by decide)
    simpa using this
  have hx821 : 821 ≤ x := by
    rw [← h4]; exact Nat.nth_le_nth' (by omega) (hcard _ (by omega))
  obtain ⟨q, hq1, hq2, hq3⟩ := cover x hxP hx821 (by omega)
  unfold a A007530
  rw [← hx]
  have hfin : {q : ℕ | x + 8 < q ∧ q < 2 * (x + 8) ∧ IsPrimeQuadruplet q}.Finite :=
    (Set.finite_Iio (2 * (x + 8))).subset (fun y hy => hy.2.1)
  have := (Set.ncard_pos hfin).mpr ⟨q, hq1, hq2, hq3⟩
  omega

end OMA.P_oeis_a401787_R1_H1

theorem OMA.solution : OMA.R_oeis_a401787_R1.H1 := OMA.P_oeis_a401787_R1_H1.main

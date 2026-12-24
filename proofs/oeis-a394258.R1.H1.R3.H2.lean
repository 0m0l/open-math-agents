import OMAReductions.R_oeis_a394258_R1_H1_R3

namespace PrimeCompleteInitial
open OMA.S_oeis_a394258

def testPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
def partialWheel (p : ℕ) : ℕ := if p ≤ 3 then 2 else if p ≤ 5 then 6 else if p ≤ 7 then 30 else 210
def supportsSmall (m : ℕ) : Bool :=
  testPrimes.all fun p => m % p != 0 || m % partialWheel p == 0

lemma list_prime {p : ℕ} (h : p ∈ testPrimes) : p.Prime := by
  exact List.all_eq_true.mp (show testPrimes.all (fun n => decide n.Prime) from by decide +kernel)
    p h |> of_decide_eq_true

lemma wheel_support {m : ℕ} (hc : PrimeComplete m) : supportsSmall m := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases hd : p ∣ m
  · have prime := list_prime hp
    have h2 := hc.2 p 2 prime Nat.prime_two prime.two_le hd
    have hlim (q : ℕ) (pr : q.Prime) (hl : q ≤ p) := hc.2 p q prime pr hl hd
    have hw : partialWheel p ∣ m := by
      unfold partialWheel
      split
      · exact h2
      · have h3 := hlim 3 Nat.prime_three (by omega)
        have h6 : 6 ∣ m := Nat.lcm_dvd h2 h3
        split
        · exact h6
        · have h5 := hlim 5 (by decide) (by omega)
          have h30 : 30 ∣ m := Nat.lcm_dvd h6 h5
          split
          · exact h30
          · exact Nat.lcm_dvd h30 (hlim 7 (by decide) (by omega))
    simp [Nat.mod_eq_zero_of_dvd hw]
  · simp [show m%p≠0 from fun hz => hd (Nat.dvd_of_mod_eq_zero hz)]

def valueList : List ℕ := [4, 6, 8, 12, 16, 18, 24, 30, 32, 36, 48, 54, 60, 64, 72, 90, 96, 108, 120, 128, 144, 150, 162, 180, 192, 210, 216]
def covers : Array ℕ := #[131072,131072,196608,328704,327680,460288,458752,722944,720896,720896,720896,855040,851968,1118208,1118208,1118208,1114112,1249792,1245184,1507328,1507328,1507328,1507328,1906688,1900544,1900544,1900544,1900544,1900544,2039296,2031616,2433060,2434048,2434048,2434048,2434048,2424832,2686976,2686976,2686976,2686976,2818048,2818048,3080192,3080192,3080192,3080192,3485696,3473408,3473408,3473408,3473408,3473408,3880448,3866624,3866624,3866624,3866624,3866624,4013056,3997696,4407296,4407296,4407296,4390912,4390912,4390912,4653056,4653056,4653056,4653056,4802560,4784128,5177344,5177344,5177344,5177344,5177344,5177344,5439488,5439488,5439488,5439488,5832704,5832704,5832704,5832704,5832704,5832704,6380128,6381568,6381568,6381568,6381568,6381568,6381568,6356992,6619136,6619136,6619136,6619136,6750208,6750208,7012352,7012352,7012352,7012352,7171072,7143424,7405568,7405568,7405568,7405568,8353792,8353792,8353792,8353792,8353792,8353792,8353792,8323072,8323072,8323072,8323072,8323072,8323072,8323072,8617984,8585216,8585216,8585216,8978432,8978432,8978432,8978432,8978432,8978432,9109504,9109504,9801728,9801728,9801728,9801728,9801728,9764864,9764864,9764864,9764864,9764864,9934336,9895936,10289152,10289152,10289152,10289152,10289152,10289152,10723840,10723840,10723840,10723840,10723840,10682368,10944512,10944512,10944512,10944512,11337728,11337728,11337728,11337728,11337728,11337728,11730944,11730944,11730944,11730944,11730944,11730944,11908096,11862016,12517376,12517376,12517376,12517376,12517376,12517376,12517376,12517376,12517376,12517376,12697600,12648448,12910592,12910592,12910592,12910592,13041664,13041664,13881856,13881856,13881856,13881856,13881856,13881856,13881856,13881856,13881856,13881856,13881856,13828096,14669824,14669824,14669824,14669824,14669824]
def upperPrime (q : ℕ) := covers.getD q 0 / 65536
def firstValue (q : ℕ) := covers.getD q 0 / 256 % 256
def secondValue (q : ℕ) := covers.getD q 0 % 256
def coverOK (q : ℕ) : Bool :=
  testPrimes.contains (upperPrime q) && q < upperPrime q &&
    valueList.all (fun m => m ≤ q || upperPrime q < m || m == firstValue q || m == secondValue q)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
lemma small_fibers {q : ℕ} (hb : q < 216) : (fiber q).ncard ≤ 2 := by
  have listed : ∀ i : Fin 224, 2 < i.val → supportsSmall i.val → i.val ∈ valueList := by decide +kernel
  have cards : ∀ i : Fin 216, coverOK i.val := by decide +kernel
  have H : coverOK q := cards ⟨q,hb⟩
  simp only [coverOK,Bool.and_eq_true, List.contains_iff_mem,decide_eq_true_eq] at H
  obtain ⟨⟨hmem,hr⟩, hall⟩ := H
  have sub : fiber q ⊆ ({firstValue q,secondValue q} : Set ℕ) := by
    intro m hm
    have hset : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun _ h => h.2.le⟩
    have hn : ({p : ℕ | p.Prime ∧ p < m} : Set ℕ).Nonempty := ⟨2,Nat.prime_two,hm.1⟩
    have low : prevPrime m < m := (Nat.sSup_mem hn hset).2
    rw [hm.2.2] at low
    have prev {p : ℕ} (hp : p.Prime) (hl : p < m) : p ≤ q := by
      have H : p ≤ prevPrime m := le_csSup hset (show p.Prime ∧ p < m from ⟨hp,hl⟩)
      simpa [hm.2.2] using H
    have upper : m ≤ 223 := by
      by_contra! hh
      have := prev (p:=223) (by decide) hh
      omega
    have hmq : m ≤ upperPrime q := by
      by_contra! hh
      have := prev (list_prime hmem) hh
      omega
    have hw := List.all_eq_true.mp hall m (listed ⟨m,by omega⟩ hm.1 (wheel_support hm.2.1))
    simp [show ¬m ≤ q by omega,not_lt.mpr hmq] at hw
    simpa using hw
  have h := Set.ncard_le_ncard sub ((Set.finite_singleton (secondValue q)).insert _)
  have h1 := Set.ncard_insert_le (firstValue q) ({secondValue q} : Set ℕ)
  simp at h1
  omega


end PrimeCompleteInitial

theorem OMA.solution : OMA.R_oeis_a394258_R1_H1_R3.H2 := by
  intro q hq
  exact PrimeCompleteInitial.small_fibers hq

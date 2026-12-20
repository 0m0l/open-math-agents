import OMAReductions.R_oeis_a235644_R1
import Mathlib

namespace OeisA235644R1H1
private def maskS1 : ℕ := 585619824295159980
private def primS1 : ℕ := 1922760350154212639070

private def isPrimeS1 (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskS1 n else (Nat.gcd n primS1 == 1)

private lemma isPrimeS1_le : (List.range 60).all (fun n => isPrimeS1 n == decide n.Prime) = true := by
  decide +kernel

private lemma primS1_eq : primS1 = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primS1_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primS1 := by
  rw [primS1_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrimeS1_iff (n : ℕ) (hn : n ≤ 3720) : isPrimeS1 n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrimeS1_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrimeS1, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primS1 := primS1_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primS1 := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primS1_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def maskB : ℕ := 1490431712213613602286458914982468629518334495209903892596503639458668746265853483785218096954470878346218049274552643904795080256170689846032483063466740758180600273727016178741439482498063264207960588349804105919529700858857523445936849849475620180399254816717718671622116595927592361366237843488932332347135491312783287359333874187998882450312335064945487450219819478641691788036650401800018608653964315635151200568274751272157649870453217934490997835383498695687105538056528555444278096007239348913628237913352359435728206368827493599540767779184175804093016103550037834314746702075741794968910688765012769277351391480404661756373164
private def primB : ℕ := 30569158714033808031066724874601280499333614993369350654781329841906460422780335682307773594838043271751274273777204287056285678366059227999826622749313024448992264097023211241995024457656709614515242054783726515707416913882681379217130575225994042136585315202096668977478038031746556267547047253273556433966872801973664342450360478778858777790070825856683547853065575585082404657324902509607201968988789277625567193285810544837167904649306954360695771422528944100663726619104818552701809747590803317186673015079132930130588299760447322191880146675014663027516234867242726585567863535504070171518043609824591081925311246671340067270961920665204781721143927169090440543515396834559214155015653257497999295477253498374304407213743540640127516874126669104946388693208128630073319767030589079959798533027401779581999978342596834975718370088698836868979631452531431893663654353252466803908478888523170

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 2113 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma maskB_ok : (List.range 2114).all (fun n => Nat.testBit maskB n == isPrimeS1 n) = true := by
  decide +kernel

private lemma primB_ok : (List.range 2114).all (fun p => !isPrimeS1 p || decide (primB % p = 0)) = true := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 2113) : p ∣ primB := by
  have h := List.all_eq_true.mp primB_ok p (List.mem_range.mpr (by omega))
  have hps : isPrimeS1 p = true := (isPrimeS1_iff p (by omega)).mpr hp
  simp only [hps, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma isPrime_small_prime (n : ℕ) (hn : n ≤ 4532640) (h : isPrime_small n = true) : n.Prime := by
  by_cases hle : n ≤ 2113
  · simp only [isPrime_small, hle, ↓reduceIte] at h
    have hm := List.all_eq_true.mp maskB_ok n (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hm
    rw [h] at hm
    exact (isPrimeS1_iff n (by omega)).mp hm.symm
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq] at h
    by_contra hnp
    set m := n.minFac
    have hm : m.Prime := Nat.minFac_prime (by omega)
    have hmdvd : m ∣ n := Nat.minFac_dvd n
    have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : m < 2129 := by nlinarith
    have hmle : m ≤ 2113 := by
      have hne2114 : m ≠ 2114 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2115 : m ≠ 2115 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2116 : m ≠ 2116 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2117 : m ≠ 2117 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2118 : m ≠ 2118 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2119 : m ≠ 2119 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2120 : m ≠ 2120 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2121 : m ≠ 2121 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2122 : m ≠ 2122 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2123 : m ≠ 2123 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2124 : m ≠ 2124 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2125 : m ≠ 2125 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2126 : m ≠ 2126 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2127 : m ≠ 2127 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne2128 : m ≠ 2128 := fun h => absurd (h ▸ hm) (by norm_num)
      omega
    have hmprim : m ∣ primB := primB_dvd_of_prime m hm hmle
    have hd1 : m ∣ 1 := by rw [← h]; exact Nat.dvd_gcd hmdvd hmprim
    exact hm.not_dvd_one hd1


private def pArr : Array ℕ := #[0, 5, 11, 11, 5, 17, 5, 59, 59, 5, 11, 149, 41, 41, 59, 29, 59, 101, 179, 137, 71, 59, 281, 59, 227, 179, 5, 881, 29, 269, 11, 5, 179, 59, 59, 11, 269, 269, 59, 137, 137, 857, 29, 101, 5, 107, 1619, 419, 59, 809, 227, 137, 191, 11, 197, 29, 179, 29, 461, 1277, 17, 29, 41, 29, 857, 59, 269, 311, 11, 29, 197, 59, 29, 1481, 5, 41, 1289, 59, 41, 269, 179, 107, 11, 269, 149, 419, 179, 521, 191, 419, 41, 197, 269, 101, 1277, 59, 179, 41, 431, 659, 101, 107, 1451, 71, 5, 11, 419, 419, 1019, 569, 239, 59, 11, 71, 5, 11, 149, 269, 659, 617, 41, 17, 11, 311, 179, 59, 59, 281, 599, 59, 821, 1949, 1049, 101, 617, 179, 1019, 1619, 419, 5, 59, 197, 521, 431, 17, 1277, 5, 29, 1289, 227, 17, 5, 71, 239, 149, 59, 659, 521, 149, 137, 1151, 2267, 59, 71, 1229, 17, 179, 659, 11, 17, 179, 179, 59, 11, 5, 17, 197, 419, 269, 1487, 29, 1049, 149, 659, 419, 1487, 107, 59, 461, 107, 29, 59, 11, 431, 137, 101, 599, 311, 179, 1319, 431, 59, 41, 269, 5, 29, 227, 101, 239, 197, 11, 857, 311, 821, 137, 137, 197, 1619, 2141, 1319, 269, 149, 641, 71, 569, 17, 17, 2711, 59, 137, 617, 1019, 101, 179, 1487, 227, 179, 59, 59, 419, 41, 149, 569, 11, 5, 179, 617, 269, 5639, 569, 3167, 659, 101, 41, 1949, 311, 227, 41, 101, 17, 197, 179, 4721, 431, 59, 101, 197, 29, 239, 5, 11, 179, 461, 29, 197, 197, 347, 11, 29, 197, 17, 5, 239, 11, 1319, 11, 419, 59, 3461, 5, 59, 179, 599, 41, 29, 239, 197, 809, 4931, 2969, 311, 197, 311, 71, 107, 179, 5, 59, 29, 2267, 41, 857, 179, 11, 29, 197, 29, 311, 521, 17, 59, 2309, 29, 419, 179, 641, 17, 71, 2729, 107, 881, 617, 101, 11, 137, 281, 17, 521, 311, 857, 347, 59, 281, 29, 197, 197, 347, 101, 1229, 2339, 1031, 617, 881, 11, 137, 179, 17, 29, 311, 1049, 137, 2999, 11, 4721, 347, 101, 179, 311, 1019, 347, 2801, 227, 101, 311, 2237, 149, 137, 71, 179, 29, 11, 17, 821, 431, 239, 101, 1049, 431, 191, 17, 311, 1697, 1049, 311, 5, 521, 857, 881, 101, 29, 197, 347, 149, 149, 617, 71, 239, 281, 11, 5, 59, 659, 71, 311, 197, 1301, 137, 311, 71, 659, 101, 1277, 599, 59, 5, 617, 197, 11, 521, 5, 1031, 569, 3359, 71, 17, 521, 59, 11, 11, 197, 227, 827, 881, 461, 227, 191, 227, 2129, 179, 419, 41, 599, 2111, 41, 269, 29, 269, 29, 179, 5, 641, 197, 239, 59, 5, 179, 269, 881, 29, 269, 101, 659, 191, 599, 419, 227, 419, 521, 3389, 4517, 179, 179, 71, 179, 857, 179, 179, 431, 281, 17, 881, 269, 269, 1229, 149, 311, 1427, 311, 521, 419, 3119]

private lemma okAll : (List.range 501).all (fun n =>
    if n == 0 then true
    else
      let M := 18 * n ^ 2
      let p := pArr[n]!
      decide (p < M) && decide (2 * p + 2 ≤ M) && decide (M ≤ 4532640) &&
      isPrime_small p && isPrime_small (p + 2) &&
      isPrime_small (M - 2 - p) && isPrime_small (M - p)) = true := by
  decide +kernel

end OeisA235644R1H1

theorem OMA.solution : OMA.R_oeis_a235644_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp OeisA235644R1H1.okAll n (List.mem_range.mpr (by omega))
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [hn0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlt, h2p⟩, hMle⟩, hp1⟩, hp2⟩, hq1⟩, hq2⟩
  set p := OeisA235644R1H1.pArr[n]!
  have hM : 6 * (3 * n ^ 2) = 18 * n ^ 2 := by ring
  unfold OMA.S_oeis_a235644.a
  rw [hM]
  have hpos : 0 < ((Finset.range (18 * n ^ 2)).filter (fun x =>
      2 * x + 2 ≤ 18 * n ^ 2 ∧ x.Prime ∧ (x + 2).Prime ∧
      (18 * n ^ 2 - 2 - x).Prime ∧ (18 * n ^ 2 - x).Prime)).card := by
    refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h2p, ?_, ?_, ?_, ?_⟩⟩
    · exact OeisA235644R1H1.isPrime_small_prime p (by omega) hp1
    · exact OeisA235644R1H1.isPrime_small_prime (p + 2) (by omega) hp2
    · exact OeisA235644R1H1.isPrime_small_prime (18 * n ^ 2 - 2 - p) (by omega) hq1
    · exact OeisA235644R1H1.isPrime_small_prime (18 * n ^ 2 - p) (by omega) hq2
  omega

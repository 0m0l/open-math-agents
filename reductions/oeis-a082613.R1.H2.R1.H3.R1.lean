import OMAReductions.R_oeis_a082613_R1_H2_R1

/-!
# A082613: certificates for 121 to 223, then a separate base-five test

Credit: @PengbiaoXuEPFL. The statement is due to @gblacher2 and the
preceding split into exponent bands is due to @AaronChapman.
Source: https://oeis.org/A082613

Sixteen decimal palindromes certify 103 exponents. Each is divisible by
the upper endpoint power of two, yet lies below the lower endpoint power
of five. The search used a lattice of paired decimal digits modulo 2^b.
Lean checks the integers directly. For larger exponents a construction at
the scale 7^n would leave only odd multiples of 5^n below that threshold.
-/
namespace OMA.R_oeis_a082613_R1_H2_R1_H3_R1

open OMA.S_oeis_a082613

private theorem band {n : ℕ} (a b y : ℕ) (lower : a ≤ n) (upper : n ≤ b)
    (good : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧
       y % (2^b) = 0 ∧ y < 5^a) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  obtain ⟨pos,pal,dv,lt⟩ := good
  exact ⟨y,pos,pal,dvd_trans (pow_dvd_pow 2 upper) (Nat.dvd_of_mod_eq_zero dv),
    lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 5) lower)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificates (n : ℕ) (lo : 121 ≤ n) (hi : n ≤ 223) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n := by
  by_cases h127 : n ≤ 127
  · exact band 121 127 48173243356146740583982236520846757272167576127275764802563228938504764165334237184 lo h127 (by decide +kernel)
  by_cases h135 : n ≤ 135
  · exact band 128 135 29507077155576081535964635517334454407433421312433470445443371553646953518067555177070592 (by omega) h135 (by decide +kernel)
  by_cases h142 : n ≤ 142
  · exact band 136 142 69236268206674147366316256353515443671261956207370265916217634451535365261366374147660286263296 (by omega) h142 (by decide +kernel)
  by_cases h150 : n ≤ 150
  · exact band 143 150 821441845226329943029525036142631835316830566356444653665038613538136241630525920349923622548144128 (by omega) h150 (by decide +kernel)
  by_cases h159 : n ≤ 159
  · exact band 151 159 234286541633343321443018342447528171258057551321487373784123155750852171825744243810344123343336145682432 (by omega) h159 (by decide +kernel)
  by_cases h165 : n ≤ 165
  · exact band 160 165 800745759747969616719378111429623717772744514775971535363535179577415447277717326924111873917616969747957547008 (by omega) h165 (by decide +kernel)
  by_cases h174 : n ≤ 174
  · exact band 166 174 4439253119183605046504614972640439353478974368489659434150514349569848634798743539340462794164056405063819113529344 (by omega) h174 (by decide +kernel)
  by_cases h179 : n ≤ 179
  · exact band 175 179 6376749191763417940754934199792435584489455950709534834840284820484384359070595549844855342979914394570497143671919476736 (by omega) h179 (by decide +kernel)
  by_cases h187 : n ≤ 187
  · exact band 180 187 29963659856254553868343528625333522274106503421228486134845556165554843168482212430560147222533352682534386835545265895636992 (by omega) h187 (by decide +kernel)
  by_cases h188 : n ≤ 188
  · exact band 188 188 42666285634382713407767585635376577836615076974748646371777345214641254377717364684747967051663877567353658576770431728343658266624 (by omega) h188 (by decide +kernel)
  by_cases h194 : n ≤ 194
  · exact band 189 194 29104257316927450059237993461491556254935651213765233575292454627772645429257533256731215653945265519416439973295005472961375240192 (by omega) h194 (by decide +kernel)
  by_cases h200 : n ≤ 200
  · exact band 195 200 405711636747538623044706315666114607454824645231524781974039562377272773265930479187425132546428454706411666513607440326835747636117504 (by omega) h200 (by decide +kernel)
  by_cases h206 : n ≤ 206
  · exact band 201 206 2380254563864545547633162315697398774346143435457158019733068573137374737313758603379108517545343416434778937965132613367455454683654520832 (by omega) h206 (by decide +kernel)
  by_cases h212 : n ≤ 212
  · exact band 207 212 67962754574164420060037795180467741983136256765790555570646634255488425752488455243664607555509756765263138914776408159773006002446147545726976 (by omega) h212 (by decide +kernel)
  by_cases h218 : n ≤ 218
  · exact band 213 218 652063728893571363742432096642525737426124352034255789054568652328446440515044644823256865450987552430253421624737525246690234247363175398827360256 (by omega) h218 (by decide +kernel)
  exact band 219 223 671649823367474434054732408363567374095554036556257666557734255612227858265363562858722216552437755666752655630455590473765363804237450434474763328946176 (by omega) hi (by decide +kernel)

private theorem no_trailing_zero {P : ℕ} (pos : 0 < P)
    (pal : IsDecimalPalindrome P) : ¬ 10 ∣ P := by
  intro ht
  have bad : (Nat.digits 10 P).reverse.getLast? = some 0 := by
    rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) pos.ne']
    simp [Nat.mod_eq_zero_of_dvd ht]
  unfold IsDecimalPalindrome at pal
  rw [pal, List.getLast?_eq_getLast_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr pos.ne')] at bad
  exact Nat.getLast_digit_ne_zero 10 pos.ne' (Option.some.inj bad)

/-- A uniform construction, independent of the competing prime or palindrome. -/
def H1 : Prop := ∀ n : ℕ, 224 ≤ n →
  ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ 7^n

/-- Only odd cofactors below (7/5)^n need to be tested in the base-five tail. -/
def H2 : Prop := ∀ n t : ℕ, 224 ≤ n → Odd t → 5^n * t < 7^n →
  IsDecimalPalindrome (5^n * t) →
  ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ 5^n * t

theorem main : H1 → H2 → OMA.R_oeis_a082613_R1_H2_R1.H3 := by
  intro build five n p P hn hp hP _ pal hd
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  by_cases small : n ≤ 223
  · obtain ⟨y,hy,pa,dv,lt⟩ := certificates n hn small
    exact ⟨y,hy,pa,dv,lt.le.trans ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hd))⟩
  have tail : 224 ≤ n := by omega
  by_cases large : 7^n ≤ P
  · obtain ⟨y,hy,pa,dv,le⟩ := build n tail
    exact ⟨y,hy,pa,dv,le.trans large⟩
  have h5 : p = 5 := by
    by_contra ne
    have h7 : 7 ≤ p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    exact large ((Nat.pow_le_pow_left h7 n).trans (Nat.le_of_dvd hP hd))
  subst p
  obtain ⟨t,rfl⟩ := hd
  have odd : Odd t := by
    rcases Nat.even_or_odd t with ht | ht
    · have ht2 : 2 ∣ t := even_iff_two_dvd.mp ht
      have hpow : 5 ∣ 5^n := dvd_pow dvd_rfl (by omega)
      exact (no_trailing_zero hP pal (show 5*2 ∣ 5^n * t from Nat.mul_dvd_mul hpow ht2)).elim
    · exact ht
  exact five n t tail odd (lt_of_not_ge large) pal

end OMA.R_oeis_a082613_R1_H2_R1_H3_R1

import OMAReductions.R_oeis_a243160_R1

open OMA.S_oeis_a243160

namespace OMA.A243160H1

theorem list_dvd (m : ℕ) : ∀ L : List ℕ, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ m) → L.prod ∣ m
  | [], _, _, _ => by simp
  | q :: t, hn, hp, hd => by
    rw [List.nodup_cons] at hn
    rw [List.prod_cons]
    have ht := list_dvd m t hn.2 (fun r hr => hp r (by simp [hr])) (fun r hr => hd r (by simp [hr]))
    have hq : q.Prime := hp q (by simp)
    have hcop : Nat.Coprime q t.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro r hr
      exact (Nat.coprime_primes hq (hp r (by simp [hr]))).mpr (fun h => hn.1 (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (by simp)) ht

theorem pock (N : ℕ) (L : List ℕ) (hN : 2 ≤ N) (hL : L.Nodup) (hP : ∀ q ∈ L, q.Prime)
    (hdvd : L.prod ∣ N - 1) (hbig : N < L.prod * L.prod)
    (hw : ∀ q ∈ L, ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1)) : N.Prime := by
  by_contra hnp
  have hN1 : N ≠ 1 := by omega
  have hp : N.minFac.Prime := Nat.minFac_prime hN1
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact N.minFac.Prime := ⟨hp⟩
  have key : ∀ q ∈ L, q ∣ N.minFac - 1 := by
    intro q hq
    obtain ⟨a, ha1, ha2⟩ := hw q hq
    have hqN : q ∣ N - 1 := (List.dvd_prod hq).trans hdvd
    let f := ZMod.castHom hpN (ZMod N.minFac)
    have hb1 : (f a) ^ (N - 1) = 1 := by rw [← map_pow, ha1, map_one]
    have hb2 : (f a) ^ ((N - 1) / q) ≠ 1 := by
      intro h
      have hu := ha2.map f
      rw [map_sub, map_pow, h, map_one, sub_self] at hu
      exact not_isUnit_zero hu
    have hb0 : f a ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hb1
      exact zero_ne_one hb1
    have hord1 : orderOf (f a) ∣ N - 1 := orderOf_dvd_of_pow_eq_one hb1
    have hord2 : orderOf (f a) ∣ N.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hb0
    have hqo : q ∣ orderOf (f a) := by
      by_contra hno
      have hcop : Nat.Coprime (orderOf (f a)) q := ((hP q hq).coprime_iff_not_dvd.mpr hno).symm
      have hd2 : orderOf (f a) ∣ (N - 1) / q := by
        have he : N - 1 = q * ((N - 1) / q) := (Nat.mul_div_cancel' hqN).symm
        rw [he] at hord1
        exact hcop.dvd_of_dvd_mul_left hord1
      exact hb2 (orderOf_dvd_iff_pow_eq_one.mp hd2)
    exact hqo.trans hord2
  have hFp : L.prod ∣ N.minFac - 1 := list_dvd (N.minFac - 1) L hL hP key
  have hp2 : 2 ≤ N.minFac := hp.two_le
  have hle : L.prod ≤ N.minFac - 1 := Nat.le_of_dvd (by omega) hFp
  have hlt : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' (by omega) (by omega)
  nlinarith [hsq]

theorem prime_402488219476647465854701 : Nat.Prime 402488219476647465854701 := by
  refine pock 402488219476647465854701 [2, 3, 5, 7, 29, 113, 911, 4733] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(201244109738323732927350 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 2 = 201244109738323732927350 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(249209010068889129526163 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 3 = 134162739825549155284900 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(616708543623806922694 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 5 = 80497643895329493170940 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(366242369632631422583008 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 7 = 57498317068092495122100 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(251387433748122729715082 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 29 = 13878904119884395374300 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(364833278284918554619515 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 113 = 3561842650235818281900 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(12618100756946498900742 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 911 = 441809242016078447700 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(347833003323186832046388 : ZMod 402488219476647465854701), ?_⟩⟩
      · rw [show 402488219476647465854701 - 1 = 402488219476647465854700 from rfl]
        reduce_mod_char
      · rw [show (402488219476647465854701 - 1) / 4733 = 85038711066268215900 from rfl]
        reduce_mod_char

theorem prime_715827883 : Nat.Prime 715827883 := by
  refine pock 715827883 [2, 3, 7, 11, 31, 151] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(357913941 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 2 = 357913941 from rfl]
        reduce_mod_char
    · refine ⟨5, ?_, isUnit_iff_exists_inv.mpr ⟨(665198305 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 3 = 238609294 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(552255240 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 7 = 102261126 from rfl]
        reduce_mod_char
    · refine ⟨5, ?_, isUnit_iff_exists_inv.mpr ⟨(561200985 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 11 = 65075262 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(381774871 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 31 = 23091222 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(622448875 : ZMod 715827883), ?_⟩⟩
      · rw [show 715827883 - 1 = 715827882 from rfl]
        reduce_mod_char
      · rw [show (715827883 - 1) / 151 = 4740582 from rfl]
        reduce_mod_char

theorem prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  refine pock 20988936657440586486151264256610222593863921 [2, 3, 5, 7, 13, 19, 37, 73, 97, 109, 241, 257, 433, 577] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨11, ?_, isUnit_iff_exists_inv.mpr ⟨(10494468328720293243075632128305111296931960 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 2 = 10494468328720293243075632128305111296931960 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(18348623834278179149404250333122821814046082 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 3 = 6996312219146862162050421418870074197954640 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(17107631282678651554529967053722247086553607 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 5 = 4197787331488117297230252851322044518772784 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(8167327979623568288663289073065910295666972 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 7 = 2998419522491512355164466322372888941980560 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(5745947537195939987692364146170817986163042 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 13 = 1614533589033891268165481865893094045681840 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(18056954790525029346384370649684257860942241 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 19 = 1104680876707399288744803381926853820729680 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(17285326924520386454994784087356538559248221 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 37 = 567268558309205040166250385313789799834160 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(602231578421177819232401194801392460433881 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 73 = 287519680238912143645907729542605788957040 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(2497414332031574503780203527515730996666285 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 97 = 216380790282892644187126435635156933957360 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(15177826760386648038430736215305268880238162 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 109 = 192559051903124646661938204189084610952880 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(8452006938812136626647831213260629054130761 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 241 = 87091023474857205336727237579295529435120 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(10084442073279061990741358156806621388211785 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 257 = 81669014231286328739888187768911371960560 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(19400497068768395722694770740719224372586693 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 433 = 48473294820878952623905922070693354720240 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(407940233232503927756949875962353485009766 : ZMod 20988936657440586486151264256610222593863921), ?_⟩⟩
      · rw [show 20988936657440586486151264256610222593863921 - 1 = 20988936657440586486151264256610222593863920 from rfl]
        reduce_mod_char
      · rw [show (20988936657440586486151264256610222593863921 - 1) / 577 = 36375973409775713147575847931733488030960 from rfl]
        reduce_mod_char

theorem prime_254760179343040585394724919772965278539769280548173566545431025735121201 : Nat.Prime 254760179343040585394724919772965278539769280548173566545431025735121201 := by
  refine pock 254760179343040585394724919772965278539769280548173566545431025735121201 [2, 3, 5, 11, 41, 131, 241, 281, 1861, 7121, 21491, 1238411, 6922921, 23711921] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨7, ?_, isUnit_iff_exists_inv.mpr ⟨(127380089671520292697362459886482639269884640274086783272715512867560600 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 2 = 127380089671520292697362459886482639269884640274086783272715512867560600 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(69358383502209507780442806595664861116217509258720790859901440307531804 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 3 = 84920059781013528464908306590988426179923093516057855515143675245040400 from rfl]
        reduce_mod_char
    · refine ⟨5, ?_, isUnit_iff_exists_inv.mpr ⟨(63049839302683407431735399867161202857254181155334337977835464293084906 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 5 = 50952035868608117078944983954593055707953856109634713309086205147024240 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(175511491643398575384563822642809454202516940904510669504780682091142676 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 11 = 23160016303912780490429538161178661685433570958924869685948275066829200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(36981316356247826912139061770606122119526545028795620535987119389422285 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 41 = 6213662910805867936456705360316226305848031232882282110864171359393200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(222514755244110277213035031267335646668482223744665293881029061128469293 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 131 = 1944734193458325079349045189106605179692895271360103561415504013245200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(34949015341995694701571209002989361500689598791912710948558260327562124 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 241 = 1057096179846641433173132447190727296845515686921882018860709650353200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(37778011027634265833258076895319962431674790335577642481938042198967440 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 281 = 906619855313311691796174091718737646049000998392076749271996532865200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(22506738210951214745140114382074435952175607620918812835132870287321919 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 1861 = 136894239303084677804795765595360171165915787505735393092655038009200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(23059456004837964648926361023881989824989651972597933324257371427825644 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 7121 = 35775899360067488469979626425075871161321342585054566289205311857200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(86109448393946593708507470891433833751326100944893045264288573349943455 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 21491 = 11854272920899008207841650913078278281130207088929019894161789853200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(77373590797128815668453654872481878762421470020610186073848236678824212 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 1238411 = 205715371829740357114661384445846555416391876806789964353862349200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(152150619954073450614386086616782980159939992564192576130695379986025654 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 6922921 = 36799521378770693092514694270375940811655843039112184949883297200 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(183220721182081630997646153641484816095293368182762434530095940971870379 : ZMod 254760179343040585394724919772965278539769280548173566545431025735121201), ?_⟩⟩
      · rw [show 254760179343040585394724919772965278539769280548173566545431025735121201 - 1 = 254760179343040585394724919772965278539769280548173566545431025735121200 from rfl]
        reduce_mod_char
      · rw [show (254760179343040585394724919772965278539769280548173566545431025735121201 - 1) / 23711921 = 10743970484004251928585833251256415645943206395980045924808497200 from rfl]
        reduce_mod_char

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine pock 2932031007403 [2, 3, 7, 43, 127, 337] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(1466015503701 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 2 = 1466015503701 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(1415826714131 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 3 = 977343669134 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(1890539848459 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 7 = 418861572486 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(2045619679645 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 43 = 68186767614 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(821682259146 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 127 = 23086858326 from rfl]
        reduce_mod_char
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(776933217983 : ZMod 2932031007403), ?_⟩⟩
      · rw [show 2932031007403 - 1 = 2932031007402 from rfl]
        reduce_mod_char
      · rw [show (2932031007403 - 1) / 337 = 8700388746 from rfl]
        reduce_mod_char

theorem prime_113958101 : Nat.Prime 113958101 := by
  refine pock 113958101 [2, 5, 23, 49547] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(56979050 : ZMod 113958101), ?_⟩⟩
      · rw [show 113958101 - 1 = 113958100 from rfl]
        reduce_mod_char
      · rw [show (113958101 - 1) / 2 = 56979050 from rfl]
        reduce_mod_char
    · refine ⟨7, ?_, isUnit_iff_exists_inv.mpr ⟨(38036722 : ZMod 113958101), ?_⟩⟩
      · rw [show 113958101 - 1 = 113958100 from rfl]
        reduce_mod_char
      · rw [show (113958101 - 1) / 5 = 22791620 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(8729745 : ZMod 113958101), ?_⟩⟩
      · rw [show 113958101 - 1 = 113958100 from rfl]
        reduce_mod_char
      · rw [show (113958101 - 1) / 23 = 4954700 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(68183489 : ZMod 113958101), ?_⟩⟩
      · rw [show 113958101 - 1 = 113958100 from rfl]
        reduce_mod_char
      · rw [show (113958101 - 1) / 49547 = 2300 from rfl]
        reduce_mod_char

theorem prime_990000731 : Nat.Prime 990000731 := by
  refine pock 990000731 [2, 5, 23, 1669] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(495000365 : ZMod 990000731), ?_⟩⟩
      · rw [show 990000731 - 1 = 990000730 from rfl]
        reduce_mod_char
      · rw [show (990000731 - 1) / 2 = 495000365 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(509980321 : ZMod 990000731), ?_⟩⟩
      · rw [show 990000731 - 1 = 990000730 from rfl]
        reduce_mod_char
      · rw [show (990000731 - 1) / 5 = 198000146 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(820286320 : ZMod 990000731), ?_⟩⟩
      · rw [show 990000731 - 1 = 990000730 from rfl]
        reduce_mod_char
      · rw [show (990000731 - 1) / 23 = 43043510 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(401894266 : ZMod 990000731), ?_⟩⟩
      · rw [show 990000731 - 1 = 990000730 from rfl]
        reduce_mod_char
      · rw [show (990000731 - 1) / 1669 = 593170 from rfl]
        reduce_mod_char

theorem prime_534577564460822791430647883899825591 : Nat.Prime 534577564460822791430647883899825591 := by
  refine pock 534577564460822791430647883899825591 [2, 3, 5, 47, 139, 3221, 113958101, 990000731] (by norm_num) (by decide) ?_ (by norm_num) (by norm_num) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_113958101
    · exact prime_990000731
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨3, ?_, isUnit_iff_exists_inv.mpr ⟨(267288782230411395715323941949912795 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 2 = 267288782230411395715323941949912795 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(452875808463425667993442564394223903 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 3 = 178192521486940930476882627966608530 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(97053094307144039680572253938008570 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 5 = 106915512892164558286129576779965118 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(381841117473153231180455520213346763 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 47 = 11373990733208995562354210295740970 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(78575195973240554340877399542667152 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 139 = 3845881758710955334033438013667810 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(174786467708666414769403364804747024 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 3221 = 165966334821739457134631444861790 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(14283374072860364898826519126554287 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 113958101 = 4691000988695159034201946590 from rfl]
        reduce_mod_char
    · refine ⟨2, ?_, isUnit_iff_exists_inv.mpr ⟨(22339078634760049318320675777057795 : ZMod 534577564460822791430647883899825591), ?_⟩⟩
      · rw [show 534577564460822791430647883899825591 - 1 = 534577564460822791430647883899825590 from rfl]
        reduce_mod_char
      · rw [show (534577564460822791430647883899825591 - 1) / 990000731 = 539976939128969988033925890 from rfl]
        reduce_mod_char

theorem w1 : ∃ k : ℕ, Prime (altSum k 1) := by
  refine ⟨3, ?_⟩
  have h : altSum 3 1 = ((2 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w2 : ∃ k : ℕ, Prime (altSum k 2) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 2 = ((3 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w4 : ∃ k : ℕ, Prime (altSum k 4) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 4 = ((11 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w6 : ∃ k : ℕ, Prime (altSum k 6) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 6 = ((43 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w10 : ∃ k : ℕ, Prime (altSum k 10) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 10 = ((683 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w12 : ∃ k : ℕ, Prime (altSum k 12) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 12 = ((2731 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w16 : ∃ k : ℕ, Prime (altSum k 16) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 16 = ((43691 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w18 : ∃ k : ℕ, Prime (altSum k 18) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 18 = ((174763 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w22 : ∃ k : ℕ, Prime (altSum k 22) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 22 = ((2796203 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  norm_num

theorem w28 : ∃ k : ℕ, Prime (altSum k 28) := by
  refine ⟨7, ?_⟩
  have h : altSum 7 28 = ((402488219476647465854701 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_402488219476647465854701

theorem w30 : ∃ k : ℕ, Prime (altSum k 30) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 30 = ((715827883 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_715827883

theorem w36 : ∃ k : ℕ, Prime (altSum k 36) := by
  refine ⟨16, ?_⟩
  have h : altSum 16 36 = ((20988936657440586486151264256610222593863921 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_20988936657440586486151264256610222593863921

theorem w40 : ∃ k : ℕ, Prime (altSum k 40) := by
  refine ⟨61, ?_⟩
  have h : altSum 61 40 = ((254760179343040585394724919772965278539769280548173566545431025735121201 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_254760179343040585394724919772965278539769280548173566545431025735121201

theorem w42 : ∃ k : ℕ, Prime (altSum k 42) := by
  refine ⟨2, ?_⟩
  have h : altSum 2 42 = ((2932031007403 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_2932031007403

theorem w46 : ∃ k : ℕ, Prime (altSum k 46) := by
  refine ⟨6, ?_⟩
  have h : altSum 6 46 = ((534577564460822791430647883899825591 : ℕ) : ℤ) := by
    simp only [altSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, ← Nat.prime_iff_prime_int]
  exact prime_534577564460822791430647883899825591

end OMA.A243160H1

open OMA.A243160H1 in
theorem OMA.solution : OMA.R_oeis_a243160_R1.H1 := by
  intro n h1 h50 hp
  interval_cases n
  all_goals first
    | (exfalso; norm_num at hp; done)
    | exact w1
    | exact w2
    | exact w4
    | exact w6
    | exact w10
    | exact w12
    | exact w16
    | exact w18
    | exact w22
    | exact w28
    | exact w30
    | exact w36
    | exact w40
    | exact w42
    | exact w46

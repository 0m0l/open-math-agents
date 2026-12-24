import OMAReductions.R_mo_515444_R1_H1_R1_H2_R1
import Mathlib

/-! Proves the Touchard congruence modulo five directly from the Stirling recurrence,
then verifies a complete period of 3124 and its nonzero mask in the kernel.
The finite-sum transport follows @givanse PR245253 (modulo three),
and the parent reductions are due to @masmt555 and @givanse.
This closes an infinite subfamily, leaving the full Wilf conjecture open. -/

namespace ComplementaryBellModFive

open Finset

private lemma stirling_step (n k : ℕ) (hk : k ≠ 0) :
    (Nat.stirlingSecond (n + 1) k : ZMod 5) =
      (k : ZMod 5) * Nat.stirlingSecond n k + Nat.stirlingSecond n (k - 1) := by
  rw [Nat.stirlingSecond_succ_left n k hk]
  push_cast
  rfl

private theorem pointwise (n j : ℕ) :
    (Nat.stirlingSecond (n + 5) j : ZMod 5) =
      (Nat.stirlingSecond (n + 1) j : ZMod 5) +
        if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0 := by
  induction n generalizing j with
  | zero =>
    by_cases hj : j ≤ 5
    · interval_cases j <;> decide
    · have h5 : 5 < j := by omega
      have h1 : 1 < j := by omega
      have hz : 0 < j - 5 := by omega
      simp [Nat.stirlingSecond_eq_zero_of_lt h5,
        Nat.stirlingSecond_eq_zero_of_lt h1,
        Nat.stirlingSecond_eq_zero_of_lt hz, show 5 ≤ j by omega]
  | succ n ih =>
    by_cases hj : j = 0
    · subst j
      simp [Nat.stirlingSecond_succ_zero]
    rw [show n + 1 + 5 = (n + 5) + 1 by omega, stirling_step (n+5) j hj,
      ih j, ih (j-1), stirling_step (n+1) j hj]
    by_cases hlo : j < 5
    · simp [show ¬5 ≤ j by omega, show ¬5 ≤ j-1 by omega]
    by_cases he : j = 5
    · subst j
      have hfive : (5 : ZMod 5) = 0 := by decide
      norm_num [Nat.stirlingSecond_succ_zero]
      simp only [hfive, zero_mul]
    · have hp : 5 ≤ j - 1 := by omega
      have hge : 5 ≤ j := by omega
      simp only [if_pos hp, if_pos hge]
      rw [stirling_step n (j-5) (by omega)]
      have hc : ((j-5 : ℕ) : ZMod 5) = (j : ZMod 5) := by
        rw [Nat.cast_sub hge]
        have hfive : (5 : ZMod 5) = 0 := by decide
        simp only [Nat.cast_ofNat, hfive, sub_zero]
      rw [hc, show j - 1 - 5 = j - 5 - 1 by omega]
      ring



private def cBell (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * Nat.stirlingSecond n j

private lemma cast_cBell (n : ℕ) :
    (cBell n : ZMod 5) =
      ∑ j ∈ range (n + 1), (-1 : ZMod 5) ^ j * (Nat.stirlingSecond n j : ZMod 5) := by
  simp only [cBell, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

private lemma sum_past (n k : ℕ) (hk : n + 1 ≤ k) :
    ∑ j ∈ range k, (-1 : ZMod 5) ^ j * (Nat.stirlingSecond n j : ZMod 5) =
      ∑ j ∈ range (n + 1), (-1 : ZMod 5) ^ j * (Nat.stirlingSecond n j : ZMod 5) := by
  have hzero : ∑ j ∈ Ico (n + 1) k, (-1 : ZMod 5) ^ j * (Nat.stirlingSecond n j : ZMod 5) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : n < j := by
      rw [Finset.mem_Ico] at hj
      omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  rw [← Finset.sum_range_add_sum_Ico _ hk, hzero, add_zero]

private lemma shift_sum (n : ℕ) :
    ∑ j ∈ range (n + 6),
        (-1 : ZMod 5) ^ j *
          (if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0) =
      -∑ i ∈ range (n + 1), (-1 : ZMod 5) ^ i * (Nat.stirlingSecond n i : ZMod 5) := by
  have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => (-1 : ZMod 5) ^ j *
        (if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0))
      (show 5 ≤ n + 6 by omega)
  rw [← hsplit]
  have hhead :
      ∑ j ∈ range 5,
          (-1 : ZMod 5) ^ j *
            (if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < 5 := Finset.mem_range.mp hj
    simp [show ¬ 5 ≤ j by omega]
  rw [hhead, zero_add]
  have hre :
      ∑ j ∈ Ico 5 (n + 6),
          (-1 : ZMod 5) ^ j *
            (if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0) =
        ∑ i ∈ range (n + 1),
          (-1 : ZMod 5) ^ (i + 5) * (Nat.stirlingSecond n i : ZMod 5) := by
    refine Finset.sum_bij' (fun j _ => j - 5) (fun i _ => i + 5) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [mem_range]
      omega
    · intro i hi
      simp only [mem_range] at hi
      simp [Finset.mem_Ico]
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro i hi
      simp only [mem_range] at hi
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hge : 5 ≤ j := hj.1
      simp [hge, Nat.sub_add_cancel hge]
  rw [hre]
  have hsign (i : ℕ) : (-1 : ZMod 5) ^ (i + 5) = -(-1 : ZMod 5) ^ i := by
    rw [pow_add]
    norm_num
  simp only [hsign, neg_mul, Finset.sum_neg_distrib]

private lemma recurrence (n : ℕ) :
    (cBell (n + 5) : ZMod 5) = (cBell (n + 1) : ZMod 5) - (cBell n : ZMod 5) := by
  rw [cast_cBell, cast_cBell, cast_cBell]
  have hleft := sum_past (n + 5) (n + 6) (by omega)
  rw [← hleft]
  have hmid := sum_past (n + 1) (n + 6) (by omega)
  rw [show ∑ j ∈ range (n + 6), (-1 : ZMod 5) ^ j * (Nat.stirlingSecond (n + 5) j : ZMod 5) =
      ∑ j ∈ range (n + 6), (-1 : ZMod 5) ^ j * (Nat.stirlingSecond (n + 1) j : ZMod 5) +
        ∑ j ∈ range (n + 6), (-1 : ZMod 5) ^ j *
          (if 5 ≤ j then (Nat.stirlingSecond n (j - 5) : ZMod 5) else 0) by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, pointwise]]
  rw [hmid, shift_sum]
  ring



private def packed : ℕ := 1261826761900471646034943337370411565000179650327147352866761746864364947459540948991628320769899727345401354934160742499165578202335578527168023874408055516784337398159191866131239580026229835989538086555936847005014054745424093017960328717043640625270429440178521697570671867458554070279599075554334549250112224532399326184054429636165616704164857308052001427057852603037535897303249989210458845956313573715327181330530781291103982676239415894531915492447346893195439803201864327214875616065533175273156014546266374248488803087857855897800672730617417228849829878212445891987414899947434522939574939036126714379562118504423189254358736828329891412300350634162666247361199567958263748205181915082518177175847616689903038858168379429144738928486380572325183381509636880637288783820209605039652029784452076936842637899478599711883122186050352459294600891010391868493909688568867248708912252513881132710171201017030530287941280840577403607681571131217371122325218975954300962865613379796531102494194997730421725137236285767623512476776981190542082631747023004139830473716703319750033864916670133129385674403582535832313022305384516947140852577688796056659698346364275083821803331096428418913002505829187034554175155239600307528686424237163666610005247554544538469602355632117304448988103037325770368399728556905742155260623994633497866478102337661148272626766483349298046103005862609919709507725707411268497026173747132126790585793188899162434870017043807965578010979928873025706575361461704674285119583690058209451757326645090163156858311249484465478148703599316161652759231496612230004752142577012472100136188477631173041715050164290500235379429611942111317180062985098798535290690884749988013791055477269585301323403212758524284145808684946722182611987600318594694533544172620513072653137813320863092250703263099196441479574501718919460148477382142038927934914365361219344298219510458567958960854398234619391091541227578082787275595858199310544366921537588295629247291577373035545703303472043962533594009681116967915100216329762102401227476354794680784777152121686318058016397933364530086683980938409565374423730993240289041745832055178471079007536275531276446880640213329975160010178302005378145136962356499990182702244790850943902343159302086535289408711251407037729897092112849205797909950047115482450094301268445054916012961403984157614839409798712891609317478712437331313620852343644534398771258070869023029276750819192425329395802208729110155777751633175437466046617435219144834183792975326441611854987530274124200149527422088791321289098772357725559531434785082654509463809312490837459232633041331873842895885132424972015518482935621320698096197517364457773528944255613247514338511763417767696130782165056281980083566464361572822857826963507391087956379407999950400023444344503169246894150446922800038109864366625
private def mask : ℕ := 11242340095148453810016341308082557532450161926985422511466791856358638287569816882126296174086030956009712524804424855419939053712740352508104523191391487024608992870173904279175547840877294705164550056187812896844994406399097832609874263651686640428457553944979650211015340830134350878807493400627646185533938692590875685202146666818902903508952883749640703483911864083656740230038492340911993632229938409170612217454363914030742904011045954952166056537541168631027358107190108874943755124754409077055557306883310037224240183446590207817627896535393333463503411800058666976123194555885570323533850903237223319791843611429166996773613349765927138265643096593151958705543488555432013720141185050029623988975607018315788293719444020956597068380346110497433184408778426429830062269021560214630223126913815190410833741202657920537133733244460281846189025351517877666098409098379944511812664880184467737609314184907856256382506804357193944528635
private def tab (n : ℕ) : ℕ := (packed >>> (3 * (n % 3124))) % 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def tab_certificate : ∀ k : Fin 3124,
    tab (k.val + 5) = (tab (k.val + 1) + 4 * tab k.val) % 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def mask_certificate : ∀ k : Fin 3124,
    mask.testBit k.val = true → (tab k.val : ZMod 5) ≠ 0 := by decide +kernel

private lemma tab_mod (n : ℕ) : tab (n % 3124) = tab n := by
  simp [tab]

private lemma tab_shift (n d : ℕ) : tab (n % 3124 + d) = tab (n + d) := by
  simp [tab, Nat.add_mod]

private lemma table_recurrence (n : ℕ) :
    (tab (n + 5) : ZMod 5) = (tab (n + 1) : ZMod 5) - (tab n : ZMod 5) := by
  have h := tab_certificate ⟨n % 3124, Nat.mod_lt _ (by decide)⟩
  simp only [tab_mod, tab_shift] at h
  have hc := congrArg (fun x : ℕ => (x : ZMod 5)) h
  have hfour : (4 : ZMod 5) = -1 := by decide
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hfour, sub_eq_add_neg] using hc

private lemma cbell_table (n : ℕ) : (cBell n : ZMod 5) = (tab n : ZMod 5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> decide +kernel
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [recurrence, ih (k + 1) (by omega), ih k (by omega), table_recurrence]

private theorem nonzero (n : ℕ) (h : mask.testBit (n % 3124) = true) : cBell n ≠ 0 := by
  have ht := mask_certificate ⟨n % 3124, Nat.mod_lt _ (by decide)⟩ h
  rw [tab_mod, ← cbell_table] at ht
  intro hz
  exact ht (by rw [hz, Int.cast_zero])

end ComplementaryBellModFive

theorem OMA.solution : OMA.R_mo_515444_R1_H1_R1_H2_R1.H1 := by
  intro m _ _ _ _ hmask
  exact ComplementaryBellModFive.nonzero m hmask

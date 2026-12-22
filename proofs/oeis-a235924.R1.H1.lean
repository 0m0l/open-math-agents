import OMAReductions.R_oeis_a235924_R1

-- Step oeis-a235924.R1.H1: hypothesis H1 of reduction oeis-a235924.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 37 < n → n ≤ 1000 → 0 < a n
-- Method: for each n with 37 < n ≤ 1000 a witness k (packed, 10 bits per n, in the literals `L0`..`L11`) is given with
-- 0 < k < n, 3 ∣ phi(n - k) and p = phi(k) + phi(n - k)/3 + 1 one of 17, 23, 41, 61, 83, 181, 271 and 337. Totients are computed by
-- counting coprime residues (`tot`, proved equal to `Nat.totient`), and the witnesses are checked in 12 chunks with
-- `decide +kernel`. For each of these p, prime(p) and prime(q) with q = prime(p) - p + 1 (at most 16703) are pinned by
-- counting primes with trial division (`cnt`, over ranges of at most 2000 between checkpoints) and `Nat.nth_count`, and
-- p, q and prime(q) - q + 1 are shown prime by trial division. The set of k is finite (k ≤ n), so one witness gives 0 < a n.
-- The trial-division test, the prime-count pinning and the packed witness layout are adapted from @mkahugu's earlier proofs.

namespace OMA.A235924H1

open OMA.S_oeis_a235924

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_sound (n : ℕ) : ∀ fuel d, td n fuel d = true →
    ∀ k, d ≤ k → k * k ≤ n → k < d + fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ h3; omega
  | succ f ih =>
    intro d h k hk hkk hkf
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (le_trans (Nat.mul_le_mul hk hk) hkk) (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 k hlt hkk (by omega)

/-- Soundness of trial division, via `Nat.minFac_sq_le_self`. -/
theorem isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkk : n.minFac * n.minFac ≤ n := by nlinarith [hsq]
  exact td_sound n n 2 ht n.minFac hm hkk (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound, fun hp => by simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]⟩

/-- `cnt a l` counts the `j < l` with `isPr (a + j)`. -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt a l + if isPr (a + l) then 1 else 0

theorem cnt_eq (a : ℕ) : ∀ l, cnt a l = Nat.count (fun j => Nat.Prime (a + j)) l
  | 0 => by simp [cnt]
  | l + 1 => by
    rw [Nat.count_succ, cnt, cnt_eq a l]
    by_cases h : (a + l).Prime <;> simp [h, isPr_iff]

/-- Extends a prime count over the range `[a, a + l)`. -/
theorem step {a c l d x e : ℕ} (h : Nat.count Nat.Prime a = c) (h2 : cnt a l = d) (hx : a + l = x)
    (he : c + d = e) : Nat.count Nat.Prime x = e := by
  rw [← hx, ← he, Nat.count_add, h, ← h2, cnt_eq]

theorem c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _

theorem c1 : Nat.count Nat.Prime 59 = 16 := step (l := 59) (d := 16) c0 (by decide +kernel) rfl rfl
theorem c2 : Nat.count Nat.Prime 83 = 22 := step (l := 24) (d := 6) c1 (by decide +kernel) rfl rfl
theorem c3 : Nat.count Nat.Prime 179 = 40 := step (l := 96) (d := 18) c2 (by decide +kernel) rfl rfl
theorem c4 : Nat.count Nat.Prime 191 = 42 := step (l := 12) (d := 2) c3 (by decide +kernel) rfl rfl
theorem c5 : Nat.count Nat.Prime 283 = 60 := step (l := 92) (d := 18) c4 (by decide +kernel) rfl rfl
theorem c6 : Nat.count Nat.Prime 431 = 82 := step (l := 148) (d := 22) c5 (by decide +kernel) rfl rfl
theorem c7 : Nat.count Nat.Prime 797 = 138 := step (l := 366) (d := 56) c6 (by decide +kernel) rfl rfl
theorem c8 : Nat.count Nat.Prime 1087 = 180 := step (l := 290) (d := 42) c7 (by decide +kernel) rfl rfl
theorem c9 : Nat.count Nat.Prime 1409 = 222 := step (l := 322) (d := 42) c8 (by decide +kernel) rfl rfl
theorem c10 : Nat.count Nat.Prime 1741 = 270 := step (l := 332) (d := 48) c9 (by decide +kernel) rfl rfl
theorem c11 : Nat.count Nat.Prime 2269 = 336 := step (l := 528) (d := 66) c10 (by decide +kernel) rfl rfl
theorem c12 : Nat.count Nat.Prime 2351 = 348 := step (l := 82) (d := 12) c11 (by decide +kernel) rfl rfl
theorem c13 : Nat.count Nat.Prime 4351 = 594 := step (l := 2000) (d := 246) c12 (by decide +kernel) rfl rfl
theorem c14 : Nat.count Nat.Prime 6351 = 826 := step (l := 2000) (d := 232) c13 (by decide +kernel) rfl rfl
theorem c15 : Nat.count Nat.Prime 7057 = 906 := step (l := 706) (d := 80) c14 (by decide +kernel) rfl rfl
theorem c16 : Nat.count Nat.Prime 9057 = 1125 := step (l := 2000) (d := 219) c15 (by decide +kernel) rfl rfl
theorem c17 : Nat.count Nat.Prime 11057 = 1338 := step (l := 2000) (d := 213) c16 (by decide +kernel) rfl rfl
theorem c18 : Nat.count Nat.Prime 12301 = 1470 := step (l := 1244) (d := 132) c17 (by decide +kernel) rfl rfl
theorem c19 : Nat.count Nat.Prime 14301 = 1677 := step (l := 2000) (d := 207) c18 (by decide +kernel) rfl rfl
theorem c20 : Nat.count Nat.Prime 16301 = 1891 := step (l := 2000) (d := 214) c19 (by decide +kernel) rfl rfl
theorem c21 : Nat.count Nat.Prime 16703 = 1932 := step (l := 402) (d := 41) c20 (by decide +kernel) rfl rfl

/-- If `q` is prime and there are `p - 1` primes below it, then `q` is prime(p) (for `1 ≤ p`). -/
theorem pr_eq {p q : ℕ} (hq : isPr q = true) (hc : Nat.count Nat.Prime q = p - 1) : pr p = q := by
  rw [pr, ← hc, Nat.nth_count (isPr_sound hq)]

/-- The three primality conditions on p. -/
def good (p : ℕ) : Prop :=
  p.Prime ∧ (pr p - p + 1).Prime ∧ (pr (pr p - p + 1) - (pr p - p + 1) + 1).Prime

theorem good_of {p A B : ℕ} (hA : pr p = A) (hB : pr (A - p + 1) = B)
    (h : (isPr p && isPr (A - p + 1) && isPr (B - (A - p + 1) + 1)) = true) : good p := by
  simp only [Bool.and_eq_true] at h
  rw [good, hA, hB]
  exact ⟨isPr_sound h.1.1, isPr_sound h.1.2, isPr_sound h.2⟩

/-- The values of p used by the witnesses. -/
def goodP (p : ℕ) : Bool := p == 17 || p == 23 || p == 41 || p == 61 || p == 83 || p == 181 || p == 271 || p == 337

theorem good_of_goodP {p : ℕ} (h : goodP p = true) : good p := by
  simp only [goodP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact good_of (pr_eq (by decide +kernel) c1) (pr_eq (by decide +kernel) c4) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c2) (pr_eq (by decide +kernel) c5) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c3) (pr_eq (by decide +kernel) c7) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c5) (pr_eq (by decide +kernel) c9) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c6) (pr_eq (by decide +kernel) c12) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c8) (pr_eq (by decide +kernel) c15) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c10) (pr_eq (by decide +kernel) c18) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c11) (pr_eq (by decide +kernel) c21) (by decide +kernel)

/-- `totA k j` counts the `i < j` coprime to `k`. -/
def totA (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => totA k j + if Nat.gcd k j == 1 then 1 else 0

theorem totA_eq (k : ℕ) : ∀ j, totA k j = Nat.count (Nat.Coprime k) j
  | 0 => by simp [totA]
  | j + 1 => by
    rw [Nat.count_succ, totA, totA_eq k j]
    by_cases h : Nat.Coprime k j <;> simp [h, Nat.Coprime] at h ⊢

/-- A computable totient. -/
def tot (k : ℕ) : ℕ := totA k k

theorem tot_eq (k : ℕ) : tot k = Nat.totient k := by
  rw [tot, totA_eq, Nat.count_eq_card_filter_range, Nat.totient]

/-- `k` is a witness for `n`. -/
def ok (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && tot (n - k) % 3 == 0 && goodP (tot k + tot (n - k) / 3 + 1)

theorem P_of_ok {n k : ℕ} (h : ok n k = true) : P n k := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hg := good_of_goodP h4
  rw [tot_eq, tot_eq] at hg
  rw [tot_eq] at h3
  exact ⟨h1, h2, Nat.dvd_of_mod_eq_zero h3, hg⟩

/-- Entry `i` of a packed witness literal (10 bits per entry). -/
def wl (L i : ℕ) : ℕ := (L >>> (10 * i)) % 1024

/-- Checks the witnesses in `L` for `b ≤ n < b + c`. -/
def chk (b L c : ℕ) : Bool := (List.range c).all fun i => ok (b + i) (wl L i)

theorem chk_sound {b L c : ℕ} (h : chk b L c = true) (n : ℕ) (h1 : b ≤ n) (h2 : n < b + c) :
    ok n (wl L (n - b)) = true := by
  have := List.all_eq_true.1 h (n - b) (List.mem_range.2 (by omega))
  rwa [show b + (n - b) = n by omega] at this

def L0 : ℕ :=
  52145095884272056358603846702913891379117994711451024008507926737969925813469615545305587375813184592755815290733653481432198929621740123817907673145775549845684069959108463130304686911624935147539817907046555186799941337103949417434592263

def L1 : ℕ :=
  52399311406872496201372784943101783015721680591197207556467673514553964268637160228027585537390296563237978603896633453536415310252129955171705373278488445223491618214166663180154245328825808793921270260950691327966032208217603443462771722

def L2 : ℕ :=
  214950868212838280609839723964736069275847557307048478462713492165162990961045622961907371827204347682454549692975312696154916544133398029024231193364568235727996587522999974867893513670228126076693224828719452965890917941880600738543970317

def L3 : ℕ :=
  273569225525186780000001863455536875920697063529502162306930993433014110662730446502626114832213115530939495157656811357228681635768244759415135138469381336916201393598410523714028318009132749504507506310560510952388534310168810391712322572

def L4 : ℕ :=
  970349970916923004545696975082828402316023418905957664482526556370837765751949580323309623945098513044543075071707789654563924901003367302171721538014859053103357484850344729798694045702126077502475075600744604474003396728645699165956901908

def L5 : ℕ :=
  84792607747184284453022238526838391154227903641326305328143498321338436492110146884969226157997728132892294966720432369713391690424789273065249289033671386886160721902561772742199977841557179894115430692188232688877470684791304335365549064

def L6 : ℕ :=
  651224275698725439941656156034476364463459446919256812118010291821170552898598246377044980177327553894866067616930839516364723419551722582115514266539909997770781118967967471573195992399266395189569653561309456490297370451340489467035297829

def L7 : ℕ :=
  71769589267203175303462342536081626245240161808377414861663310472472815395583907638724155470144556857688622301977546999514712002752554194385680429203225356228417588522570909857119721639544368569837184423800371379975797945771266120865613834

def L8 : ℕ :=
  709951346562902567496280280016536933303461804387288473252788967613132179631244716783980574781257988795071933412179073664940017077580112486107562234599624685536613110575790985014418523728151088108629994057503662628353469704729000031040874550

def L9 : ℕ :=
  1028975438744414693037262901285397990932254121606821580864399835471364303053038944400134375944464982790097330145687164083172740658594994863920444428604296542942799543164903879246266497872617104522140811704757301096770488622764980118790123558

def L10 : ℕ :=
  488463011717362867201139335501904314779797460827967910181662361062014416944603092310774098939413297610986735820183230920159295690883242248387754571298549567305654351081024834952107224007450668566839175649781957635670340833167902495430755375

def L11 : ℕ :=
  63179963739603732694793525177494742349089197045567294178383286313184708949723328901993121894437700470207010978840734368995278050279619556490702642945366497843069066441099814509531058707069107598441735938437205399731790258162460529619209510635777087

theorem ch0 : chk 38 L0 80 = true := by decide +kernel
theorem ch1 : chk 118 L1 80 = true := by decide +kernel
theorem ch2 : chk 198 L2 80 = true := by decide +kernel
theorem ch3 : chk 278 L3 80 = true := by decide +kernel
theorem ch4 : chk 358 L4 80 = true := by decide +kernel
theorem ch5 : chk 438 L5 80 = true := by decide +kernel
theorem ch6 : chk 518 L6 80 = true := by decide +kernel
theorem ch7 : chk 598 L7 80 = true := by decide +kernel
theorem ch8 : chk 678 L8 80 = true := by decide +kernel
theorem ch9 : chk 758 L9 80 = true := by decide +kernel
theorem ch10 : chk 838 L10 80 = true := by decide +kernel
theorem ch11 : chk 918 L11 83 = true := by decide +kernel

theorem exists_ok (n : ℕ) (h1 : 37 < n) (h2 : n ≤ 1000) : ∃ k, ok n k = true := by
  by_cases c0 : n < 118
  · exact ⟨_, chk_sound ch0 n (by omega) (by omega)⟩
  by_cases c1 : n < 198
  · exact ⟨_, chk_sound ch1 n (by omega) (by omega)⟩
  by_cases c2 : n < 278
  · exact ⟨_, chk_sound ch2 n (by omega) (by omega)⟩
  by_cases c3 : n < 358
  · exact ⟨_, chk_sound ch3 n (by omega) (by omega)⟩
  by_cases c4 : n < 438
  · exact ⟨_, chk_sound ch4 n (by omega) (by omega)⟩
  by_cases c5 : n < 518
  · exact ⟨_, chk_sound ch5 n (by omega) (by omega)⟩
  by_cases c6 : n < 598
  · exact ⟨_, chk_sound ch6 n (by omega) (by omega)⟩
  by_cases c7 : n < 678
  · exact ⟨_, chk_sound ch7 n (by omega) (by omega)⟩
  by_cases c8 : n < 758
  · exact ⟨_, chk_sound ch8 n (by omega) (by omega)⟩
  by_cases c9 : n < 838
  · exact ⟨_, chk_sound ch9 n (by omega) (by omega)⟩
  by_cases c10 : n < 918
  · exact ⟨_, chk_sound ch10 n (by omega) (by omega)⟩
  exact ⟨_, chk_sound ch11 n (by omega) (by omega)⟩

theorem finite (n : ℕ) : {t : ℕ | P n t}.Finite := by
  apply (Set.finite_Iic n).subset
  intro t ht
  have := ht.2.1
  simp only [Set.mem_Iic]
  omega

end OMA.A235924H1

theorem OMA.solution : OMA.R_oeis_a235924_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := OMA.A235924H1.exists_ok n h1 h2
  rw [OMA.S_oeis_a235924.a, Set.ncard_pos (OMA.A235924H1.finite n)]
  exact ⟨k, OMA.A235924H1.P_of_ok hk⟩

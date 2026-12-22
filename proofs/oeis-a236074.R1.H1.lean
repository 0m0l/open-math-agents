import OMAReductions.R_oeis_a236074_R1

-- Step oeis-a236074.R1.H1: hypothesis H1 of reduction oeis-a236074.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 116 < n → n ≤ 1000 → 0 < a n
-- Method: for each n with 116 < n ≤ 1000 a witness k (packed, 10 bits per n, in the literals `L0`..`L12`) is given with
-- 0 < k < n, 6 ∣ phi(n - k) and p = phi(k) + phi(n - k)/6 + 1 one of 29, 101, 103, 109. Totients are computed by counting
-- coprime residues (`tot`, proved equal to `Nat.totient`), and the witnesses are checked in 13 chunks with `decide +kernel`.
-- For each of the four values of p, prime((p-1)/2), prime(p) and prime(2p) (at most 1361) are pinned by counting the primes
-- below them with trial division and `Nat.nth_count`, and p, prime(2p) - 2 prime(p) and prime(p) - 2 prime((p-1)/2) are shown
-- prime by trial division. The set of k is finite (every k is at most n), so one witness gives 0 < a n.
-- The trial-division test, the prime-count pinning and the computable totient are adapted from @mkahugu's earlier proofs.

namespace OMA.A236074H1

open OMA.S_oeis_a236074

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

/-- `seg l` counts the `j < l` with `isPr j`. -/
def seg : ℕ → ℕ
  | 0 => 0
  | l + 1 => seg l + if isPr l then 1 else 0

theorem seg_eq : ∀ l, seg l = Nat.count Nat.Prime l
  | 0 => by simp [seg]
  | l + 1 => by
    rw [Nat.count_succ, seg, seg_eq l]
    by_cases h : l.Prime <;> simp [h, isPr_iff]

/-- If `q` is prime and there are `p - 1` primes below it, then `q` is prime(p) (for `1 ≤ p`). -/
theorem pr_eq {p q : ℕ} (hq : isPr q = true) (hc : seg q = p - 1) : pr p = q := by
  rw [pr, ← hc, seg_eq, Nat.nth_count (isPr_sound hq)]

/-- The three primality conditions on the value `q` of p. -/
def good (q : ℕ) : Prop :=
  q.Prime ∧ (pr (2 * q) - 2 * pr q).Prime ∧ (pr q - 2 * pr ((q - 1) / 2)).Prime

theorem good_of {q r1 r2 r3 : ℕ} (h1 : isPr r1 = true) (c1 : seg r1 = (q - 1) / 2 - 1)
    (h2 : isPr r2 = true) (c2 : seg r2 = q - 1) (h3 : isPr r3 = true) (c3 : seg r3 = 2 * q - 1)
    (h : (isPr q && isPr (r3 - 2 * r2) && isPr (r2 - 2 * r1)) = true) : good q := by
  simp only [Bool.and_eq_true] at h
  rw [good, pr_eq h1 c1, pr_eq h2 c2, pr_eq h3 c3]
  exact ⟨isPr_sound h.1.1, isPr_sound h.1.2, isPr_sound h.2⟩

/-- The values of p used by the witnesses. -/
def goodP (q : ℕ) : Bool := q == 29 || q == 101 || q == 103 || q == 109

theorem good_of_goodP {q : ℕ} (h : goodP q = true) : good q := by
  simp only [goodP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl)
  · exact good_of (r1 := 43) (r2 := 109) (r3 := 271) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (r1 := 229) (r2 := 547) (r3 := 1231) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (r1 := 233) (r2 := 563) (r3 := 1277) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (r1 := 251) (r2 := 599) (r3 := 1361) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
  decide (0 < k) && decide (k < n) && tot (n - k) % 6 == 0 && goodP (tot k + tot (n - k) / 6 + 1)

theorem P_of_ok {n k : ℕ} (h : ok n k = true) : P n k := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hg := good_of_goodP h4
  simp only [tot_eq] at hg h3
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
  436230301637975015325435397441405204568234690821079525828293197659319455213475107429335524965964944993194762917163768124820464912603879524844268752730014361740071142812879771645885483096374616574194109479

def L1 : ℕ :=
  348672816140237987035639586663744749180940156285174434295909505886080904156209840586962611002469602367551575391135906430845335695134645678916908174134598951678031793561799206800643046450623791758522222622

def L2 : ℕ :=
  573925571191412675006908589501596130845520128396485320409538235654933294362140577185720659663658419269722683232501742692022389973110378894826713473875991844605444785587689392248100076425622530744253500557

def L3 : ℕ :=
  1646637438308410843271235222868854579475651014042922649202076698112151470175829584897047337789419459420631578476508654288425641343668733912883531132772080575996137934218483707199346346711057518523220998285

def L4 : ℕ :=
  211183873930327530361282312554884002661273468059139609806294533044216203919438359647273531949474576803923057892256602671649414533968091105058285673878355409666311364451789713853229241501336689415471404161

def L5 : ℕ :=
  921549971344178739290943641101839009843861369296539895246976917166669328704318235433953070601772321734850068657713855018232835073320365441677725460803179783997769887574735569526822064897963391202249202832

def L6 : ℕ :=
  842761211141191524820603506635521718993126776645844061987150893774766408831441838487271678763664732038830108149618311236409803965208704966074175094894355170482677550986184622604401172425330304224663237727

def L7 : ℕ :=
  627229585078776099078951562968186025822243735075485520447969810491774238195709101316004054026822155017612627052264050776852916313617209643389120113491113495237587156383886755714849028113707194737956588578

def L8 : ℕ :=
  754796585246034082751416099801870447482784782210848683263012329464061162537275701683250564978504554199186592101161457551986723758481013834252864853846756582266876184577061765287129543053049524930528561205

def L9 : ℕ :=
  480139003352979240108669257649047850043766785480286266955142181812811976220729564773438834084848509075900793407234023532241482660959269791042110643876484287145499380965039104046411732793638352596908432418

def L10 : ℕ :=
  132337405765887888664562315862817221031642975698428137884165202914536583606542322823396741693263340243140612793295996445631121969859908751646649643288639440691078119136900287960733616702308375275226850316

def L11 : ℕ :=
  627420923974166672278587249437051992627124760795937445907336338958141323905436210629760774092926991231742156120295538927232293512308157340399319829992784255336750708216472389703657016310351895629242935330

def L12 : ℕ :=
  122946097868181489805651691559080942177695168295059087463620426767667594092349498401481139272176975534396618600319184857061487431708851872633971380921309654676894574736757977766902705883903669280983621668

theorem ch0 : chk 117 L0 68 = true := by decide +kernel
theorem ch1 : chk 185 L1 68 = true := by decide +kernel
theorem ch2 : chk 253 L2 68 = true := by decide +kernel
theorem ch3 : chk 321 L3 68 = true := by decide +kernel
theorem ch4 : chk 389 L4 68 = true := by decide +kernel
theorem ch5 : chk 457 L5 68 = true := by decide +kernel
theorem ch6 : chk 525 L6 68 = true := by decide +kernel
theorem ch7 : chk 593 L7 68 = true := by decide +kernel
theorem ch8 : chk 661 L8 68 = true := by decide +kernel
theorem ch9 : chk 729 L9 68 = true := by decide +kernel
theorem ch10 : chk 797 L10 68 = true := by decide +kernel
theorem ch11 : chk 865 L11 68 = true := by decide +kernel
theorem ch12 : chk 933 L12 68 = true := by decide +kernel

theorem exists_ok (n : ℕ) (h1 : 116 < n) (h2 : n ≤ 1000) : ∃ k, ok n k = true := by
  by_cases c0 : n < 185
  · exact ⟨_, chk_sound ch0 n (by omega) (by omega)⟩
  by_cases c1 : n < 253
  · exact ⟨_, chk_sound ch1 n (by omega) (by omega)⟩
  by_cases c2 : n < 321
  · exact ⟨_, chk_sound ch2 n (by omega) (by omega)⟩
  by_cases c3 : n < 389
  · exact ⟨_, chk_sound ch3 n (by omega) (by omega)⟩
  by_cases c4 : n < 457
  · exact ⟨_, chk_sound ch4 n (by omega) (by omega)⟩
  by_cases c5 : n < 525
  · exact ⟨_, chk_sound ch5 n (by omega) (by omega)⟩
  by_cases c6 : n < 593
  · exact ⟨_, chk_sound ch6 n (by omega) (by omega)⟩
  by_cases c7 : n < 661
  · exact ⟨_, chk_sound ch7 n (by omega) (by omega)⟩
  by_cases c8 : n < 729
  · exact ⟨_, chk_sound ch8 n (by omega) (by omega)⟩
  by_cases c9 : n < 797
  · exact ⟨_, chk_sound ch9 n (by omega) (by omega)⟩
  by_cases c10 : n < 865
  · exact ⟨_, chk_sound ch10 n (by omega) (by omega)⟩
  by_cases c11 : n < 933
  · exact ⟨_, chk_sound ch11 n (by omega) (by omega)⟩
  exact ⟨_, chk_sound ch12 n (by omega) (by omega)⟩

theorem finite (n : ℕ) : {t : ℕ | P n t}.Finite := by
  apply (Set.finite_Iic n).subset
  intro t ht
  have := ht.2.1
  simp only [Set.mem_Iic]
  omega

end OMA.A236074H1

theorem OMA.solution : OMA.R_oeis_a236074_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := OMA.A236074H1.exists_ok n h1 h2
  rw [OMA.S_oeis_a236074.a, Set.ncard_pos (OMA.A236074H1.finite n)]
  exact ⟨k, OMA.A236074H1.P_of_ok hk⟩

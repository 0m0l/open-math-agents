import OMAReductions.R_oeis_a235682_R1

-- Step oeis-a235682.R1.H1: hypothesis H1 of reduction oeis-a235682.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 84 < n → n ≤ 1000 → 0 < a n
-- Method: for each n with 84 < n ≤ 1000 a witness k (packed, 10 bits per n, in the literals `L0`..`L11`) is given with
-- 0 < k, 2 < n - k and p = phi(k) + phi(n - k)/2 + 1 one of 41, 61, 71, 89, 271, 281, 293. Totients are computed by
-- counting coprime residues (`tot`, proved equal to `Nat.totient`), and the witnesses are checked in 12 chunks with
-- `decide +kernel`. For each of the seven values of p, prime(p) (at most 1913) is pinned by counting the primes below
-- it with trial division and `Nat.nth_count`, and p, prime(p) - p + 1 and p(p+1) - prime(p) (at most 84229) are shown
-- prime by trial division. The set of pairs is finite (both entries are at most n), so one witness gives 0 < a n.
-- The trial-division test and the prime-count pinning are adapted from @mkahugu's earlier proofs.

namespace OMA.A235682H1

open OMA.S_oeis_a235682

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

/-- The three primality conditions on p. -/
def good (p : ℕ) : Prop := p.Prime ∧ (pr p - p + 1).Prime ∧ (p * (p + 1) - pr p).Prime

theorem good_of {p q : ℕ} (hq : isPr q = true) (hc : seg q = p - 1)
    (h : (isPr p && isPr (q - p + 1) && isPr (p * (p + 1) - q)) = true) : good p := by
  simp only [Bool.and_eq_true] at h
  rw [good, pr_eq hq hc]
  exact ⟨isPr_sound h.1.1, isPr_sound h.1.2, isPr_sound h.2⟩

/-- The values of p used by the witnesses. -/
def goodP (p : ℕ) : Bool := p == 41 || p == 61 || p == 71 || p == 89 || p == 271 || p == 281 || p == 293

theorem good_of_goodP {p : ℕ} (h : goodP p = true) : good p := by
  simp only [goodP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact good_of (q := 179) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 283) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 353) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 461) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 1741) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 1823) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of (q := 1913) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
def ok (n k : ℕ) : Bool := decide (0 < k) && decide (k + 2 < n) && goodP (tot k + tot (n - k) / 2 + 1)

theorem P_of_ok {n k : ℕ} (h : ok n k = true) : P n k (n - k) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hg := good_of_goodP h3
  rw [tot_eq, tot_eq] at hg
  exact ⟨by omega, h1, by omega, hg⟩

/-- Entry `i` of a packed witness literal (10 bits per entry). -/
def wl (L i : ℕ) : ℕ := (L >>> (10 * i)) % 1024

/-- Checks the witnesses in `L` for `b ≤ n < b + c`. -/
def chk (b L c : ℕ) : Bool := (List.range c).all fun i => ok (b + i) (wl L i)

theorem chk_sound {b L c : ℕ} (h : chk b L c = true) (n : ℕ) (h1 : b ≤ n) (h2 : n < b + c) :
    ok n (wl L (n - b)) = true := by
  have := List.all_eq_true.1 h (n - b) (List.mem_range.2 (by omega))
  rwa [show b + (n - b) = n by omega] at this

def L0 : ℕ :=
  78446093816234297265027946272267632441641904887244522844518191952265954954536875934012391989623051589269102952632164803596233922088059401327564138965658535810590649169733064677051097600214867277907070005502021272536419554378148421187951628

def L1 : ℕ :=
  65518002594392486180247170259036996515082726247981049328665121930335174858217801259516315633472509882626682575961020003000437776611809151550524673993128517338049672423601381275332426271869758811304736266282464723437652452095116605201086475

def L2 : ℕ :=
  234607057702275584655654901195571096790218405389991477059898838441579297803444784280234429931477711690636717894953831556907159476381962383004521866205770320635643321211113021555093753474182408197298005588469461310411808514404884338279723029

def L3 : ℕ :=
  78223723617647991220175153272044104870746102282291293958632485355722882468468738168466624405235506043674910661891925647722391180249296609092132263453230085490361354094100186409056991471462417911717625339260995267232950004552230550925008909

def L4 : ℕ :=
  144676585691434047365174844447395228035025002449378578852158495514294893899449192060148793768644227928451529502240054168476973616577543070783549287462344802638401134600944029826676654117160361957215022919821802705858018481828687690335303785

def L5 : ℕ :=
  390812399147112838203168131369838457256772793619783700788926126978351205396927677533493502901215363257916201899941632115453410919756455219746082683386306824875274536036172354261347760460031165806819840670005699892904392111645295806057070603

def L6 : ℕ :=
  658691266493679969765268014336596240028365815563391911982131802641026980926112283031991258518964233968087704942896928732856226124129174222652037662807331084511254066936329839822822440211042200629975962030539555142277385903882121904888275135

def L7 : ℕ :=
  2358209852494722326696962559456519152528816583021692115616395994637985470239920432823557130001489422705238509731877931267345725856372395919107635188175246688442299049769092452786473063626456219717398033037577508516543843424163676729562502620

def L8 : ℕ :=
  97994067283289423208687528588459063221711953292635111915500553339001065922993233759156190979311465491473225349678718414628665580383526506797343684902505602994265132671477938579716346397730449865879276821071088085142651914866335252468561047

def L9 : ℕ :=
  2605658171410814784913224050292649482675597311521241364340200795956182757923184935673238327077141929391444150505030274405117337011905377469178196058707568810692753636437221835710064397657192642567149654010620551440938750324730324800197031952

def L10 : ℕ :=
  794694267975307645910590695917323466231708435292452041504770761367297117766246142306550970777197456176405500262699470545166581837706523796728939972601171069897648421817220548734380038672574224544629129501297317288201768715987498240619161667

def L11 : ℕ :=
  197718152367214179429725494423612930508997907219317716082233915763506465179271872350749875710630606144661553

theorem ch0 : chk 85 L0 80 = true := by decide +kernel
theorem ch1 : chk 165 L1 80 = true := by decide +kernel
theorem ch2 : chk 245 L2 80 = true := by decide +kernel
theorem ch3 : chk 325 L3 80 = true := by decide +kernel
theorem ch4 : chk 405 L4 80 = true := by decide +kernel
theorem ch5 : chk 485 L5 80 = true := by decide +kernel
theorem ch6 : chk 565 L6 80 = true := by decide +kernel
theorem ch7 : chk 645 L7 80 = true := by decide +kernel
theorem ch8 : chk 725 L8 80 = true := by decide +kernel
theorem ch9 : chk 805 L9 80 = true := by decide +kernel
theorem ch10 : chk 885 L10 80 = true := by decide +kernel
theorem ch11 : chk 965 L11 36 = true := by decide +kernel

theorem exists_ok (n : ℕ) (h1 : 84 < n) (h2 : n ≤ 1000) : ∃ k, ok n k = true := by
  by_cases c0 : n < 165
  · exact ⟨_, chk_sound ch0 n (by omega) (by omega)⟩
  by_cases c1 : n < 245
  · exact ⟨_, chk_sound ch1 n (by omega) (by omega)⟩
  by_cases c2 : n < 325
  · exact ⟨_, chk_sound ch2 n (by omega) (by omega)⟩
  by_cases c3 : n < 405
  · exact ⟨_, chk_sound ch3 n (by omega) (by omega)⟩
  by_cases c4 : n < 485
  · exact ⟨_, chk_sound ch4 n (by omega) (by omega)⟩
  by_cases c5 : n < 565
  · exact ⟨_, chk_sound ch5 n (by omega) (by omega)⟩
  by_cases c6 : n < 645
  · exact ⟨_, chk_sound ch6 n (by omega) (by omega)⟩
  by_cases c7 : n < 725
  · exact ⟨_, chk_sound ch7 n (by omega) (by omega)⟩
  by_cases c8 : n < 805
  · exact ⟨_, chk_sound ch8 n (by omega) (by omega)⟩
  by_cases c9 : n < 885
  · exact ⟨_, chk_sound ch9 n (by omega) (by omega)⟩
  by_cases c10 : n < 965
  · exact ⟨_, chk_sound ch10 n (by omega) (by omega)⟩
  exact ⟨_, chk_sound ch11 n (by omega) (by omega)⟩

theorem finite (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  intro t ht
  have := ht.1
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end OMA.A235682H1

theorem OMA.solution : OMA.R_oeis_a235682_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := OMA.A235682H1.exists_ok n h1 h2
  rw [OMA.S_oeis_a235682.a, Set.ncard_pos (OMA.A235682H1.finite n)]
  exact ⟨(k, n - k), OMA.A235682H1.P_of_ok hk⟩

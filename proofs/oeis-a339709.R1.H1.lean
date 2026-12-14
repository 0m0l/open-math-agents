import OMAReductions.R_oeis_a339709_R1

namespace A339709Cert

def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range (Nat.sqrt n + 1)).all
      (fun d => decide (d < 2) || decide (n % d ≠ 0))

theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hdn hdiv
  have hmem : d ∈ List.range (Nat.sqrt n + 1) := List.mem_range.mpr (by omega)
  rcases h.2 d hmem with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)

theorem primeB_complete {n : ℕ} (hn : n.Prime) : primeB n = true := by
  have h := Nat.prime_def_le_sqrt.mp hn
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨h.1, ?_⟩
  intro d hd
  by_cases hd2 : d < 2
  · exact Or.inl hd2
  · refine Or.inr ?_
    intro hmod
    have hds : d ≤ Nat.sqrt n := by
      have := List.mem_range.mp hd
      omega
    exact h.2 d (by omega) hds (Nat.dvd_of_mod_eq_zero hmod)

theorem primeB_iff {n : ℕ} : primeB n = true ↔ n.Prime :=
  ⟨primeB_sound, primeB_complete⟩

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem smallPrimes_prime {q : ℕ} (hq : q ∈ smallPrimes) : q.Prime := by
  have h : smallPrimes.all primeB = true := by decide +kernel
  exact primeB_sound ((List.all_eq_true.mp h) q hq)

theorem smallPrimes_complete {q : ℕ} (hq : q.Prime) (hb : q ≤ 100) :
    q ∈ smallPrimes := by
  have h : ∀ q : Fin 101, primeB q.val = true → q.val ∈ smallPrimes := by decide +kernel
  exact h ⟨q, by omega⟩ (primeB_complete hq)

def semiB (n : ℕ) : Bool :=
  smallPrimes.any fun q => decide (n % q = 0) && primeB (n / q)

theorem semiB_sound {n : ℕ} (h : semiB n = true) :
    ArithmeticFunction.cardFactors n = 2 := by
  simp only [semiB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, hq, hmod, hp⟩ := h
  have hprime : q.Prime := smallPrimes_prime hq
  have hquot : (n / q).Prime := primeB_sound hp
  have hdiv : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have heq : q * (n / q) = n := Nat.mul_div_cancel' hdiv
  rw [← heq, ArithmeticFunction.cardFactors_mul hprime.ne_zero hquot.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hprime,
    ArithmeticFunction.cardFactors_apply_prime hquot]

theorem semiB_of_factors {n q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hprod : q * r = n) (hn : n ≤ 10000) : semiB n = true := by
  have hbound : q ≤ 100 := by
    by_contra h
    have hq101 : 101 ≤ q := by omega
    have hr101 : 101 ≤ r := le_trans hq101 hqr
    have hmul : 101 * 101 ≤ q * r := Nat.mul_le_mul hq101 hr101
    omega
  have hmod : n % q = 0 := Nat.mod_eq_zero_of_dvd ⟨r, hprod.symm⟩
  have hquot : n / q = r := by rw [← hprod, Nat.mul_div_cancel_left _ hq.pos]
  simp only [semiB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨q, smallPrimes_complete hq hbound, hmod, ?_⟩
  rw [hquot]
  exact primeB_complete hr

theorem semiB_complete {n : ℕ} (hn : n ≤ 10000)
    (h : ArithmeticFunction.cardFactors n = 2) : semiB n = true := by
  have hn0 : n ≠ 0 := by
    intro hz
    rw [hz, ArithmeticFunction.cardFactors_zero] at h
    omega
  have hlen : n.primeFactorsList.length = 2 := h
  obtain ⟨q, r, hqr⟩ := List.length_eq_two.mp hlen
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hqr]; simp)
  have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hqr]; simp)
  have hprod : q * r = n := by simpa [hqr] using Nat.prod_primeFactorsList hn0
  rcases le_total q r with hle | hle
  · exact semiB_of_factors hq hr hle hprod hn
  · exact semiB_of_factors hr hq hle (by simpa [Nat.mul_comm] using hprod) hn

theorem semiB_iff {n : ℕ} (hn : n ≤ 10000) :
    semiB n = true ↔ ArithmeticFunction.cardFactors n = 2 :=
  ⟨semiB_sound, semiB_complete hn⟩

def semiBits : Nat := 8313942138524115720961867665851289983446417790881366330992325509418562172963131012791973978881675680860899274785362472964956676374974345491543277213022511333215406298088876784251249899327231937425164867684029579002718008581178951845729083026580628628057244789307073545023367582208206824415076946890086580214982271183232929885922352643502999390244951256851469912144125981269390249627934517269367450874844750949608060243874552966970042612361005128514166788714428568763888767852714963326557612543473926325935695803723420941743586454941391909492287567248154328452679144746659983963751889955518210976179379284180468902683501518444306525256315097301360493963172135839444634857807636245378260632393377655191808283383156984152480677348284678321690865865297381588138137575484686346655193284693411505832541807059041568444672395750760239363971047428229587354067913401157647014461566266369117557512313231775472465285636067672823515135458708157931421747688434721184484080234943844076020351468123888033976299442099872421394868360251430145812361918539511877742470712261865431892469732178869509417431262760756777608658528219880150054742453223600571317919063153868013782727139583214133707280714327274884036845376168039324943343555419089545255016222630536637983608201290695094489690601859022105749420364521259470255432623520730955580994029213597033968066782088802766660687734954728039719341325410775153222787729850431365775235821701432648617841451092096613847821606721317404698874846476280295936598984494970250519960786829903080352009097418296148262110099113381341601530551001687588083066720267835468549663156779681725067605324850256040803228915487820295383381185116711325706564246001787742758502922720466274460914646972643146268833272607633269661309628327538328217608464563539247565311712334588808386487441978078969156067954456285013090647072772877651504733703551155565133357985519530357094736502723923541557626382271232674561773909619812585456797328662087948617773682683981473900529104411109311415185665108854501388611079456601672413349087097759053045029867700606547695156023727824172862329879891331708257675625374614083513586273137614453412812477533999332283604300426141393296416771298701037140723335368603416377448796524804334637563524337800269641537544744914951103372848942289199323280818935869703720466163936035536595999480847765976560506963185838600187327442722214627970961315537853855221690534771792624085444403774445402828936180470786878361787831280948216562104831266469792120294161798740588754811684343192798599997726838277262978217358963810573297283939870416306392520052211633694147727643193263978450515705907333497921456668687891488269021690542998378904652056381610240878818935812630995893188844735262245231670603631329988390671070622477912850583863845536968836170023079237240189445220105112920334210080011112089676928296432164833875365136484175714331560242230763261676778730754139769413649813346345244209207945377804809994608655372030480940058945702067793693510814973065280928947638927537769348860589778449589126736

def semiFlag (n : Nat) : Bool := decide (semiBits / 2 ^ n % 2 = 1)

def candidates : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

def hitCount (N : Nat) : Nat :=
  (candidates.filter fun p => decide (p < N) && semiFlag (N - p)).length

def smallCount (N : ℕ) : ℕ :=
  ((List.range N).filter fun p =>
    primeB p && decide (p ≠ 2) && semiB (N - p)).length

theorem smallCount_eq {N : ℕ} (hN : N ≤ 10000) :
    smallCount N = OMA.S_oeis_a339709.dec N := by
  have hset :
      ((List.range N).filter fun p =>
        primeB p && decide (p ≠ 2) && semiB (N - p)).toFinset =
      (Finset.range N).filter (fun p : ℕ =>
        p.Prime ∧ p ≠ 2 ∧ ArithmeticFunction.cardFactors (N - p) = 2) := by
    ext p
    have hsub : N - p ≤ 10000 := (Nat.sub_le N p).trans hN
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, primeB_iff, semiB_iff hsub, and_assoc]
  unfold smallCount OMA.S_oeis_a339709.dec
  rw [← List.toFinset_card_of_nodup ((List.nodup_range (n := N)).filter _), hset]

def enough (k : Nat) : Bool := decide (k < 106) || decide (13 ≤ hitCount (2 * k))

def countBlock (b : Nat) : Bool := (List.range 500).all (fun i => enough (500 * b + i + 1))

def semiBlock (b : Nat) : Bool := (List.range 500).all (fun i => !semiFlag (500 * b + i) || semiB (500 * b + i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_0 : countBlock 0 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_1 : countBlock 1 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_2 : countBlock 2 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_3 : countBlock 3 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_4 : countBlock 4 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_5 : countBlock 5 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_6 : countBlock 6 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_7 : countBlock 7 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_8 : countBlock 8 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem countBlock_9 : countBlock 9 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_0 : semiBlock 0 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_1 : semiBlock 1 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_2 : semiBlock 2 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_3 : semiBlock 3 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_4 : semiBlock 4 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_5 : semiBlock 5 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_6 : semiBlock 6 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_7 : semiBlock 7 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_8 : semiBlock 8 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_9 : semiBlock 9 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_10 : semiBlock 10 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_11 : semiBlock 11 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_12 : semiBlock 12 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_13 : semiBlock 13 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_14 : semiBlock 14 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_15 : semiBlock 15 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_16 : semiBlock 16 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_17 : semiBlock 17 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_18 : semiBlock 18 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_19 : semiBlock 19 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem semiBlock_20 : semiBlock 20 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem smallCheck : (List.range 106).all (fun k => decide (smallCount (2 * k) ≠ 12)) = true := by
  decide +kernel

theorem candidates_nodup : candidates.Nodup := by decide

theorem candidates_good {p : ℕ} (hp : p ∈ candidates) : p.Prime ∧ p ≠ 2 := by
  have h : candidates.all (fun q => primeB q && decide (q ≠ 2)) = true := by
    decide +kernel
  have hp' := List.all_eq_true.mp h p hp
  rcases Bool.and_eq_true_iff.mp hp' with ⟨hprime, htwo⟩
  exact ⟨primeB_sound hprime, of_decide_eq_true htwo⟩

theorem countBlocks (b : Fin 10) : countBlock b.val = true := by
  rcases b with ⟨b, hb⟩
  interval_cases b
  · exact countBlock_0
  · exact countBlock_1
  · exact countBlock_2
  · exact countBlock_3
  · exact countBlock_4
  · exact countBlock_5
  · exact countBlock_6
  · exact countBlock_7
  · exact countBlock_8
  · exact countBlock_9

theorem semiBlocks (b : Fin 21) : semiBlock b.val = true := by
  rcases b with ⟨b, hb⟩
  interval_cases b
  · exact semiBlock_0
  · exact semiBlock_1
  · exact semiBlock_2
  · exact semiBlock_3
  · exact semiBlock_4
  · exact semiBlock_5
  · exact semiBlock_6
  · exact semiBlock_7
  · exact semiBlock_8
  · exact semiBlock_9
  · exact semiBlock_10
  · exact semiBlock_11
  · exact semiBlock_12
  · exact semiBlock_13
  · exact semiBlock_14
  · exact semiBlock_15
  · exact semiBlock_16
  · exact semiBlock_17
  · exact semiBlock_18
  · exact semiBlock_19
  · exact semiBlock_20

theorem countCheck {k : ℕ} (hk : 0 < k) (hmax : k ≤ 5000) :
    enough k = true := by
  have hb := countBlocks ⟨(k - 1) / 500, by omega⟩
  have hi : (k - 1) % 500 ∈ List.range 500 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hc := List.all_eq_true.mp hb ((k - 1) % 500) hi
  have he : 500 * ((k - 1) / 500) + (k - 1) % 500 + 1 = k := by omega
  simpa only [he] using hc

theorem semiFlag_sound {n : ℕ} (hn : n ≤ 10000) (h : semiFlag n = true) :
    ArithmeticFunction.cardFactors n = 2 := by
  apply semiB_sound
  have hb := semiBlocks ⟨n / 500, by omega⟩
  have hi : n % 500 ∈ List.range 500 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hc := List.all_eq_true.mp hb (n % 500) hi
  have he : 500 * (n / 500) + n % 500 = n := by omega
  simpa [he, h] using hc

theorem hitCount_le {N : ℕ} (hN : N ≤ 10000) :
    hitCount N ≤ OMA.S_oeis_a339709.dec N := by
  let L := candidates.filter fun p => decide (p < N) && semiFlag (N - p)
  have hn : L.Nodup := candidates_nodup.filter _
  have hs : L.toFinset ⊆ (Finset.range N).filter (fun p : ℕ =>
      p.Prime ∧ p ≠ 2 ∧ ArithmeticFunction.cardFactors (N - p) = 2) := by
    intro p hp
    have hm : p ∈ L := List.mem_toFinset.mp hp
    rcases List.mem_filter.mp hm with ⟨hc, hf⟩
    rcases Bool.and_eq_true_iff.mp hf with ⟨hlt, hsemi⟩
    have hpN : p < N := of_decide_eq_true hlt
    have hgood := candidates_good hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN,
      hgood.1, hgood.2, semiFlag_sound ((Nat.sub_le N p).trans hN) hsemi⟩
  calc
    hitCount N = L.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ OMA.S_oeis_a339709.dec N := Finset.card_le_card hs

end A339709Cert

open A339709Cert

theorem OMA.solution : OMA.R_oeis_a339709_R1.H1 := by
  intro k hk hkmax
  by_cases hsmall : k < 106
  · have hc := List.all_eq_true.mp smallCheck k (List.mem_range.mpr hsmall)
    have hne : smallCount (2 * k) ≠ 12 := of_decide_eq_true hc
    rw [smallCount_eq (N := 2 * k) (by omega)] at hne
    exact hne
  · have hc := countCheck hk hkmax
    have hlo : 13 ≤ hitCount (2 * k) := by simpa [enough, hsmall] using hc
    have hle := hitCount_le (N := 2 * k) (by omega)
    omega

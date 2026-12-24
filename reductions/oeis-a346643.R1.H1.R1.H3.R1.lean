import OMAReductions.R_oeis_a346643_R1_H1_R1

-- Reduction oeis-a346643.R1.H1.R1.H3.R1 of A346643 (odd n > 10^6)
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A346643
-- Source: reductions/oeis-a348890.R2.lean (coprime-shift pigeonhole reduction)

/-!
For every odd `n > 10^6`, a `280`-row shift table indexed by `(n % 560) / 2` gives ten
shifts `s = 3*y^4 + 4*z^4 ≤ 999600` avoiding `5` and `7`, leaving `n - s = 2^k * m`
with `k ∈ {0, 1}` and `m % 8 ∈ {1, 3}`, and pairwise distinct modulo each of the nine
primes `13, 23, 29, 31, 37, 47, 53, 61, 71`. By pigeonhole, some shift leaves `m` free
of all prime factors congruent to `5` or `7` modulo `8` up to `71`.

Continuing this sieve up to the cube root leaves only the obstruction of two distinct
primes `71 < p < q`, both congruent to `5` or `7` modulo `8`, with `n < p^3`, multiplying
a smaller odd factor `u < p` free of all such primes.
-/

namespace OMA.R_oeis_a346643_R1_H1_R1_H3_R1

open Finset

private theorem odd_mod8_of_clear :
    ∀ u : ℕ, u % 2 = 1 →
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ u) →
      u % 8 = 1 ∨ u % 8 = 3 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hodd clear
    by_cases hu1 : u = 1
    · exact Or.inl (by omega)
    have hu2 : 2 ≤ u := by omega
    let p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ u := Nat.minFac_dvd u
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with hp2 | ho
      · exfalso
        have : 2 ∣ u := by rw [← hp2]; exact hpdvd
        omega
      · exact ho
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by
      by_contra hnot
      have hbad : p % 8 = 5 ∨ p % 8 = 7 := by omega
      exact clear p hp hbad hpdvd
    obtain ⟨q, hq⟩ := hpdvd
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_lt : q < u := by
      have := hp.two_le
      nlinarith
    have hq_odd : q % 2 = 1 := by
      have hm := congrArg (fun x => x % 2) hq
      rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod] at hm
      omega
    have hq8 := ih q hq_lt hq_odd (fun t ht h8 hd =>
      clear t ht h8 (by rw [hq]; exact dvd_mul_of_dvd_right hd p))
    have hm := congrArg (fun x => x % 8) hq
    rw [Nat.mul_mod] at hm
    rcases hp8 with p1 | p3 <;> rcases hq8 with q1 | q3
    · rw [p1, q1] at hm; exact Or.inl (by omega)
    · rw [p1, q3] at hm; exact Or.inr (by omega)
    · rw [p3, q1] at hm; exact Or.inr (by omega)
    · rw [p3, q3] at hm; exact Or.inl (by omega)

private theorem badfactor (l : ℕ) (res : l % 8 = 5 ∨ l % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q ∣ l := by
  by_contra hno
  push Not at hno
  have hodd : l % 2 = 1 := by rcases res with h | h <;> omega
  have h8 := odd_mod8_of_clear l hodd (fun q hq hbad => hno q hq hbad)
  rcases res with h | h <;> rcases h8 with g | g <;> omega

private theorem even_fact_of_clear {m : ℕ}
    (clear : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ m) :
    ∀ p : ℕ, p.Prime → p ^ 2 ≤ m → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p) := by
  intro p hp _ h8
  rw [Nat.factorization_eq_zero_of_not_dvd (clear p hp h8)]
  exact ⟨0, rfl⟩

private theorem even_fact_of_sq_mul {p u : ℕ}
    (hp : p.Prime) (hu_pos : 0 < u) (hu_lt : u < p)
    (hclear : ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u) :
    ∀ t : ℕ, t.Prime → t ^ 2 ≤ p * (p * u) → (t % 8 = 5 ∨ t % 8 = 7) →
      Even ((p * (p * u)).factorization t) := by
  intro t ht _ h8
  by_cases htp : t = p
  · subst t
    have hpu : ¬ p ∣ u := fun hd => by have := Nat.le_of_dvd hu_pos hd; omega
    have hmul : p * (p * u) = p ^ 2 * u := by ring
    rw [hmul, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (Nat.ne_of_gt hu_pos),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
    exact even_two
  · have hnd1 : ¬ t ∣ p := fun hd => htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp hd)
    have hnd2 : ¬ t ∣ u := hclear t ht h8
    have hnd : ¬ t ∣ p * (p * u) := by
      intro hd
      rcases ht.dvd_mul.mp hd with h1 | h2
      · exact hnd1 h1
      · rcases ht.dvd_mul.mp h2 with h21 | h22
        · exact hnd1 h21
        · exact hnd2 h22
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact ⟨0, rfl⟩

private theorem foldl_all {α : Type} (pred : ℕ → α → Bool) (l : List α) (start : ℕ) (b : Bool)
    (h : (l.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (b, start)).1 = true) :
    ∀ i (_hi : i < l.length), pred (start + i) l[i] = true := by
  induction l generalizing start b with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    have hb : (b && pred start a) = true := by
      have aux : ∀ (l' : List α) (s : ℕ) (c : Bool),
          (l'.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (c, s)).1 = true → c = true := by
        intro l'
        induction l' with
        | nil => intro s c hc; exact hc
        | cons x xs ihx =>
          intro s c hc
          simp only [List.foldl_cons] at hc
          have := ihx (s + 1) (c && pred s x) hc
          simp only [Bool.and_eq_true] at this
          exact this.1
      exact aux as (start + 1) (b && pred start a) h
    simp only [Bool.and_eq_true] at hb
    intro i hi
    cases i with
    | zero => simpa using hb.2
    | succ i =>
      have := ih (start + 1) (b && pred start a) h i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem mod16_norm (v : ℕ)
    (h : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6) :
    ∃ k m : ℕ, v = 2 ^ k * m ∧ (m % 8 = 1 ∨ m % 8 = 3) ∧ m ∣ v := by
  rcases h with h | h | h | h
  · exact ⟨0, v, by ring, Or.inl h, dvd_refl v⟩
  · exact ⟨0, v, by ring, Or.inr h, dvd_refl v⟩
  · exact ⟨1, v / 2, by omega, Or.inl (by omega), ⟨2, by omega⟩⟩
  · exact ⟨1, v / 2, by omega, Or.inr (by omega), ⟨2, by omega⟩⟩

private theorem dvd_sub_mod_eq {n si sj q : ℕ} (_hi : si ≤ n) (hj : sj ≤ n)
    (hij : si < sj) (hdi : q ∣ n - si) (hdj : q ∣ n - sj) :
    si % q = sj % q := by
  have dd : q ∣ (n - si) - (n - sj) := Nat.dvd_sub hdi hdj
  have heq : (n - si) - (n - sj) = sj - si := by omega
  rw [heq] at dd
  have hmod : (sj - si) % q = 0 := Nat.mod_eq_zero_of_dvd dd
  have hsplit : sj = (sj - si) + si := by omega
  conv_rhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

private theorem dvd_sub_imp_mod_eq {n s q : ℕ} (hs : s ≤ n) (hd : q ∣ n - s) :
    n % q = s % q := by
  have hmod : (n - s) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hsplit : n = (n - s) + s := by omega
  conv_lhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem table560 (idx : ℕ) (hidx : idx < 280) :
    let c := 2 * idx + 1
    ∃ y z : ℕ → ℕ,
      (∀ j < 10,
        let s := 3 * (y j) ^ 4 + 4 * (z j) ^ 4
        let v := c + 999600 - s
        s ≤ 999600 ∧ c % 5 ≠ s % 5 ∧ c % 7 ≠ s % 7 ∧
          (v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6)) ∧
      (∀ j < 10, ∀ i < j,
        let si := 3 * (y i) ^ 4 + 4 * (z i) ^ 4
        let sj := 3 * (y j) ^ 4 + 4 * (z j) ^ 4
        si < sj ∧ si % 13 ≠ sj % 13 ∧ si % 23 ≠ sj % 23 ∧ si % 29 ≠ sj % 29 ∧
          si % 31 ≠ sj % 31 ∧ si % 37 ≠ sj % 37 ∧ si % 47 ≠ sj % 47 ∧
          si % 53 ≠ sj % 53 ∧ si % 61 ≠ sj % 61 ∧ si % 71 ≠ sj % 71) := by
  let rows : List ℕ := [
      812113243419821303707411415238, 188813283742931799391835596810,
      29285737428859671581112218631, 616866699415751583604781783072,
      697489298377495851674178198531, 188196228639959300811256103180,
      536627098024739255801204604961, 149373250352015215565547602210,
      30506790176811806185012666570, 109725150977000567242729259204,
      813662167174651846829601205573, 842619393870894580487183247392,
      848092231353248583839013412867, 812880059154319735617784987980,
      843335218304556833426475496557, 225832909114373731627487502368,
      188812705545248720165037027392, 886547023870196426127844577282,
      811663894833899484155047062694, 149160406137361288657841061924,
      697734055600119420572785642499, 188273902126177714971789819914,
      464526334978668995953761034272, 225832909114164323172101881888,
      109792402913031806170412879876, 188196150939967419337411002560,
      832631243910256571385836306472, 149365418434301713144948818214,
      812862628604838389411432543560, 109120830383823780989559439364,
      620428702616597381560664424739, 842476438307210668974928986210,
      188196150939967419337411002560, 815345535930791994860398247938,
      149417957626119414562405326859, 543038119090715916006878056480,
      541730603212056018204843059335, 797867108084572305902631387328,
      381943398457707019079400007840, 846969179590777605710059640992,
      188196228639959300811256103180, 188812705029375441207432325186,
      832685901188285945530811656199, 225832767097148929659656972320,
      147343438025966637369418645511, 29892656068113406493158545472,
      464755324249500950388569904160, 773077142581422434062870872170,
      812880059154319735617784987980, 186332282250429329103214936068,
      813816246232609985079764069701, 852525617530164170890930141546,
      882679743972907798457740296289, 812870108833134285227674370050,
      848812867763599768582296417635, 225832840640059738940166674464,
      188273902126177714971789819914, 188196150939967419337411002560,
      808595458757019695209415813125, 846971151326378431433633206432,
      871997271845554395740924546081, 188273524113827312197607368768,
      832271191410549708052314302573, 540344265942611105803208665322,
      109120830383823780989559439364, 812112938753751966691010746560,
      885834862635726878135558635552, 225832897239412785925087993888,
      814119223357907058946981506117, 30202145865065042244607680518,
      543030865244118164733191165037, 149365569550029164909173317984,
      797867108084572305902631387328, 815285826679472425992695644162,
      26329215624730917403631061191, 775770910357506964417870733664,
      776294336780591501962883740867, 188273300590028545956346527756,
      225678096750557884242866836704, 693464614426494407832028614816,
      29892656068113406493158545472, 188812703108538333827596103872,
      29285737524207420218650429447, 698418797455167528281307523244,
      462526078244952504412343905287, 188196150939967419337411002560,
      840136185848407718828249758048, 384286731214451669902396063910,
      812870108833134285227674370050, 874764539537666192783578562564,
      26702167376821258502278514918, 149235444824471808300825477600,
      769437244929452648375561235553, 812880059154319735618118107468,
      848208404187476942957971676257, 225832897236976400092887291936,
      188273524113827312197607368768, 30486942197643923932882272448,
      29155229128836630948291810637, 228311275537549257892430258344,
      29293508258745916299293398208, 886544678710269587409932069056,
      752729781630278836889676127264, 699011168881693822391706298532,
      30202145865065042244607680518, 812113243419821303707411415238,
      885939892281459015971458351210, 842327036745760114410180876320,
      29259189628167956135761065121, 30278858282832620296236701826,
      843851567888978133795645784292, 148621308142312638435912286436,
      188273300590028545956346527756, 30506790176811806185012666570,
      187034222998653033383632994305, 693464671094892147352254185570,
      188886713469144926708459125836, 188196152930403016796610244672,
      225907496384208895040813044768, 847048968694881240009972943014,
      188196150939967419337411002560, 188812705545248720165037027392,
      883066422616133091020068192267, 844495646742936416852440686624,
      461971105511658970717862505477, 30484599555629897241267142858,
      843849852287661762884559549800, 149365569550020157840912908454,
      812880059154319735618118107468, 109792402913031806170412879876,
      808400855398802036981799857386, 149373250478902296683198318632,
      871613022737753747834311548931, 812732575346572833931571767744,
      769051477239975660946699884705, 842019766659753981223496951840,
      886544678710269587409932069056, 188196150939967419337411002560,
      814139774911874737480569956359, 226047880111852373094757990498,
      793030237128787552493391323139, 188813283742931799391835596810,
      848724540843556511651186704422, 616866699415751583604781783072,
      30278858282832620296236701826, 188196228639959300811256103180,
      652907481581400711229685767200, 149373250352015215565547602210,
      871538392960923941294413578411, 109725150977000567242729259204,
      464448201063951438452477958176, 842619393870894580487183247392,
      188196152930403016796610244672, 812880059154319735617784987980,
      26484519375670545167904943396, 225832909114373731627487502368,
      766986683708654397585632957632, 886547023870196426127844577282,
      614235166596124747774985081888, 149160406137361288657841061924,
      30484599555629897241267142858, 188273902126177714971789819914,
      832638197594865676359786670370, 225832909114164323172101881888,
      29001686068048290150630929603, 188196150939967419337411002560,
      148929423377607539858368266273, 149365418434301713144948818214,
      812732575346572833931571767744, 109120830383823780989559439364,
      187755874048765392691592724481, 842476438307210668974928986210,
      871997271845554395740924546081, 815345535930791994860398247938,
      464602797861624623727793779757, 543038119090715916006878056480,
      188813283742931799391835596810, 797867108084572305902631387328,
      28692934136958389070221901856, 846969179590777605710059640992,
      737917540334388289111143418882, 188812705029375441207432325186,
      847504660676319674801609356320, 225832767097148929659656972320,
      109725150977000567242729259204, 29892656068113406493158545472,
      581341712624919641449744934944, 773077142581422434062870872170,
      812862704383492384575711261861, 186332282250429329103214936068,
      464603857148678695579998598245, 852525617530164170890930141546,
      886547023870196426127844577282, 812870108833134285227674370050,
      26329405811675354759620996386, 225832840640059738940166674464,
      771987411375130005150786500005, 188196150939967419337411002560,
      850992616653029784464319222816, 846971151326378431433633206432,
      188196150939967419337411002560, 188273524113827312197607368768,
      814139774912365377675141059591, 540344265942611105803208665322,
      792384852989217231222829231203, 812112938753751966691010746560,
      464526927714118881275925397605, 225832897239412785925087993888,
      815345535930791994860398247938, 30202145865065042244607680518,
      847456401543753116221826105349, 149365569550029164909173317984,
      734201451726954678599427299330, 815285826679472425992695644162,
      385827055839022990634100307104, 775770910357506964417870733664,
      188812705029375441207432325186, 188273300590028545956346527756,
      698987826087712512780781552874, 693464614426494407832028614816,
      880203929477721885232537703745, 188812703108538333827596103872,
      843851567888978133795645784292, 698418797455167528281307523244,
      186332282250429329103214936068, 188196150939967419337411002560,
      875788862664385604825383213088, 384286731214451669902396063910,
      772021261551343503745683199077, 874764539537666192783578562564,
      831960441300701007127031952612, 149235444824471808300825477600,
      188196150939967419337411002560, 812880059154319735618118107468,
      806389200362053282164219319299, 225832897236976400092887291936,
      464330297563577767954056609856, 30486942197643923932882272448,
      225832767097219067448405501984, 228311275537549257892430258344,
      812112938753751966691010746560, 886544678710269587409932069056,
      29285785959937132691622963207, 699011168881693822391706298532,
      792384557916948109854484139011, 812113243419821303707411415238,
      306589008578070062820984263840, 842327036745760114410180876320,
      815285826679472425992695644162, 30278858282832620296236701826,
      29285737524207420218650429447, 148621308142312638435912286436,
      848282716404507653930407300099, 30506790176811806185012666570,
      543675764963001597961392397472, 693464671094892147352254185570,
      188812703108538333827596103872, 188196152930403016796610244672,
      811663895019356069256674751850, 847048968694881240009972943014,
      792958102980769599595071149153, 188812705545248720165037027392,
      771761904481616801908248321125, 844495646742936416852440686624,
      874764539537666192783578562564, 30484599555629897241267142858,
      755769005683509440683506144288, 149365569550020157840912908454,
      797452225092758745220072548544, 109792402913031806170412879876,
      833869255866507948614370825248, 149373250478902296683198318632,
      30486942197643923932882272448, 812732575346572833931571767744,
      885541853716647016280395944965, 842019766659753981223496951840,
      697711312099235756823551579331, 188196150939967419337411002560,
      302655998571087004872502055072, 226047880111852373094757990498]
  let okRow : ℕ → ℕ → Bool := fun i0 r =>
    let c := 2 * i0 + 1
    let y := fun j : ℕ => (r >>> (10 * j)) % 32
    let z := fun j : ℕ => (r >>> (10 * j + 5)) % 32
    let S := fun j : ℕ => 3 * (y j) ^ 4 + 4 * (z j) ^ 4
    (List.range 10).all fun j =>
      let s := S j
      let u := (c + 999600 - s) % 16
      decide (s ≤ 999600 ∧ c % 5 ≠ s % 5 ∧ c % 7 ≠ s % 7 ∧
        (u % 8 = 1 ∨ u % 8 = 3 ∨ u = 2 ∨ u = 6)) &&
      ((List.range j).all fun i =>
        let si := S i
        decide (si < s ∧ si % 13 ≠ s % 13 ∧ si % 23 ≠ s % 23 ∧ si % 29 ≠ s % 29 ∧
          si % 31 ≠ s % 31 ∧ si % 37 ≠ s % 37 ∧ si % 47 ≠ s % 47 ∧
          si % 53 ≠ s % 53 ∧ si % 61 ≠ s % 61 ∧ si % 71 ≠ s % 71))
  have hlen : rows.length = 280 := by decide +kernel
  have cert : (rows.foldl (fun p r => (p.1 && okRow p.2 r, p.2 + 1)) (true, 0)).1 = true := by
    decide +kernel
  have hrow := foldl_all okRow rows 0 true cert idx (by omega)
  simp only [Nat.zero_add, okRow, List.all_eq_true, List.mem_range] at hrow
  let r := rows[idx]'(by omega)
  refine ⟨fun j => (r >>> (10 * j)) % 32, fun j => (r >>> (10 * j + 5)) % 32, ?_, ?_⟩
  · intro j hj
    have hjh := hrow j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjh
    obtain ⟨hs, h5, h7, hu⟩ := hjh.1
    refine ⟨hs, h5, h7, ?_⟩
    dsimp only [r]
    omega
  · intro j hj i hi
    have hjh := hrow j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hjh
    exact hjh.2 i hi

private theorem small_bad_primes (p : ℕ) (hp : p.Prime)
    (hbad : p % 8 = 5 ∨ p % 8 = 7) (hle : p ≤ 71) :
    p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨
      p = 37 ∨ p = 47 ∨ p = 53 ∨ p = 61 ∨ p = 71 := by
  have tab : ∀ q : Fin 72, q.val.Prime → (q.val % 8 = 5 ∨ q.val % 8 = 7) →
      q.val = 5 ∨ q.val = 7 ∨ q.val = 13 ∨ q.val = 23 ∨ q.val = 29 ∨ q.val = 31 ∨
        q.val = 37 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 61 ∨ q.val = 71 := by decide
  exact tab ⟨p, by omega⟩ hp hbad

theorem sieve71 (n : ℕ) (hodd : Odd n) (big : 1000000 < n) :
    ∃ y z k m : ℕ, n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p ≤ 71 → ¬ p ∣ m := by
  have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hidx : (n % 560) / 2 < 280 := by omega
  have hc_eq : 2 * ((n % 560) / 2) + 1 = n % 560 := by omega
  obtain ⟨y, z, hval, hpair⟩ := table560 ((n % 560) / 2) hidx
  change (∀ j < 10, _) at hval
  rw [hc_eq] at hval
  let S := fun j : ℕ => 3 * (y j) ^ 4 + 4 * (z j) ^ 4
  let T : Finset ℕ := {13, 23, 29, 31, 37, 47, 53, 61, 71}
  have hcard : T.card < 10 := by decide
  by_contra hfail
  push Not at hfail
  have blocked (j : Fin 10) : ∃ q : ↥T, q.val ∣ n - S j.val := by
    obtain ⟨hs, hno5, hno7, hv⟩ := hval j.val j.isLt
    have hs' : S j.val ≤ 999600 := hs
    have hno5' : (n % 560) % 5 ≠ S j.val % 5 := hno5
    have hno7' : (n % 560) % 7 ≠ S j.val % 7 := hno7
    have h16 : (n - S j.val) % 8 = 1 ∨ (n - S j.val) % 8 = 3 ∨
        (n - S j.val) % 16 = 2 ∨ (n - S j.val) % 16 = 6 := by
      have hdiv : 1785 ≤ n / 560 := by omega
      have he : n - S j.val = (n % 560 + 999600 - S j.val) + 560 * (n / 560 - 1785) := by
        have hdm := Nat.div_add_mod n 560
        omega
      have eqd (d : ℕ) (hd : d ∣ 560) : (n - S j.val) % d = (n % 560 + 999600 - S j.val) % d := by
        rw [← Nat.mod_mod_of_dvd (n - S j.val) hd, he, Nat.add_mul_mod_self_left,
          Nat.mod_mod_of_dvd _ hd]
      rw [eqd 8 (by decide), eqd 16 (by decide)]
      exact hv
    obtain ⟨k, m, hrep, hm8, hmdvd⟩ := mod16_norm (n - S j.val) h16
    have hns : n = S j.val + 2 ^ k * m := by
      rw [← hrep]
      exact (Nat.add_sub_of_le (by omega)).symm
    obtain ⟨q, hq, hbad, hqle, hqdvd⟩ := hfail (y j.val) (z j.val) k m hns hm8
    have hqd : q ∣ n - S j.val := dvd_trans hqdvd hmdvd
    have hqmem : q ∈ T := by
      rcases small_bad_primes q hq hbad hqle with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hmod := dvd_sub_imp_mod_eq (by omega : S j.val ≤ n) hqd
        rw [Nat.mod_mod_of_dvd n (show 5 ∣ 560 by decide)] at hno5'
        exact hno5' hmod
      · exfalso
        have hmod := dvd_sub_imp_mod_eq (by omega : S j.val ≤ n) hqd
        rw [Nat.mod_mod_of_dvd n (show 7 ∣ 560 by decide)] at hno7'
        exact hno7' hmod
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
    exact ⟨⟨q, hqmem⟩, hqd⟩
  choose f hf using blocked
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
  have clash (a b : Fin 10) (hab : a < b) (hfe : f a = f b) : False := by
    have ha_d := hf a
    rw [hfe] at ha_d
    have hle_a : S a.val ≤ n := le_trans (hval a.val a.isLt).1 (by omega)
    have hle_b : S b.val ≤ n := le_trans (hval b.val b.isLt).1 (by omega)
    have hpr := hpair b.val b.isLt a.val hab
    have hme := dvd_sub_mod_eq hle_a hle_b hpr.1 ha_d (hf b)
    have hmem := (f b).property
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hq | hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hme
    · exact hpr.2.1 hme
    · exact hpr.2.2.1 hme
    · exact hpr.2.2.2.1 hme
    · exact hpr.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.2.2.2.2 hme
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h heq) (fun h => clash j i h heq.symm)

/-- Remove the least remaining prime factor congruent to 5 or 7 mod 8 at or below the cube root. -/
def H1 : Prop := ∀ n p : ℕ, Odd n → 1000000 < n →
  p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → 71 < p → p ^ 3 ≤ n →
  (∃ y z k m : ℕ, n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧ p ∣ m ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t < p → ¬ t ∣ m) →
  ∃ y z k m : ℕ, n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

/-- Above the cube root, only a product of two distinct such primes times a smaller odd factor free of them needs treatment. -/
def H2 : Prop := ∀ n p q y z k u : ℕ, Odd n → 1000000 < n →
  p.Prime → q.Prime → (p % 8 = 5 ∨ p % 8 = 7) → (q % 8 = 5 ∨ q % 8 = 7) →
  71 < p → p < q → n < p ^ 3 → 0 < u → u < p → (u % 8 = 1 ∨ u % 8 = 3) →
  (∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u) →
  n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * (p * q * u) →
  ∃ y' z' k' m : ℕ, n = 3 * y' ^ 4 + 4 * z' ^ 4 + 2 ^ k' * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H1_R1.H3 := by
  intro step pair n hodd big
  by_contra hbad
  have bound (y z k m : ℕ) (e : n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * m) : m ≤ n := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle := Nat.mul_le_mul_right m hpow
    rw [one_mul] at hle
    omega
  let S := fun b : ℕ =>
    ∃ y z k m : ℕ, n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ b → ¬ t ∣ m
  have init : S 71 := sieve71 n hodd big
  have climb (b : ℕ) : S (71 + b) := by
    induction b with
    | zero => exact init
    | succ b ih =>
      obtain ⟨y, z, k, m, he, hm8, clear⟩ := ih
      let p := 71 + b.succ
      have gt : 71 < p := by dsimp [p]; omega
      have prev (t : ℕ) (ht : t.Prime) (h8 : t % 8 = 5 ∨ t % 8 = 7) (lt : t < p) : ¬ t ∣ m :=
        clear t ht h8 (by dsimp [p] at lt; omega)
      by_cases hit : p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ m
      · obtain ⟨hp, hp8, div⟩ := hit
        by_cases hcube : p ^ 3 ≤ n
        · exact step n p hodd big hp hp8 gt hcube ⟨y, z, k, m, he, hm8, div, prev⟩
        have mn := bound y z k m he
        obtain ⟨l, em⟩ := div
        have lres : l % 8 = 5 ∨ l % 8 = 7 := by
          have hmmod := congrArg (fun x => x % 8) em
          rw [Nat.mul_mod] at hmmod
          rcases hp8 with h5 | h7 <;> rcases hm8 with m1 | m3
          · rw [h5, m1] at hmmod; omega
          · rw [h5, m3] at hmmod; omega
          · rw [h7, m1] at hmmod; omega
          · rw [h7, m3] at hmmod; omega
        obtain ⟨q, hq, hq8, u, el⟩ := badfactor l lres
        have eqm : m = p * (q * u) := by rw [em, el]
        have pq : p ≤ q := by
          by_contra hlt
          push Not at hlt
          apply prev q hq hq8 hlt
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        have up : u < p := by
          by_contra hge
          push Not at hge
          apply hcube
          calc
            p ^ 3 = p * (p * p) := by ring
            _ ≤ p * (q * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pq hge)
            _ = m := eqm.symm
            _ ≤ n := mn
        have hupos : 0 < u := by
          by_contra h0
          have : u = 0 := by omega
          simp [eqm, this] at hm8
        have hu_clear : ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u := by
          intro t ht ht8 hd
          apply prev t ht ht8 (lt_of_le_of_lt (Nat.le_of_dvd hupos hd) up)
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
        have hu_odd : u % 2 = 1 := by
          have hmmod := congrArg (fun x => x % 2) eqm
          have hm_odd : m % 2 = 1 := by rcases hm8 with h | h <;> omega
          have hp_odd : p % 2 = 1 := by rcases hp8 with h | h <;> omega
          have hq_odd : q % 2 = 1 := by rcases hq8 with h | h <;> omega
          rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod, Nat.mul_mod, hq_odd, one_mul,
            Nat.mod_mod] at hmmod
          omega
        have hu8 : u % 8 = 1 ∨ u % 8 = 3 := odd_mod8_of_clear u hu_odd hu_clear
        rcases pq.eq_or_lt with same | hlt
        · rw [← same] at eqm
          exfalso
          apply hbad
          refine ⟨y, z, 2 ^ k * m, by omega, Or.inr ⟨k, m, rfl, hm8, ?_⟩⟩
          rw [eqm]
          exact even_fact_of_sq_mul hp hupos up hu_clear
        · have e : n = 3 * y ^ 4 + 4 * z ^ 4 + 2 ^ k * (p * q * u) := by
            rw [he, eqm]; ring
          exact pair n p q y z k u hodd big hp hq hp8 hq8 gt hlt (by omega)
            hupos up hu8 hu_clear e
      · refine ⟨y, z, k, m, he, hm8, ?_⟩
        intro t ht ht8 le hd
        by_cases eq : t = p
        · subst t
          exact hit ⟨ht, ht8, hd⟩
        exact prev t ht ht8 (by dsimp [p] at *; omega) hd
  obtain ⟨y, z, k, m, he, hm8, clear⟩ := climb n
  have mn := bound y z k m he
  have hmpos : 0 < m := by rcases hm8 with h | h <;> omega
  apply hbad
  refine ⟨y, z, 2 ^ k * m, by omega, Or.inr ⟨k, m, rfl, hm8, ?_⟩⟩
  exact even_fact_of_clear (fun t ht ht8 hd =>
    clear t ht ht8 (by have := Nat.le_of_dvd hmpos hd; omega) hd)

end OMA.R_oeis_a346643_R1_H1_R1_H3_R1

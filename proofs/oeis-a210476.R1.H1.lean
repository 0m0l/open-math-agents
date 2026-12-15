import OMAReductions.R_oeis_a210476_R1
set_option maxRecDepth 35000 in
section
set_option maxHeartbeats 8000000 in
section

namespace Dec02A210476
open OMA.S_oeis_a210476
private def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if p < d*d then true else decide (p % d ≠ 0) && trial p (d+1) k

private theorem trial_ok (p d k : ℕ) : trial p d k = true ↔
    ∀ m : ℕ, d ≤ m → m < d+k → m*m ≤ p → p % m ≠ 0 := by
  induction k generalizing d with
  | zero =>
    simp only [trial, Nat.add_zero, true_iff]
    intro m hm hn
    omega
  | succ k ih =>
    simp only [trial]
    split
    · rename_i h
      constructor
      · intro _ m hm _ hs
        exact False.elim ((not_le_of_gt h) (le_trans (Nat.mul_le_mul hm hm) hs))
      · intro _
        rfl
    · rename_i h
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hd, hr⟩ m hm hk hs
        by_cases he : m = d
        · simpa only [he] using hd
        · exact hr m (by omega) (by omega) hs
      · intro ha
        exact ⟨ha d (by omega) (by omega) (by omega),
          fun m hm hk hs => ha m (by omega) (by omega) hs⟩

private def fp (p : ℕ) : Prop := 2 ≤ p ∧ trial p 2 178 = true
private instance (p : ℕ) : Decidable (fp p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ trial p 2 178 = true))

private theorem fp_ok {p : ℕ} (h : p < 32400) : fp p ↔ p.Prime := by
  unfold fp
  rw [Nat.prime_def_le_sqrt, trial_ok]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun m hm hs hd => ?_⟩
    have he : m*m ≤ p := Nat.le_sqrt.mp hs
    have hb : m < 2+178 := by
      by_contra hn
      have hh := Nat.mul_le_mul (show 180 ≤ m by omega) (show 180 ≤ m by omega)
      omega
    exact ht m hm hb he (Nat.dvd_iff_mod_eq_zero.mp hd)
  · rintro ⟨hp, ht⟩
    exact ⟨hp, fun m hm _ hs hd => ht m hm (Nat.le_sqrt.mpr hs) (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

private def primeBase : ℕ := 0x14192887be3b1671b1ce955a8c684185c95761d6d24aa6d4ced360a4339d2966bc6a9fddb887c652f9fdb7e4ddbd1896b5291b1b01ca0c3f8f3e9c1cb81d4dcd6019f9a0cd23bd94b59ffb4d762d8b1558fbcaa28bb91b3eb18501376da151e2888559575ab8f2b1aa92058c09964dc6d1d476ef0eed7a3d6b602302b8f846f53d2dc9529888711546dd2e35f007df7d5e066048bd73e70b4534286623f302d95476462df0af0cab0d9571d5c24eb9d3de7dc57d04ac5dfb64f4da7e094f8f525dc14400798fbcb9492aa0e08447478b9564a6dd25e4e5d8dc5262a07d76770b7ccd9517a6f57ae388c19d7de92ace97cbbc343c9ccbb2e8f4f10949cb2ce51c5c8b595d82f1a6005b78d8ccea94d0d19e6fcb1dfcc8c6f4886a59a21bf3d8e4da885d16ab2a2e469fbad35ea0573546980341536b93ff786b7d54e676deae3a41463f39449ae9c2dbf3d91ea5dbdad575e538db4be4bd9ded0834bc5364dcadd67f65535013292bf7ed10a1b8e82c6865a1f0420311c36053fc5163d109168e6a728ec5327dac046f257a4fe1f2e801fbb92904eea623d30baded46d61b3dc6bd9b6c779a3d9de9eaa97207475799c9122aa0d02d7df4380e63cbe0a80e1f32936554db4f78ca03f96ba0530a43f966ea02c9270e8c9d7526d253be2380b837335375dd4bee1fdd02cdea5e33b8735332684bdb988f5934a202838919c34bcd02d6531542d60befae6a7354790ce7d730a9c38113b6cf807299744be2183c37eef6a2d40fbc9ab84e507dfd1dfda468065e2e22367773087ee89f071f65a5b3f275a6324edde1eda77b524e37f03b196296935c3aac77e707a2cf74bcb17ff500641cba29385932ec0dbabaf85bac6ac68cbb91fcf209d867bbeebd049ea24243bfc036483f4e54e6955a6d2e717a884a3f387a911a8f2c979219f83985adc9ff2c07f0df62b221fe3928ba4ce4d40d7289cd85de45017857d861e2adbc31b9849a2c2809b46c54c11778085dd69077908a06a365b1c1f931364da2f7d7faa82fa1d50c4f18ddb4dc68c391e8709fdc8e54e31f7851354e194a80a9472a309cad1a00d1dabc73e12446d0ceac1ee8ebe6a28bdd4b9cd2eef70ab20fa83a336b9a390a32388d8f999430a54855ab515e44a9129e8f52b0186b76cc2c558d485c4ccae50f0cc1cc6d1f99876caa776aa72a5a976b607940f7d2a5d88e8f07433c1e30fe7a296630945cb6e5eae7e41e63ab7c8e50b38ec1b39c3ac2aa429b577f8b12165d4156fb0a4ea7688dac46e1a710acef63e7fb69a357e876d547539507eea0a6373f57e0cbe5dc8d80ed7899d1b5fb1e8f720e310c44d601f68c86eca87955b660e6976fc4be1d841c8155b9a2a6008331d5fed4996b56bf19b476f196912b60faf2707d12464031b1a553df27b74ef985994af931cc857829b064c25b065ee9f3d14ccf46df1a7123c24b37f0bf0a6933094739b01142337df1231d80fbd947112dcb7928931b866f44a4fbab21f96ba1c4e08ea5d261fc98e6576ccc53691f2a707f66cf75a2d82374cb4a62d44025dc6ee4fb278d4f678e9e851ac3956b789a6ea503fc9a0b08300c39e477045acc608b8ece12c889cd941157849e99d3cdc545b8cce791de3e44e5019b32d69d53eb653e176bf1b4ca22aabba3c64868eb430d370f1f34c36c8c13608ff1f7c6873b92e9906364f65e8b39d688a7cf2747af691dee035f2a4df52e7f93662ff8e1cc938a20952979e2257ba578329f321ec182c35c3e08ee02b764348326002cf66497c6147ccdec3f33bcc31e334d84b7e9be3606c2f53f3a51a9fc01d6023545700f1907702b1d97ea2a1a64aed98611f1a8d9e26aa0fc83d38239a8884b332a90ef5d51e164d18d082e96d79b8fb6675e956e4bc10a8ac1f544f2ec05989378ba4bc9c542b64a703b66db25f07be02f28e5fe042c664a8675cad63b9eda7997c60d5bbe2466f985530fdff0bae5759fc2ad6f0cc90978edb907478136ca4f550aca715d56d99fb6250d26c8a8bba404ba8cd839ec958f4689f292d8cc778cfb212563f514455f2c7f64051f850baa67f4a5fc76b04127073e4166518b0753cd306b7f52d05b815953525d677a36e54ac2e92e605962de0d2d9cf8a94a763ef358a2c2730be287ed58de71cd86318b0cf88c2046c73b9ed8b4669df4bd89426543e7171c196a347d9d51a59eb2a516084a1aabac048fbcf16ff4bdc266558754a405d18c52c244a73495f5ec1209e6f969f9237d274b437d9374343a07fa8e8c38aea24c4a3488b1316c5b552bbaca22021b433d175df32f457fb082a954b27d9b50d7d49b860bfd423cc4a8d1172152c5a165645a3dc1c7bc4a2946874629dea13e151ddbc05353df0b2c2696a82f8c3f924e565c77b71b5e8446f9c895a22f45fae091309c6c3c9001ad67a4c5a7ecafa53dec64e4397ad2e13948ccd517a96ce30872c93d1843eb21680b724cac81c147cd921e74f174c9d7068697d0e1a0c27d2b0f66f16313ef0ad122d65a8e92e98b25a6f645b91da4980148051146142e02f5d5e684dbd4f5369ed7f712954e7081a1ad07ec7aa662884bb5ee50312fd6f4eb6675a25e0714d11dc998ca0655a8bae52504451c7714fd657464a9ce4cae422c76cfcdd63acc3e37f58bdf2c5c6d36ffec749022fd4355c18de6eee791d75aa12f219c049504f4e6f5ae802054f51feaac73d249150d244cf4777af899b02da60aec4e1548b4c6621ce75e6bb7457e63eded995ecba47aaa211d5756a9eb22e7eee0ac76a7be66ebbe94b6e937383c9ccc4c4fd7399b85621e5eac8f733854a5e9d8c91fd7686cb6465264df25acdd027d90e88251c478e5c44187641d0acf2125f8dec531d120300bfffa169f23d8211315b197d4926f073f2ec15cb01ec3c7d7e103cd961d39234928007eb2dc75559f484d60bf2f30d0a6e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def smallBase : ℕ := 0x4271e9c6bdfbd545381c006d9602d9012c9e62d4fe087640eeac0e50f6867997a571992b2a325fa2deef505950fde944d48a4cac7eef9b6b04c7c98f8d3241dd2f8d5d813209ea2119dc55a4637f0f66366257602c219ecec0bd0d5fd433fb501186b7b4b8c664ef06039228ea9b303a848f416aa84d586abcf4b8c3749ac59be656afff1fb75823165881faee7dfd99c28ac439d56fe9d7d9b45a52755dda2409427dc5fe45eea3d9d582f6ac75017906b5c841b5994cc392df7f10d063357306d24c9968b655c21207a2c000000000000000000000000000000000000000000000000000000000000000000000

private theorem primeBase_eq : primeBase = Nat.factorial 1970 := by decide +kernel

private theorem smallBase_eq : smallBase = Nat.factorial 283 := by decide +kernel

private def reject (b z : ℕ) : Bool :=
  if z ≤ b then !trial z 2 44 || decide (z < 2)
  else decide (1 < Nat.gcd z (if b = 283 then smallBase else primeBase))

private theorem reject_sound {b z : ℕ} (hb : b = 283 ∨ b = 1970)
    (h : reject b z = true) : ¬z.Prime := by
  intro hp
  unfold reject at h
  split at h
  · rename_i hz
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hf | hf
    · have ht : trial z 2 44 = true := (trial_ok z 2 44).2 fun m hm _ hsq hd =>
        by
          have hh := Nat.mul_le_mul_right m hm
          rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_iff_mod_eq_zero.mpr hd) with he | he <;> omega
      simp [ht] at hf
    · exact (not_lt_of_ge hp.two_le) hf
  · rename_i hz
    have hb' : (if b = 283 then smallBase else primeBase) = Nat.factorial b := by
      rcases hb with rfl | rfl
      · rw [if_pos (show (283 : ℕ) = 283 from rfl), smallBase_eq]
      · simpa only [if_neg (by omega : (1970 : ℕ) ≠ 283)] using primeBase_eq
    rw [hb', decide_eq_true_eq] at h
    have he := (hp.coprime_iff_not_dvd).2 (fun hd => hz (hp.dvd_factorial.mp hd))
    exact (not_lt_of_ge (show Nat.gcd z b.factorial ≤ 1 from he.le)) h

private def noCandidates (base lower upper except : ℕ) : Prop :=
  ∀ i : Fin (upper / 4 - lower / 4 + 1),
    let z := 4 * (lower / 4 + i.val) + 3
    lower < z → z < upper → z ≠ except → reject base z = true

private instance (base lower upper except : ℕ) : Decidable (noCandidates base lower upper except) :=
  inferInstanceAs (Decidable (∀ i : Fin (upper / 4 - lower / 4 + 1),
    let z := 4 * (lower / 4 + i.val) + 3
    lower < z → z < upper → z ≠ except → reject base z = true))

private theorem excludes {b l u x z : ℕ} (hb : b = 283 ∨ b = 1970)
    (hc : noCandidates b l u x) (h1 : l < z) (h2 : z < u) (h3 : z ≠ x) (hm : z % 4 = 3) :
    ¬z.Prime := by
  have he : 4 * (l / 4 + (z / 4 - l / 4)) + 3 = z := by omega
  let j : Fin (u / 4 - l / 4 + 1) := ⟨z / 4 - l / 4, by omega⟩
  have hj := hc j
  change (l < 4 * (l / 4 + (z / 4 - l / 4)) + 3 → _) at hj
  dsimp only [j] at hj
  rw [he] at hj
  exact reject_sound hb (hj h1 h2 h3)

private theorem leastP3_ge {q r s : ℕ} (hs : q < s) (hsp : P3 s)
    (he : ∀ t, q < t → t < r → ¬P3 t) : r ≤ nextP3 q := by
  have hm : nextP3 q ∈ {t : ℕ | q < t ∧ P3 t} := Nat.sInf_mem ⟨s,hs,hsp⟩
  by_contra ht
  exact he _ hm.1 (by omega) hm.2

private theorem leastP3_le {q s : ℕ} (hs : q < s) (hsp : P3 s) : nextP3 q ≤ s :=
  Nat.sInf_le (show s ∈ {t : ℕ | q < t ∧ P3 t} from ⟨hs,hsp⟩)

private def hasOne (n q : ℕ) : Prop := ((Finset.Ioo (q*n) (nextP3 q*n)).filter P3).card = 1

private theorem two_not_one {n q p r : ℕ} (hplat : q*n < p) (horder : p < r)
    (hrlat : r < nextP3 q*n) (hp : P3 p) (hr : P3 r) : ¬hasOne n q := by
  intro hc
  have hp' : p ∈ (Finset.Ioo (q*n) (nextP3 q*n)).filter P3 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hplat, (horder.trans hrlat)⟩,hp⟩
  have hr' : r ∈ (Finset.Ioo (q*n) (nextP3 q*n)).filter P3 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨(hplat.trans horder), hrlat⟩,hr⟩
  have hm := Finset.one_lt_card.mpr ⟨p,hp',r,hr',ne_of_lt horder⟩
  change ((Finset.Ioo (q*n) (nextP3 q*n)).filter P3).card = 1 at hc
  omega

private def primeRows (ps : List ℕ) : Prop :=
  (ps.all fun z => decide (2 ≤ z ∧ z < 1971^2 ∧ (z ≤ 1970 → fp z))) = true ∧
  Nat.gcd ((ps.filter fun z => decide (1970 < z)).prod) primeBase = 1

private instance (ps : List ℕ) : Decidable (primeRows ps) := inferInstanceAs <| Decidable
  ((ps.all fun z => decide (2 ≤ z ∧ z < 1971^2 ∧ (z ≤ 1970 → fp z))) = true ∧
    Nat.gcd ((ps.filter fun z => decide (1970 < z)).prod) primeBase = 1)

private theorem primeRows_sound {ps : List ℕ} (h : primeRows ps) {p : ℕ} (hm : p ∈ ps) : p.Prime := by
  obtain ⟨ha,hg⟩ := h
  have hb : 2 ≤ p ∧ p < 1971^2 ∧ (p ≤ 1970 → fp p) := of_decide_eq_true ((List.all_eq_true.mp ha) p hm)
  by_cases hs : p ≤ 1970
  · exact (fp_ok (by omega)).1 (hb.2.2 hs)
  have hM : p ∈ ps.filter (fun z => decide (1970 < z)) := List.mem_filter.mpr ⟨hm,decide_eq_true (by omega)⟩
  refine Nat.prime_def_le_sqrt.mpr ⟨hb.1, fun m hm1 hms hd => ?_⟩
  have he : m*m ≤ p := Nat.le_sqrt.mp hms
  have hmb : m ≤ 1970 := by
    by_contra ht
    have hh := Nat.mul_le_mul (show 1971 ≤ m by omega) (show 1971 ≤ m by omega)
    omega
  have hf : m ∣ primeBase := by rw [primeBase_eq]; exact Nat.dvd_factorial (by omega) hmb
  have h1 := Nat.dvd_gcd (hd.trans (List.dvd_prod hM)) hf
  rw [hg, Nat.dvd_one] at h1
  omega

private def Work (n l u : ℕ) : Prop :=
  ∀ q : ℕ, l ≤ q → q < u → P3 q → hasOne n q → (q+4).Prime

private theorem workJoin {n l m u : ℕ} (h1 : Work n l m) (h2 : Work n m u) : Work n l u := by
  intro q hq hu hp hn
  by_cases hm : q < m
  · exact h1 _ hq hm hp hn
  · exact h2 _ (by omega) hu hp hn

private def decode (b w : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => w % b :: decode b (w / b) k

private def gapScan (q stop : ℕ) : List ℕ → Bool
  | [] => decide (q=stop)
  | d :: ds => decide (0<d ∧ q%4=3 ∧ noCandidates 283 q (q+4*d) 0) &&
      gapScan (q+4*d) stop ds

private theorem gapScan_le {q stop : ℕ} {ds : List ℕ} (h : gapScan q stop ds = true) : q ≤ stop := by
  induction ds generalizing q with
  | nil => exact (show q = stop from of_decide_eq_true h).le
  | cons d ds ih =>
    simp only [gapScan, Bool.and_eq_true] at h
    exact (Nat.le_add_right q (4*d)).trans (ih h.2)

private def pFirst (n q c : ℕ) : ℕ := 4 * (q*n/4 + c%64) + 3
private def pNext (n q c : ℕ) : ℕ := pFirst n q c + 4*(c/64)

private def rowPs (n q c : ℕ) : List ℕ := if c = 0 then [q+4] else [pFirst n q c, pNext n q c]

private def rowCheck (n q r c : ℕ) : Bool :=
  if c = 0 then true else decide (q*n < pFirst n q c ∧ pFirst n q c < pNext n q c ∧ pNext n q c < r*n)

private def psOf (n q w : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => rowPs n q (w%4096) ++ psOf n (q+4*d) (w/4096) ds

private def rowCheckAll (n q w : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => rowCheck n q (q+4*d) (w%4096) && rowCheckAll n (q+4*d) (w/4096) ds

private theorem workStep {n q stop s w : ℕ} {ds : List ℕ}
    (hg : gapScan q stop ds = true) (hle : stop ≤ s) (hsp : P3 s)
    (hc : rowCheckAll n q w ds = true)
    (hp : ∀ p : ℕ, p ∈ psOf n q w ds → p.Prime) : Work n q stop := by
  induction ds generalizing q w with
  | nil =>
    have he : q=stop := of_decide_eq_true hg
    intro j hj hk
    omega
  | cons d ds ih =>
    simp only [gapScan, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [rowCheckAll, Bool.and_eq_true] at hc
    refine workJoin (m := q+4*d) ?_ (ih hg.2 hc.2 fun p hm => hp p (List.mem_append_right _ hm))
    intro j hj hk hjp hOne
    have he : ∀ t, q < t → t < q+4*d → ¬P3 t := by
      intro t ht1 ht2 ht3
      exact excludes (Or.inl rfl) hg.1.2.2 ht1 ht2 (by omega) ht3.2 ht3.1
    have ej : j=q := by
      by_contra ht
      exact he _ (by omega) hk hjp
    subst j
    have gp : ∀ p, p ∈ rowPs n q (w%4096) → p.Prime := fun p hm => hp p (List.mem_append_left _ hm)
    by_cases hw : w%4096 = 0
    · exact gp _ (by simp [rowPs,hw])
    · have hrow := hc.1
      rw [rowCheck, if_neg hw, decide_eq_true_eq] at hrow
      have p1 : P3 (pFirst n q (w%4096)) :=
        ⟨gp _ (by simp only [rowPs, if_neg hw, List.mem_cons_self]), by unfold pFirst; omega⟩
      have p2 : P3 (pNext n q (w%4096)) :=
        ⟨gp _ (by simp [rowPs,hw]), by unfold pNext pFirst; omega⟩
      have htail := gapScan_le hg.2
      have hnext := leastP3_ge (by omega : q < s) hsp he
      exact False.elim (two_not_one hrow.1 hrow.2.1 (hrow.2.2.trans_le (Nat.mul_le_mul_right _ hnext)) p1 p2 hOne)

private theorem block {n q stop s w : ℕ} {ds : List ℕ}
    (hg : gapScan q stop ds = true) (hle : stop ≤ s) (hsp : P3 s)
    (hc : rowCheckAll n q w ds = true) (hp : primeRows (psOf n q w ds)) : Work n q stop :=
  workStep hg hle hsp hc (fun _ hm => primeRows_sound hp hm)

private def targetPs (q r p : ℕ) : List ℕ := [q,r,p]
private def Target (n q r p : ℕ) : Prop :=
  q < r ∧ q%4=3 ∧ r%4=3 ∧ p%4=3 ∧ q*n < p ∧ p < r*n ∧
  primeRows (targetPs q r p) ∧ noCandidates 283 q r 0 ∧ noCandidates 1970 (q*n) (r*n) p

private instance (n q r p : ℕ) : Decidable (Target n q r p) := inferInstanceAs <| Decidable
  (q < r ∧ q%4=3 ∧ r%4=3 ∧ p%4=3 ∧ q*n < p ∧ p < r*n ∧
    primeRows (targetPs q r p) ∧ noCandidates 283 q r 0 ∧ noCandidates 1970 (q*n) (r*n) p)

private theorem targetPrime {n q r p : ℕ} (h : Target n q r p) : P3 r :=
  ⟨primeRows_sound h.2.2.2.2.2.2.1 (by simp [targetPs]),h.2.2.1⟩

private theorem answerOne {n q r p : ℕ} (h : Target n q r p) (hC : (q+4).Prime)
    (hw : Work n 3 q) : (a n).Prime ∧ (a n+4).Prime := by
  have hrp := targetPrime h
  obtain ⟨hqr,hqm,_,hpm,hpa,hpb,hP,hLow,hHigh⟩ := h
  have hqp : P3 q := ⟨primeRows_sound hP (by simp [targetPs]),hqm⟩
  have hpp : P3 p := ⟨primeRows_sound hP (by simp [targetPs]),hpm⟩
  have hEQ : nextP3 q = r := le_antisymm (leastP3_le hqr hrp) <|
    leastP3_ge hqr hrp (fun t ha hb ht => excludes (Or.inl rfl) hLow ha hb (by omega) ht.2 ht.1)
  have hOne : hasOne n q := by
    change ((Finset.Ioo (q*n) (nextP3 q*n)).filter P3).card = 1
    rw [hEQ,Finset.card_eq_one]
    use p
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hzl,hzu⟩,hz⟩
      by_contra he
      exact excludes (Or.inr rfl) hHigh hzl hzu he hz.2 hz.1
    · rintro rfl
      exact ⟨⟨hpa,hpb⟩,hpp⟩
  let S : Set ℕ := {z : ℕ | P3 z ∧ hasOne n z}
  have hq : q ∈ S := ⟨hqp,hOne⟩
  have hm : a n ∈ S := Nat.sInf_mem ⟨q,hq⟩
  have hb : a n ≤ q := Nat.sInf_le hq
  change P3 (a n) ∧ hasOne n (a n) at hm
  refine ⟨hm.1.1,?_⟩
  by_cases he : a n=q
  · rwa [he]
  · have hh := hm.1.2
    exact hw _ (by omega) (by omega) hm.1 hm.2

private theorem target2 : Target 2 7 11 19 := by decide +kernel
private theorem cousin2 : primeRows [11] := by decide +kernel
private def gaps0_1 : List ℕ := decode 64 0x1 1
private theorem gapOK0_1 : gapScan 3 7 gaps0_1 = true := by decide +kernel
private def w2_0 : ℕ := 0x0
private theorem rows2_0 : rowCheckAll 2 3 w2_0 gaps0_1 = true := by decide +kernel
private theorem primes2_0 : primeRows (psOf 2 3 w2_0 gaps0_1) := by decide +kernel
private theorem wk2_0 : Work 2 3 7 :=
  block gapOK0_1 (by omega) (targetPrime target2) rows2_0 primes2_0
private theorem ans2 : (a 2).Prime ∧ (a 2+4).Prime :=
  answerOne target2 (primeRows_sound cousin2 (by simp)) wk2_0
private theorem target3 : Target 3 67 71 211 := by decide +kernel
private theorem cousin3 : primeRows [71] := by decide +kernel
private def gaps0_9 : List ℕ := decode 64 0x20c10c2042041 9
private theorem gapOK0_9 : gapScan 3 67 gaps0_9 = true := by decide +kernel
private def w3_0 : ℕ := 0xc00c2000042080000042000000
private theorem rows3_0 : rowCheckAll 3 3 w3_0 gaps0_9 = true := by decide +kernel
private theorem primes3_0 : primeRows (psOf 3 3 w3_0 gaps0_9) := by decide +kernel
private theorem wk3_0 : Work 3 3 67 :=
  block gapOK0_9 (by omega) (targetPrime target3) rows3_0 primes3_0
private theorem ans3 : (a 3).Prime ∧ (a 3+4).Prime :=
  answerOne target3 (primeRows_sound cousin3 (by simp)) wk3_0
private theorem target4 : Target 4 43 47 179 := by decide +kernel
private theorem cousin4 : primeRows [47] := by decide +kernel
private def gaps0_6 : List ℕ := decode 64 0xc2042041 6
private theorem gapOK0_6 : gapScan 3 43 gaps0_6 = true := by decide +kernel
private def w4_0 : ℕ := 0x400420000c0000000
private theorem rows4_0 : rowCheckAll 4 3 w4_0 gaps0_6 = true := by decide +kernel
private theorem primes4_0 : primeRows (psOf 4 3 w4_0 gaps0_6) := by decide +kernel
private theorem wk4_0 : Work 4 3 43 :=
  block gapOK0_6 (by omega) (targetPrime target4) rows4_0 primes4_0
private theorem ans4 : (a 4).Prime ∧ (a 4+4).Prime :=
  answerOne target4 (primeRows_sound cousin4 (by simp)) wk4_0
private theorem target5 : Target 5 67 71 347 := by decide +kernel
private theorem cousin5 : primeRows [71] := by decide +kernel
private def w5_0 : ℕ := 0x430c1000042043000081000000
private theorem rows5_0 : rowCheckAll 5 3 w5_0 gaps0_9 = true := by decide +kernel
private theorem primes5_0 : primeRows (psOf 5 3 w5_0 gaps0_9) := by decide +kernel
private theorem wk5_0 : Work 5 3 67 :=
  block gapOK0_9 (by omega) (targetPrime target5) rows5_0 primes5_0
private theorem ans5 : (a 5).Prime ∧ (a 5+4).Prime :=
  answerOne target5 (primeRows_sound cousin5 (by simp)) wk5_0
private theorem target6 : Target 6 67 71 419 := by decide +kernel
private theorem cousin6 : primeRows [71] := by decide +kernel
private def w6_0 : ℕ := 0x811800000810c0000040000000
private theorem rows6_0 : rowCheckAll 6 3 w6_0 gaps0_9 = true := by decide +kernel
private theorem primes6_0 : primeRows (psOf 6 3 w6_0 gaps0_9) := by decide +kernel
private theorem wk6_0 : Work 6 3 67 :=
  block gapOK0_9 (by omega) (targetPrime target6) rows6_0 primes6_0
private theorem ans6 : (a 6).Prime ∧ (a 6+4).Prime :=
  answerOne target6 (primeRows_sound cousin6 (by simp)) wk6_0
private theorem target8 : Target 8 883 887 7079 := by decide +kernel
private theorem cousin8 : primeRows [887] := by decide +kernel
private def gaps0_77 : List ℕ := decode 64 0x50450c10c62420430870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 77
private theorem gapOK0_77 : gapScan 3 883 gaps0_77 = true := by decide +kernel
private def w8_0 : ℕ := 0x400002c12800003800c020014a0000c20462000811813000000801432032011410830c02030861800000c00000431c00000c00000430c10c00001800810c30421c30001401821411001440810001820c30c00812070000831c20c00000400000840001000000810400000c0081000043000000
private theorem rows8_0 : rowCheckAll 8 3 w8_0 gaps0_77 = true := by decide +kernel
private theorem primes8_0 : primeRows (psOf 8 3 w8_0 gaps0_77) := by decide +kernel
private theorem wk8_0 : Work 8 3 883 :=
  block gapOK0_77 (by omega) (targetPrime target8) rows8_0 primes8_0
private theorem ans8 : (a 8).Prime ∧ (a 8+4).Prime :=
  answerOne target8 (primeRows_sound cousin8 (by simp)) wk8_0
private theorem target9 : Target 9 43 47 419 := by decide +kernel
private theorem cousin9 : primeRows [47] := by decide +kernel
private def w9_0 : ℕ := 0x1810c1000041000000
private theorem rows9_0 : rowCheckAll 9 3 w9_0 gaps0_6 = true := by decide +kernel
private theorem primes9_0 : primeRows (psOf 9 3 w9_0 gaps0_6) := by decide +kernel
private theorem wk9_0 : Work 9 3 43 :=
  block gapOK0_6 (by omega) (targetPrime target9) rows9_0 primes9_0
private theorem ans9 : (a 9).Prime ∧ (a 9+4).Prime :=
  answerOne target9 (primeRows_sound cousin9 (by simp)) wk9_0
private theorem target10 : Target 10 643 647 6451 := by decide +kernel
private theorem cousin10 : primeRows [647] := by decide +kernel
private def gaps0_60 : List ℕ := decode 64 0xc30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 60
private theorem gapOK0_60 : gapScan 3 643 gaps0_60 = true := by decide +kernel
private def w10_0 : ℕ := 0xc00420c20441822000820803000c20000c20002020c20000440000c40850440001401040850422c20000830800c40850c21840001400421450c51870000c01820820000440001420000820000820820001400c2000044000000
private theorem rows10_0 : rowCheckAll 10 3 w10_0 gaps0_60 = true := by decide +kernel
private theorem primes10_0 : primeRows (psOf 10 3 w10_0 gaps0_60) := by decide +kernel
private theorem wk10_0 : Work 10 3 643 :=
  block gapOK0_60 (by omega) (targetPrime target10) rows10_0 primes10_0
private theorem ans10 : (a 10).Prime ∧ (a 10+4).Prime :=
  answerOne target10 (primeRows_sound cousin10 (by simp)) wk10_0
private theorem target11 : Target 11 379 383 4211 := by decide +kernel
private theorem cousin11 : primeRows [383] := by decide +kernel
private def gaps0_38 : List ℕ := decode 64 0xc20c41411830830c30430c20c30430c20450450420420c10c2042041 38
private theorem gapOK0_38 : gapScan 3 379 gaps0_38 = true := by decide +kernel
private def w11_0 : ℕ := 0x1c324418110004a0002c10c41821810c41c10000840431420821420000400c00410002420001c10001810001821810000c1082000041000000
private theorem rows11_0 : rowCheckAll 11 3 w11_0 gaps0_38 = true := by decide +kernel
private theorem primes11_0 : primeRows (psOf 11 3 w11_0 gaps0_38) := by decide +kernel
private theorem wk11_0 : Work 11 3 379 :=
  block gapOK0_38 (by omega) (targetPrime target11) rows11_0 primes11_0
private theorem ans11 : (a 11).Prime ∧ (a 11+4).Prime :=
  answerOne target11 (primeRows_sound cousin11 (by simp)) wk11_0
private theorem target12 : Target 12 739 743 8887 := by decide +kernel
private theorem cousin12 : primeRows [743] := by decide +kernel
private def gaps0_67 : List ℕ := decode 64 0x30870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 67
private theorem gapOK0_67 : gapScan 3 739 gaps0_67 = true := by decide +kernel
private def w12_0 : ℕ := 0x1011043440c50822ce0000820851850441880821011c10c20410001420000471040001810003010c22410001840c408b0471c10003820c10410410822410000410c21c41871010000821870410000c10000c50000410000821010000411810000c1000000
private theorem rows12_0 : rowCheckAll 12 3 w12_0 gaps0_67 = true := by decide +kernel
private theorem primes12_0 : primeRows (psOf 12 3 w12_0 gaps0_67) := by decide +kernel
private theorem wk12_0 : Work 12 3 739 :=
  block gapOK0_67 (by omega) (targetPrime target12) rows12_0 primes12_0
private theorem ans12 : (a 12).Prime ∧ (a 12+4).Prime :=
  answerOne target12 (primeRows_sound cousin12 (by simp)) wk12_0
private theorem target13 : Target 13 103 107 1367 := by decide +kernel
private theorem cousin13 : primeRows [107] := by decide +kernel
private def gaps0_13 : List ℕ := decode 64 0x50420420c10c2042041 13
private theorem gapOK0_13 : gapScan 3 103 gaps0_13 = true := by decide +kernel
private def w13_0 : ℕ := 0x420001460001850c20000c40420000c2000000
private theorem rows13_0 : rowCheckAll 13 3 w13_0 gaps0_13 = true := by decide +kernel
private theorem primes13_0 : primeRows (psOf 13 3 w13_0 gaps0_13) := by decide +kernel
private theorem wk13_0 : Work 13 3 103 :=
  block gapOK0_13 (by omega) (targetPrime target13) rows13_0 primes13_0
private theorem ans13 : (a 13).Prime ∧ (a 13+4).Prime :=
  answerOne target13 (primeRows_sound cousin13 (by simp)) wk13_0
private theorem target14 : Target 14 463 467 6491 := by decide +kernel
private theorem cousin14 : primeRows [467] := by decide +kernel
private def gaps0_44 : List ℕ := decode 64 0x1410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 44
private theorem gapOK0_44 : gapScan 3 463 gaps0_44 = true := by decide +kernel
private def w14_0 : ℕ := 0x800000420c00c60001420c32030411c20002411421c20c30c00420000820c10420860800000c41c11430000c00000800000c60000c0180000041102000042000000
private theorem rows14_0 : rowCheckAll 14 3 w14_0 gaps0_44 = true := by decide +kernel
private theorem primes14_0 : primeRows (psOf 14 3 w14_0 gaps0_44) := by decide +kernel
private theorem wk14_0 : Work 14 3 463 :=
  block gapOK0_44 (by omega) (targetPrime target14) rows14_0 primes14_0
private theorem ans14 : (a 14).Prime ∧ (a 14+4).Prime :=
  answerOne target14 (primeRows_sound cousin14 (by simp)) wk14_0
private theorem target15 : Target 15 643 647 9679 := by decide +kernel
private theorem cousin15 : primeRows [647] := by decide +kernel
private def w15_0 : ℕ := 0xc00861850830c01881400c30c50c000028b0001400830001430003860c00480000c00c00451400c30000c30c31400c01053800001400c30830c00860001400c00830000c00001430000450001400830000c00c00000c0000000
private theorem rows15_0 : rowCheckAll 15 3 w15_0 gaps0_60 = true := by decide +kernel
private theorem primes15_0 : primeRows (psOf 15 3 w15_0 gaps0_60) := by decide +kernel
private theorem wk15_0 : Work 15 3 643 :=
  block gapOK0_60 (by omega) (targetPrime target15) rows15_0 primes15_0
private theorem ans15 : (a 15).Prime ∧ (a 15+4).Prime :=
  answerOne target15 (primeRows_sound cousin15 (by simp)) wk15_0
private theorem target16 : Target 16 487 491 7823 := by decide +kernel
private theorem cousin16 : primeRows [491] := by decide +kernel
private def gaps0_47 : List ℕ := decode 64 0x20c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 47
private theorem gapOK0_47 : gapScan 3 487 gaps0_47 = true := by decide +kernel
private def w16_0 : ℕ := 0x450c30001830000802c30c00001810481c21410c20001441800800800451020001030400c20830420001810430c00001820002090000c30001401880000400420000c0000000
private theorem rows16_0 : rowCheckAll 16 3 w16_0 gaps0_47 = true := by decide +kernel
private theorem primes16_0 : primeRows (psOf 16 3 w16_0 gaps0_47) := by decide +kernel
private theorem wk16_0 : Work 16 3 487 :=
  block gapOK0_47 (by omega) (targetPrime target16) rows16_0 primes16_0
private theorem ans16 : (a 16).Prime ∧ (a 16+4).Prime :=
  answerOne target16 (primeRows_sound cousin16 (by simp)) wk16_0
private theorem target17 : Target 17 883 887 15031 := by decide +kernel
private theorem cousin17 : primeRows [887] := by decide +kernel
private def w17_0 : ℕ := 0x10300014a0c30000830c50860c40000c50c10481560491810002031c20c30c72071432040831c82430001840001410c30000c40001411810490001020c71410831440002850481830c10c42c10001051020810c60810000c30c20430000810000430000840000c40c30001050c7000081000000
private theorem rows17_0 : rowCheckAll 17 3 w17_0 gaps0_77 = true := by decide +kernel
private theorem primes17_0 : primeRows (psOf 17 3 w17_0 gaps0_77) := by decide +kernel
private theorem wk17_0 : Work 17 3 883 :=
  block gapOK0_77 (by omega) (targetPrime target17) rows17_0 primes17_0
private theorem ans17 : (a 17).Prime ∧ (a 17+4).Prime :=
  answerOne target17 (primeRows_sound cousin17 (by simp)) wk17_0
private theorem target18 : Target 18 1303 1307 23459 := by decide +kernel
private theorem cousin18 : primeRows [1307] := by decide +kernel
private def gaps0_106 : List ℕ := decode 64 0xc20451c22440831c50c11830c20c70830451c20450450450c10c62420430870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 106
private theorem gapOK0_106 : gapScan 3 1303 gaps0_106 = true := by decide +kernel
private def w18_0 : ℕ := 0x1c32010000c40c00430432070810c00c11830cc0001811c00c40460460c02830810003401411030001410000840001810400000c724a2c10c60000430841c314704014d0001060c42832042801c60c10810c10810001800000400430001c90004000c10810000c03871001471060000811060840400c60810001411800460870810000c01c00c30001410000c10000400001800430000810c10000c0000000
private theorem rows18_0 : rowCheckAll 18 3 w18_0 gaps0_106 = true := by decide +kernel
private theorem primes18_0 : primeRows (psOf 18 3 w18_0 gaps0_106) := by decide +kernel
private theorem wk18_0 : Work 18 3 1303 :=
  block gapOK0_106 (by omega) (targetPrime target18) rows18_0 primes18_0
private theorem ans18 : (a 18).Prime ∧ (a 18+4).Prime :=
  answerOne target18 (primeRows_sound cousin18 (by simp)) wk18_0
private theorem target19 : Target 19 3847 3851 73127 := by decide +kernel
private theorem cousin19 : primeRows [3851] := by decide +kernel
private def gaps0_128 : List ℕ := decode 64 0x421030830c30430c20420c11882820c10c20451c22440831c50c11830c20c70830451c20450450450c10c62420430870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 128
private theorem gapOK0_128 : gapScan 3 1571 gaps0_128 = true := by decide +kernel
private def w19_0 : ℕ := 0x8a0c20882ca0c03040460001040441c30002861030002420461811860430000440c000024c2021c30430c20c32802020400c00000c50c20825430841420c034000004c0411840000840001030000c40430000c43071481060001c40840440400c11470000440441c41000c10820c31c12872070001c30001802430000400001c03001810000820400810c20430000c20440400431410c30000821450c03810430000820c11c30001810000400002040001c00430000820400000c0000000
private theorem rows19_0 : rowCheckAll 19 3 w19_0 gaps0_128 = true := by decide +kernel
private theorem primes19_0 : primeRows (psOf 19 3 w19_0 gaps0_128) := by decide +kernel
private theorem wk19_0 : Work 19 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target19) rows19_0 primes19_0
private def gaps128_256 : List ℕ := decode 64 0x1060c30c20c40c21813841430c10c20430870c230304504b2410cb0420c70860c61021c21840c62430810830430810ce0c70810872420c60c31031410871851020480462431430c11460c40810c21c51870811440831811831862012420c6042 128
private theorem gapOK128_256 : gapScan 1571 3623 gaps128_256 = true := by decide +kernel
private def w19_128 : ℕ := 0x410c21041420c11812470c70820431c60001030c20431000810000c214a00034404014528118c1c01000001cc0005801800000561470001c31000c40c01c00c10810cd18625418a1470c20440410820441c00000400c10004841c00003041cc1000820cd0001c01c184b0400812830430c10c724804300008a0880c83073441860000c30002020c50820c00400810001c01411870c22460001070c12443000c41070ca0000810c41032073430003410410880440c30002842801410c30000c0
private theorem rows19_128 : rowCheckAll 19 1571 w19_128 gaps128_256 = true := by decide +kernel
private theorem primes19_128 : primeRows (psOf 19 1571 w19_128 gaps128_256) := by decide +kernel
private theorem wk19_128 : Work 19 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target19) rows19_128 primes19_128
private def gaps256_269 : List ℕ := decode 64 0x61460c70c21c50c40c2 13
private theorem gapOK256_269 : gapScan 3623 3847 gaps256_269 = true := by decide +kernel
private def w19_256 : ℕ := 0x411032411123c4142040182043544085085106
private theorem rows19_256 : rowCheckAll 19 3623 w19_256 gaps256_269 = true := by decide +kernel
private theorem primes19_256 : primeRows (psOf 19 3623 w19_256 gaps256_269) := by decide +kernel
private theorem wk19_256 : Work 19 3623 3847 :=
  block gapOK256_269 (by omega) (targetPrime target19) rows19_256 primes19_256
private theorem ans19 : (a 19).Prime ∧ (a 19+4).Prime :=
  answerOne target19 (primeRows_sound cousin19 (by simp)) (workJoin (workJoin wk19_0 wk19_128) wk19_256)
private theorem target20 : Target 20 1447 1451 28979 := by decide +kernel
private theorem cousin20 : primeRows [1451] := by decide +kernel
private def gaps0_115 : List ℕ := decode 64 0x20c11882820c10c20451c22440831c50c11830c20c70830451c20450450450c10c62420430870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 115
private theorem gapOK0_115 : gapScan 3 1447 gaps0_115 = true := by decide +kernel
private def w20_0 : ℕ := 0x2460c100024028624c0c10c70001460c10002400801c90401020c40c11c50400c40002450804860c10841850c60400000c10cb1c00002410000870001811410000801463420c10000801411c20840400840000c63c21401412401400840891800c10000c40002011c00000400000402010460003c21410c11491060001c50c21841000401410000c20451801800400002c00c20c60002400000400000400002411410000c2040000040000000
private theorem rows20_0 : rowCheckAll 20 3 w20_0 gaps0_115 = true := by decide +kernel
private theorem primes20_0 : primeRows (psOf 20 3 w20_0 gaps0_115) := by decide +kernel
private theorem wk20_0 : Work 20 3 1447 :=
  block gapOK0_115 (by omega) (targetPrime target20) rows20_0 primes20_0
private theorem ans20 : (a 20).Prime ∧ (a 20+4).Prime :=
  answerOne target20 (primeRows_sound cousin20 (by simp)) wk20_0
private theorem target21 : Target 21 13963 13967 293263 := by decide +kernel
private theorem cousin21 : primeRows [13967] := by decide +kernel
private def w21_0 : ℕ := 0x880c21820c21451481010001451c13050002411c40000410c124404a0880001040410001452442c51840c50441820442411480001850c20c52c80c20912c50820001c13c518200008b0000410000410440003441450440c10001011821822811451c10000820411c41c10440440410c11012810000c50000c21c10000820000820411c40000440c218508204400014b2050411821010440000440880820c21010000440c21840001010000c10000c20001451c10001820410000c2000000
private theorem rows21_0 : rowCheckAll 21 3 w21_0 gaps0_128 = true := by decide +kernel
private theorem primes21_0 : primeRows (psOf 21 3 w21_0 gaps0_128) := by decide +kernel
private theorem wk21_0 : Work 21 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target21) rows21_0 primes21_0
private def w21_128 : ℕ := 0x1451104450c21452811c11452810442440000c118d1480c818a00020214b0000440970c20412022422480003040001451010000c80c10003440412480531c10c114b1010d10821010c224b3052411040c20c50001820c10001820410001041820411450410003c50410c50c20c52020440410410441450001011820cd1040820820003010000414c130514518218a0003c21452812c20c20000c81850ca18218404a1480000c15420c108214500004130104110d0440000c10c5101281000182
private theorem rows21_128 : rowCheckAll 21 1571 w21_128 gaps128_256 = true := by decide +kernel
private theorem primes21_128 : primeRows (psOf 21 1571 w21_128 gaps128_256) := by decide +kernel
private theorem wk21_128 : Work 21 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target21) rows21_128 primes21_128
private def gaps256_384 : List ℕ := decode 64 0x2481c60810842072010830450421c30c308324118518c04c0811470c20c70831030810c51020c31082880c11821c50c31030812430841460431850c11881c60cb0c31030c23450c40c20c71820c12450430810812c30461460c70c21c50c40c2 128
private theorem gapOK256_384 : gapScan 3623 5779 gaps256_384 = true := by decide +kernel
private def w21_256 : ℕ := 0xc108804430104400028114b0442810820001c11040000c20003530821041851855410c13880000820501011820000880ca0001453821c114508824110408b0820c22420001040c10c22021040c21013c21040c20c50001482442021c418218a0411840c20000410c20440c11450440002413821840820001c40820820c21450440911010c110424208818504108b1451c13c51820441d01821040001c10c10000824c10001820002020ca0003c12410c21c120518418a104053182041182082
private theorem rows21_256 : rowCheckAll 21 3623 w21_256 gaps256_384 = true := by decide +kernel
private theorem primes21_256 : primeRows (psOf 21 3623 w21_256 gaps256_384) := by decide +kernel
private theorem wk21_256 : Work 21 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target21) rows21_256 primes21_256
private def gaps384_512 : List ℕ := decode 64 0xc61c51cc0c60831810cb40804504204b0480430860c61020c708a3c51862411820451c21861890430870830420c90421030890450c310b1030c528308708304e2863030841430c31021090812430832830c5048045303045183102043144081 128
private theorem gapOK384_512 : gapScan 5779 8123 gaps384_512 = true := by decide +kernel
private def w21_384 : ℕ := 0x440c11010c81042cb08210110124408200024108218238500008200004400048100010400020518b0c20c50820c52410c10c504408824424a0ca0c110400004114500008824108814b3850419040000c12051822411040000cd1c44420000411450821842050000415020c80821823041844c10c80d12440c20820412440000822020880410c11010910913c40410c50443051c40820c10000442440c234414510118414b00024a0000c11454810000440c51480441840000c50c1385281000
private theorem rows21_384 : rowCheckAll 21 5779 w21_384 gaps384_512 = true := by decide +kernel
private theorem primes21_384 : primeRows (psOf 21 5779 w21_384 gaps384_512) := by decide +kernel
private theorem wk21_384 : Work 21 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target21) rows21_384 primes21_384
private def gaps512_640 : List ℕ := decode 64 0xc72010830450cc0420c70810830c720a2421050430c20c708304518114a2430812090421c50c30460831031471410872c31810c91860c60842010870831c91411820c30450481030c22441411891410cf1410c204818d1411850c31c3081146 128
private theorem gapOK512_640 : gapScan 8123 10343 gaps512_640 = true := by decide +kernel
private def w21_512 : ℕ := 0x1840822c80000413010002020c218b0001484011cd1010000441c148504104a10124a0412051c400018430a0820410820440820002812c500024220530424a0c10002c80820001c10c224830b0c10001c10880411c424820218b0410003c23c52c21c12c50002810441c10503112501c114b0c200010118409118424118510100020810418b20500010100010138820510118204104410400018b4810410001040c104a00024a0c10001482020ca7480000820940820410442410d10000c1185
private theorem rows21_512 : rowCheckAll 21 8123 w21_512 gaps512_640 = true := by decide +kernel
private theorem primes21_512 : primeRows (psOf 21 8123 w21_512 gaps512_640) := by decide +kernel
private theorem wk21_512 : Work 21 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target21) rows21_512 primes21_512
private def gaps640_768 : List ℕ := decode 64 0x1c50492030c70872420c40830421cf0c80453c30c31022851832472011440c50c11441411820451812430c57021c60840c20c11411430c420a0c30870814431c32010c30c518408a2430840831081c81031411410c308114a08720318120708c 128
private theorem gapOK640_768 : gapScan 10343 12791 gaps640_768 = true := by decide +kernel
private def w21_640 : ℕ := 0x1452020004810c21820c50412021450c13c10c108210114500018528d20518228d0001013441840941c10ca1c41850c16850c818408224d0002900ca1010c22c80000410c54c10000c23c800008b0c20000411450c51c11842420c524404124110418a2c20000d70001101ca04120b10d1040411840c22440410003c22815c228d1850001822c50441c10c11840410c21451451c40c119078a08210120204104a04424400010100020210118200008824b3c20c220824404100010104a3440c1
private theorem rows21_640 : rowCheckAll 21 10343 w21_640 gaps640_768 = true := by decide +kernel
private theorem primes21_640 : primeRows (psOf 21 10343 w21_640 gaps640_768) := by decide +kernel
private theorem wk21_640 : Work 21 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target21) rows21_640 primes21_640
private def gaps768_830 : List ℕ := decode 64 0x2060450451c60890421c314108d08718b18318328320708124608a2010c20420451812452411410c2241081093182 62
private theorem gapOK768_830 : gapScan 12791 13963 gaps768_830 = true := by decide +kernel
private def w21_768 : ℕ := 0x530c80000c10003c13851010500820001480824422110000c51c11850ca50514518224a3cb48404404a2812c51840000820c11452410530001820440000440000c810100015418454a00008200004a0880d100030800018518b1c1688
private theorem rows21_768 : rowCheckAll 21 12791 w21_768 gaps768_830 = true := by decide +kernel
private theorem primes21_768 : primeRows (psOf 21 12791 w21_768 gaps768_830) := by decide +kernel
private theorem wk21_768 : Work 21 12791 13963 :=
  block gapOK768_830 (by omega) (targetPrime target21) rows21_768 primes21_768
private theorem ans21 : (a 21).Prime ∧ (a 21+4).Prime :=
  answerOne target21 (primeRows_sound cousin21 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk21_0 wk21_128) wk21_256) wk21_384) wk21_512) wk21_640) wk21_768)
private theorem target22 : Target 22 1087 1091 23971 := by decide +kernel
private theorem cousin22 : primeRows [1091] := by decide +kernel
private def gaps0_92 : List ℕ := decode 64 0x1830c20c70830451c20450450450c10c62420430870860c10c30c20c40841850420420c11410832410c20c41411830830c30430c20c30430c20450450420420c10c2042041 92
private theorem gapOK0_92 : gapScan 3 1087 gaps0_92 = true := by decide +kernel
private def w22_0 : ℕ := 0x2030c20c008224724024504400008b0c00410000c400014b00014b0c10000c21831463040003832412063411010820001400802030410411c53c11c20830c10001070000851c70001450001420c20c10001830c20411800850001051461010411850410000802030820411c40000800c21010000c40001010000410000410c10000801840000c2000000
private theorem rows22_0 : rowCheckAll 22 3 w22_0 gaps0_92 = true := by decide +kernel
private theorem primes22_0 : primeRows (psOf 22 3 w22_0 gaps0_92) := by decide +kernel
private theorem wk22_0 : Work 22 3 1087 :=
  block gapOK0_92 (by omega) (targetPrime target22) rows22_0 primes22_0
private theorem ans22 : (a 22).Prime ∧ (a 22+4).Prime :=
  answerOne target22 (primeRows_sound cousin22 (by simp)) wk22_0
private theorem target23 : Target 23 8863 8867 203911 := by decide +kernel
private theorem cousin23 : primeRows [8867] := by decide +kernel
private def w23_0 : ℕ := 0x1011001830850410411420000c41810c40000c20820000811511441421420002470440002c52010c52900431823c11441451040001cc1810c01810c20431421820000c10400410000410001840003c51420000840840840820000c61420c30440c70410001810810400852c50430821c01c30820000c10001421c70000c50000822410c20000401811c70461c10000491030c40410410410002040811870c2041000084301041000241000145000047000202041000081104000082000000
private theorem rows23_0 : rowCheckAll 23 3 w23_0 gaps0_128 = true := by decide +kernel
private theorem primes23_0 : primeRows (psOf 23 3 w23_0 gaps0_128) := by decide +kernel
private theorem wk23_0 : Work 23 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target23) rows23_0 primes23_0
private def w23_128 : ℕ := 0x28008d18110608718a20204624310d0d10003c10810820410c20001440880000c43014413403011420d00000c40002512020000c75420000410881442450c20443c51c02050810c40881030870c10811802870001451840000870880000c11040880812050000c41001410880c41881880c738a0810820000c53c40461011030820004810000401840c10820c53850002028450440840850002c14010810911813010c40000410840c41c10c70000c034c1c018014200018040118410a000244
private theorem rows23_128 : rowCheckAll 23 1571 w23_128 gaps128_256 = true := by decide +kernel
private theorem primes23_128 : primeRows (psOf 23 1571 w23_128 gaps128_256) := by decide +kernel
private theorem wk23_128 : Work 23 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target23) rows23_128 primes23_128
private def w23_256 : ℕ := 0x3030820520c31870000c22040411c01c10001810850000440001870c42012410401010c20820001c310a0850c10001c33c80000c10c30490c71450c03041c118414114200038a28408404748d0411001480810ca4040002431810c00821421871c05c12480000c00c318e24710a0c40000c63030c42c80001841c11031060401823041422c428340004d10c1013071811030c11820810400851840002801010003c60820000410001041040000c01450410910c04472481c614210134010c2c2
private theorem rows23_256 : rowCheckAll 23 3623 w23_256 gaps256_384 = true := by decide +kernel
private theorem primes23_256 : primeRows (psOf 23 3623 w23_256 gaps256_384) := by decide +kernel
private theorem wk23_256 : Work 23 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target23) rows23_256 primes23_256
private def w23_384 : ℕ := 0x470c10404010c11000c33040851420d30002c40822c70440000ca0000410002050000c70002010c51823041421800c70440c01421472010c40414481450001410470001421411c73410881010820000c10c548308218200008504140100020508a1832843470000442080561471c11c32446013881c02410410870822480001c70c32011800930881c30850cd0413020c32050c10430c70002440c60442c20c42831812020001c70001010411010000c40cd0410432c20000840c20930c7000
private theorem rows23_384 : rowCheckAll 23 5779 w23_384 gaps384_512 = true := by decide +kernel
private theorem primes23_384 : primeRows (psOf 23 5779 w23_384 gaps384_512) := by decide +kernel
private theorem wk23_384 : Work 23 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target23) rows23_384 primes23_384
private def gaps512_554 : List ℕ := decode 64 0x1820c30450481030c22441411891410cf1410c204818d1411850c31c3081146 42
private theorem gapOK512_554 : gapScan 8123 8863 gaps512_554 = true := by decide +kernel
private def w23_512 : ℕ := 0xc319114518100020500008518708a1cf2c24c42c40c10001800ca14200014404630a0000460c50000850880520c10000c01422c81811830460c40002410c7
private theorem rows23_512 : rowCheckAll 23 8123 w23_512 gaps512_554 = true := by decide +kernel
private theorem primes23_512 : primeRows (psOf 23 8123 w23_512 gaps512_554) := by decide +kernel
private theorem wk23_512 : Work 23 8123 8863 :=
  block gapOK512_554 (by omega) (targetPrime target23) rows23_512 primes23_512
private theorem ans23 : (a 23).Prime ∧ (a 23+4).Prime :=
  answerOne target23 (primeRows_sound cousin23 (by simp)) (workJoin (workJoin (workJoin (workJoin wk23_0 wk23_128) wk23_256) wk23_384) wk23_512)
private theorem target24 : Target 24 1999 2003 48023 := by decide +kernel
private theorem cousin24 : primeRows [2003] := by decide +kernel
private def w24_0 : ℕ := 0x1813010c504108810110a0000c10410440002810820000c20851820410820001482420002411451423020c11811011c13c11840003820441810441ca0880411010000c20412810000470000c10000411840000c10c20440c10000440880441042410850000ca0c22451422440c12c20441c70c80001450001010470000c100008b0c20410000c20411880c10c500014204a1420442410850000c50410c10c70820000c10410440000c20000410001840000410c50002410820000c1000000
private theorem rows24_0 : rowCheckAll 24 3 w24_0 gaps0_128 = true := by decide +kernel
private theorem primes24_0 : primeRows (psOf 24 3 w24_0 gaps0_128) := by decide +kernel
private theorem wk24_0 : Work 24 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target24) rows24_0 primes24_0
private def gaps128_154 : List ℕ := decode 64 0xc21c51870811440831811831862012420c6042 26
private theorem gapOK128_154 : gapScan 1571 1999 gaps128_154 = true := by decide +kernel
private def w24_128 : ℕ := 0xc21422413012c20850c50001450c11810c51820000410c40c82020850001871820881c400024a
private theorem rows24_128 : rowCheckAll 24 1571 w24_128 gaps128_154 = true := by decide +kernel
private theorem primes24_128 : primeRows (psOf 24 1571 w24_128 gaps128_154) := by decide +kernel
private theorem wk24_128 : Work 24 1571 1999 :=
  block gapOK128_154 (by omega) (targetPrime target24) rows24_128 primes24_128
private theorem ans24 : (a 24).Prime ∧ (a 24+4).Prime :=
  answerOne target24 (primeRows_sound cousin24 (by simp)) (workJoin wk24_0 wk24_128)
private theorem target25 : Target 25 8167 8171 204251 := by decide +kernel
private theorem cousin25 : primeRows [8171] := by decide +kernel
private def w25_0 : ℕ := 0x4b0870c32421021821860000812c108600010210e00004c1c20c10421430000461020001492470ce28210308c2480c31c210200024409004614638c3060c90d50002030870420000d20000c30001c20c80002430c31030420000843830840862030420000431090c33021021470420810461c200014c0001431460000420002060c32030000c30860860432cc0001810c10860c31431c20001810c30421820890001810840860000420000420000420000422430001830c3000182000000
private theorem rows25_0 : rowCheckAll 25 3 w25_0 gaps0_128 = true := by decide +kernel
private theorem primes25_0 : primeRows (psOf 25 3 w25_0 gaps0_128) := by decide +kernel
private theorem wk25_0 : Work 25 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target25) rows25_0 primes25_0
private def w25_128 : ℕ := 0x430843c73071921860c908714418608900018618308604248b0000c606000018604228614d1020480c90002c30001020570005c11c200010844908120628211114c0c904228318b1431413010c42010811820000c61830003c43830000c11c21020460c30000c60c41030420c90480ce5461090932c30002090430c11830c60c30000c80000461441411822092820000860ce1820431830001091860810c60c60930480000422c10c30c804200004314430704320300028604234e0c800014c
private theorem rows25_128 : rowCheckAll 25 1571 w25_128 gaps128_256 = true := by decide +kernel
private theorem primes25_128 : primeRows (psOf 25 1571 w25_128 gaps128_256) := by decide +kernel
private theorem wk25_128 : Work 25 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target25) rows25_128 primes25_128
private def w25_256 : ℕ := 0x2530c30c60c61820002821032c30c11c20001020860002030003090c60c32013c90861021490001030481cb0420000843c30004024410c11430c80430480892440c30c80001411020432420481881413832011c20c30000cd0c314d18b0c814c3c14810860001411c62c60462421c20000431030c618c0001030c80870460811460422c310309608404b0c11c23023090463c60c30810461c218200020414900018614c00038300038308c0003070423020c80810813c3249048486141103102
private theorem rows25_256 : rowCheckAll 25 3623 w25_256 gaps256_384 = true := by decide +kernel
private theorem primes25_256 : primeRows (psOf 25 3623 w25_256 gaps256_384) := by decide +kernel
private theorem wk25_256 : Work 25 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target25) rows25_256 primes25_256
private def w25_384 : ℕ := 0x1860420840421cc3070c92c10ce1022820000c33c61813c20000420000c80001460002480001861021021432480c318808948110208430c1021830861020000c414300020340308604218c1822430000431463461020c60000c80421430000c83010464c20480000c62822822012430c91c90815032010870c30c12520890003831471830840c124c14455118624204818604b20d0840420000811180482031831871030510000c30001493020860001820422420845c60000810c80c11c2000
private theorem rows25_384 : rowCheckAll 25 5779 w25_384 gaps384_512 = true := by decide +kernel
private theorem primes25_384 : primeRows (psOf 25 5779 w25_384 gaps384_512) := by decide +kernel
private theorem wk25_384 : Work 25 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target25) rows25_384 primes25_384
private def gaps512_514 : List ℕ := decode 64 0x146 2
private theorem gapOK512_514 : gapScan 8123 8167 gaps512_514 = true := by decide +kernel
private def w25_512 : ℕ := 0x5719b
private theorem rows25_512 : rowCheckAll 25 8123 w25_512 gaps512_514 = true := by decide +kernel
private theorem primes25_512 : primeRows (psOf 25 8123 w25_512 gaps512_514) := by decide +kernel
private theorem wk25_512 : Work 25 8123 8167 :=
  block gapOK512_514 (by omega) (targetPrime target25) rows25_512 primes25_512
private theorem ans25 : (a 25).Prime ∧ (a 25+4).Prime :=
  answerOne target25 (primeRows_sound cousin25 (by simp)) (workJoin (workJoin (workJoin (workJoin wk25_0 wk25_128) wk25_256) wk25_384) wk25_512)
private theorem target26 : Target 26 7687 7691 199931 := by decide +kernel
private theorem cousin26 : primeRows [7691] := by decide +kernel
private def w26_0 : ℕ := 0x1020410c50c214904b1c20000ca0c42450001821050004423000821020c90000c52000000891853002821850c51401821021050002c228a0c418834b1c10453800000800c12000000800002420000c61400002050440c13c00000820c61010860860800001010820411820801012c00850850450000860000861400000800000482422820000411c210504418000028d1880860451081400000443011401021c50000c10823800000c20001850001400001020800000c1080000045000000
private theorem rows26_0 : rowCheckAll 26 3 w26_0 gaps0_128 = true := by decide +kernel
private theorem primes26_0 : primeRows (psOf 26 3 w26_0 gaps0_128) := by decide +kernel
private theorem wk26_0 : Work 26 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target26) rows26_0 primes26_0
private def w26_128 : ℕ := 0x1810850441041012090800c13cb1051850001020cb0861860cc0005451800000820cb04a2440860c51490002420000c61820000d11020000451020447822821401800440480c104518218114e1010c12961400001020c900004408000010a0861860440cf0000450c51420d20c61c82402820c21013c60001cb0c104114018404b0002c000004118b1c10c52821860003c004810248118600004408648a1401850c12000003801040c21801c20000c40c114518108c00010108908f045000140
private theorem rows26_128 : rowCheckAll 26 1571 w26_128 gaps128_256 = true := by decide +kernel
private theorem primes26_128 : primeRows (psOf 26 1571 w26_128 gaps128_256) := by decide +kernel
private theorem wk26_128 : Work 26 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target26) rows26_128 primes26_128
private def w26_256 : ℕ := 0x1c130b0850c104e00008624108608514000010204e0000800003060c52842cb1010482820cf0000411081861050001072060000c25020910481403020892420c504408000024224b1452003081491420890c510248200004d1400851402c01880850441850000c21cd1400410c61850000c23c53421800003052004870c42410510cb24910110438e0c52811881050441c41801081c10411081800000c704500008b1400000480000c22060000880c218b1801c40411c21010453020410c50c2
private theorem rows26_256 : rowCheckAll 26 3623 w26_256 gaps256_384 = true := by decide +kernel
private theorem primes26_256 : primeRows (psOf 26 3623 w26_256 gaps256_384) := by decide +kernel
private theorem wk26_256 : Work 26 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target26) rows26_256 primes26_256
private def gaps384_491 : List ℕ := decode 64 0xb0480430860c61020c708a3c51862411820451c21861890430870830420c90421030890450c310b1030c528308708304e2863030841430c31021090812430832830c5048045303045183102043144081 107
private theorem gapOK384_491 : gapScan 5779 7687 gaps384_491 = true := by decide +kernel
private def w26_384 : ℕ := 0x5c00000450000c12c02421863c038514c0c204118018e5442002c01080c20000c11850000c218704514010218820000024210254504b1490002c61802000001824076cb0801c20000c208604b1013c20c50ca0c108c1480444c22413c21400003090c50c104708218218b0c524f0890454040800c40441460004c13011851802414841810c20000c50000801021020000c21460452451c50001011020c1045000
private theorem rows26_384 : rowCheckAll 26 5779 w26_384 gaps384_491 = true := by decide +kernel
private theorem primes26_384 : primeRows (psOf 26 5779 w26_384 gaps384_491) := by decide +kernel
private theorem wk26_384 : Work 26 5779 7687 :=
  block gapOK384_491 (by omega) (targetPrime target26) rows26_384 primes26_384
private theorem ans26 : (a 26).Prime ∧ (a 26+4).Prime :=
  answerOne target26 (primeRows_sound cousin26 (by simp)) (workJoin (workJoin (workJoin wk26_0 wk26_128) wk26_256) wk26_384)
private theorem target27 : Target 27 8443 8447 228023 := by decide +kernel
private theorem cousin27 : primeRows [8447] := by decide +kernel
private def w27_0 : ℕ := 0x892062430c20450420c00000801460830001831830001020420803ce1400000c31020000c628230008010215b0c01801052c60000801020c80420c318024c1820000420480c30002450001020000c61830002032482420800000ce0420830801430c00003420c81050421c20c22060801051c200008000008608000010200014f2093000000831461400c30450002c01431800c03890c00002030c30422090420000c00c30800001830000800001430000c30420001400c2000042000000
private theorem rows27_0 : rowCheckAll 27 3 w27_0 gaps0_128 = true := by decide +kernel
private theorem primes27_0 : primeRows (psOf 27 3 w27_0 gaps0_128) := by decide +kernel
private theorem wk27_0 : Work 27 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target27) rows27_0 primes27_0
private def w27_128 : ℕ := 0x2481050c00d208330c0800833021081520003030c33c01c20800001400890003c30420c204208628208300008300010218000024014600008004b0830c90c30800cb2000420c33021821401820c21430cb10b0001820800001c510b00008020030e0c00450001430c62881c20c01800c01c204e2c00c20001462464400c020004b0001050002521890c530018318200034218610508308000014c18b1431020834880c20001400833802820c20001432c924038325200008318b080080000086
private theorem rows27_128 : rowCheckAll 27 1571 w27_128 gaps128_256 = true := by decide +kernel
private theorem primes27_128 : primeRows (psOf 27 1571 w27_128 gaps128_256) := by decide +kernel
private theorem wk27_128 : Work 27 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target27) rows27_128 primes27_128
private def w27_256 : ℕ := 0x452032c01461850001431860800801430002031400001050000c204508018214008608020000024504e0421460000c90800000d80861050860420421402031801c50c900010814f14314904b08914018008014318300020604204e14c0865462062430c20000c204504b0c008c1020001050450801850003860c31c20422491050803061c22851080451820c30800c814914044c0800c210e0c00000421c50001861850000c20000c20c00003c23141020420c80510c80c20c03c31464c2045
private theorem rows27_256 : rowCheckAll 27 3623 w27_256 gaps256_384 = true := by decide +kernel
private theorem primes27_256 : primeRows (psOf 27 3623 w27_256 gaps256_384) := by decide +kernel
private theorem wk27_256 : Work 27 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target27) rows27_256 primes27_256
private def w27_384 : ℕ := 0xc508318634e1c50cc2030c014320008000008010218624000040500008300010500008000004528224324018f04e30b0483020861c80c00c20c21402850003cc1020000c528808f20008054224b0001831820c210509200014308f1c500010214f0801406050000803860c31801461050c21830c30952430420420c20c20001820540801021830c308008924c0c62000802820cc24308000044030504508320324308014900010b0001821433000000450c31820831c20000c51823034c2000
private theorem rows27_384 : rowCheckAll 27 5779 w27_384 gaps384_512 = true := by decide +kernel
private theorem primes27_384 : primeRows (psOf 27 5779 w27_384 gaps384_512) := by decide +kernel
private theorem wk27_384 : Work 27 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target27) rows27_384 primes27_384
private def gaps512_530 : List ℕ := decode 64 0xc204818d1411850c31c3081146 18
private theorem gapOK512_530 : gapScan 8123 8443 gaps512_530 = true := by decide +kernel
private def w27_512 : ℕ := 0xc31c20000c014914610b0003002064022490c014604b00008024c
private theorem rows27_512 : rowCheckAll 27 8123 w27_512 gaps512_530 = true := by decide +kernel
private theorem primes27_512 : primeRows (psOf 27 8123 w27_512 gaps512_530) := by decide +kernel
private theorem wk27_512 : Work 27 8123 8443 :=
  block gapOK512_530 (by omega) (targetPrime target27) rows27_512 primes27_512
private theorem ans27 : (a 27).Prime ∧ (a 27+4).Prime :=
  answerOne target27 (primeRows_sound cousin27 (by simp)) (workJoin (workJoin (workJoin (workJoin wk27_0 wk27_128) wk27_256) wk27_384) wk27_512)
private theorem target28 : Target 28 2707 2711 75883 := by decide +kernel
private theorem cousin28 : primeRows [2711] := by decide +kernel
private def w28_0 : ℕ := 0x1491001871050831020420001830c33c200008c0830000840c20c00420800002400c60000c30c00832821c30833051501464820001092830870800c30c00c01400003450c33830000420001830000890800000c40c01c048000028004208718314c0800001830841031830421001400c01091400000800000c90450001cb0002402422030001c60c31401c30c20001800c028b0421020800000432042401020c00000c00431400000c00000830000420000420800000430c0000140000000
private theorem rows28_0 : rowCheckAll 28 3 w28_0 gaps0_128 = true := by decide +kernel
private theorem primes28_0 : primeRows (psOf 28 3 w28_0 gaps0_128) := by decide +kernel
private theorem wk28_0 : Work 28 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target28) rows28_0 primes28_0
private def gaps128_200 : List ℕ := decode 64 0x830430810ce0c70810872420c60c31031410871851020480462431430c11460c40810c21c51870811440831811831862012420c6042 72
private theorem gapOK128_200 : gapScan 1571 2707 gaps128_200 = true := by decide +kernel
private def w28_128 : ℕ := 0x1c24400000491400000c30800421c318e0000c20c308a1020831050c01830c31c30800001461090460c21c00830001850000430931c00422c30c00000450c30c23000c00001803061000830420437800003000430c02c30420001c62c70c00840800000c73c24c2146000240
private theorem rows28_128 : rowCheckAll 28 1571 w28_128 gaps128_200 = true := by decide +kernel
private theorem primes28_128 : primeRows (psOf 28 1571 w28_128 gaps128_200) := by decide +kernel
private theorem wk28_128 : Work 28 1571 2707 :=
  block gapOK128_200 (by omega) (targetPrime target28) rows28_128 primes28_128
private theorem ans28 : (a 28).Prime ∧ (a 28+4).Prime :=
  answerOne target28 (primeRows_sound cousin28 (by simp)) (workJoin wk28_0 wk28_128)
private theorem target29 : Target 29 2203 2207 63907 := by decide +kernel
private theorem cousin29 : primeRows [2207] := by decide +kernel
private def w29_0 : ℕ := 0xc930609508118c0c40870001020833010000c70c100008308418f0c92c10001021440000431081062043420c30c30830c11410000c33033021471440830ca1410000840480810000c60003810000c70c60000830c90c20430002060870421831871060000420c20450431412421831460c524100008100004318600008d0000812830c30000c22040c10451060000c30c20431810c40840000c30421c60492070002031c51410002c40000c1000141000183201000042084000103000000
private theorem rows29_0 : rowCheckAll 29 3 w29_0 gaps0_128 = true := by decide +kernel
private theorem primes29_0 : primeRows (psOf 29 3 w29_0 gaps0_128) := by decide +kernel
private theorem wk29_0 : Work 29 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target29) rows29_0 primes29_0
private def gaps128_167 : List ℕ := decode 64 0x62431430c11460c40810c21c51870811440831811831862012420c6042 39
private theorem gapOK128_167 : gapScan 1571 2203 gaps128_167 = true := by decide +kernel
private def w29_128 : ℕ := 0xc21461850810c40c10001090872c104b0c30000cb28908324108704218700014718c0431860c10000c50c20861c20c70002c60991441090000c7
private theorem rows29_128 : rowCheckAll 29 1571 w29_128 gaps128_167 = true := by decide +kernel
private theorem primes29_128 : primeRows (psOf 29 1571 w29_128 gaps128_167) := by decide +kernel
private theorem wk29_128 : Work 29 1571 2203 :=
  block gapOK128_167 (by omega) (targetPrime target29) rows29_128 primes29_128
private theorem ans29 : (a 29).Prime ∧ (a 29+4).Prime :=
  answerOne target29 (primeRows_sound cousin29 (by simp)) (workJoin wk29_0 wk29_128)
private theorem target30 : Target 30 11083 11087 332567 := by decide +kernel
private theorem cousin30 : primeRows [11087] := by decide +kernel
private def w30_0 : ℕ := 0x2401441031003c30c01830001c00432430001091470001030c00c40c90c400014418d0001030c03003cf0c714728324310008a0001000c02432800cf2c70491000001c01c32890001440001030000c00490000c70430c00c00000c70c40c024418c0430000c40430c01000430871831000491000001000001442800002400000871c30c00001441c02042401c30000c91440c40c41440430001031442430c40c000014408a0c000008a0001c30000c00000430430001441c0000100000000
private theorem rows30_0 : rowCheckAll 30 3 w30_0 gaps0_128 = true := by decide +kernel
private theorem primes30_0 : primeRows (psOf 30 3 w30_0 gaps0_128) := by decide +kernel
private theorem wk30_0 : Work 30 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target30) rows30_0 primes30_0
private def w30_128 : ℕ := 0xc03840ca04310014408d1c01001030c900008a1841870c424000014a0c40001c31872431001840d31000002440004c904300020a1c30000c71831921030ca4c00435441c02801c31cf04934f1830c008a0c000004c1000001440430000c00c02432432830002402d31440c00cc0c40c90c01830430ca00010308a1c02431002040002070002401030d31000c00c40002890ca3000c00c00001000c41830431c33032400001c01471891000c00001832191c03c0183000183280087100000043
private theorem rows30_128 : rowCheckAll 30 1571 w30_128 gaps128_256 = true := by decide +kernel
private theorem primes30_128 : primeRows (psOf 30 1571 w30_128 gaps128_256) := by decide +kernel
private theorem wk30_128 : Work 30 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target30) rows30_128 primes30_128
private def w30_256 : ℕ := 0x18414d2432832400001470c70c40c71000001842400001c30002441441840ca0ca0c010004c0002043072401830000c00490001030490c90961030c03004802442431000000431003001c31210c02040cf2401c024a0001000430c41841c00491001840c00002041c31002131090870003c00432c71030002040c03c90c02132070c40c92801831c35470c00c018d1cc2404c30c41000c01441830000c40c00001471830002800000c018400034018d0c00c00871440c728044d0c91c3043144
private theorem rows30_256 : rowCheckAll 30 3623 w30_256 gaps256_384 = true := by decide +kernel
private theorem primes30_256 : primeRows (psOf 30 3623 w30_256 gaps256_384) := by decide +kernel
private theorem wk30_256 : Work 30 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target30) rows30_256 primes30_256
private def w30_384 : ℕ := 0x1830870c018318414710008a2400cf04300018d10908a04300018400018300008d0000c00005430c710318410f0432cd48008d0431441030c01c30491c00002401840001cc0c01c01441c01c31c00000c01471831870c40000c404c0c000031b08704c0cf0cc0002440490431840c70c42800c01031c01c33c00c40c42430000492c72400d30c404308a3402c41031530431442832430430004030873c01032042441001470001000001c30430c00002402431835830c000008a04c243280000
private theorem rows30_384 : rowCheckAll 30 5779 w30_384 gaps384_512 = true := by decide +kernel
private theorem primes30_384 : primeRows (psOf 30 5779 w30_384 gaps384_512) := by decide +kernel
private theorem wk30_384 : Work 30 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target30) rows30_384 primes30_384
private def w30_512 : ℕ := 0x5801002d600008d1c30000431000430004870ca0491c00000c40c70d91c30871002401000491840001872040490c424418318900010f1870001cc1031c010014a0003c00430001c06c30c01441c30001832071c00c01441c01831840001930c02830433c00001c304c4841440c71c01000cf1c30002c42403491000871090430001891c01473400000c00003000c72041c30432442801440002041c33840000870c404300008a2400000c020710904c00004c04c1000870c41832800000c0043
private theorem rows30_512 : rowCheckAll 30 8123 w30_512 gaps512_640 = true := by decide +kernel
private theorem primes30_512 : primeRows (psOf 30 8123 w30_512 gaps512_640) := by decide +kernel
private theorem wk30_512 : Work 30 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target30) rows30_512 primes30_512
private def gaps640_680 : List ℕ := decode 64 0xc30c518408a2430840831081c81031411410c308114a08720318120708c 40
private theorem gapOK640_680 : gapScan 10343 11083 gaps640_680 = true := by decide +kernel
private def w30_640 : ℕ := 0xc418c1831031c30c420448024934c2432831831c03001844c04802441c00870001000001441c330c0002402402432491c304330a000187109043480
private theorem rows30_640 : rowCheckAll 30 10343 w30_640 gaps640_680 = true := by decide +kernel
private theorem primes30_640 : primeRows (psOf 30 10343 w30_640 gaps640_680) := by decide +kernel
private theorem wk30_640 : Work 30 10343 11083 :=
  block gapOK640_680 (by omega) (targetPrime target30) rows30_640 primes30_640
private theorem ans30 : (a 30).Prime ∧ (a 30+4).Prime :=
  answerOne target30 (primeRows_sound cousin30 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin wk30_0 wk30_128) wk30_256) wk30_384) wk30_512) wk30_640)
private theorem target31 : Target 31 3463 3467 107467 := by decide +kernel
private theorem cousin31 : primeRows [3467] := by decide +kernel
private def w31_0 : ℕ := 0xca3c21071c93461c00400001c70c40400001830460000850c02411830c00000820c10000431010c918c0c110310c1811441810000c410130a1c01442413041000001413020490000c70001810001120400001010c21421410001810c014b0810c00810000c20441450430c02810431010820c30002010001001800000840002010431030001011c01c30412400000410440432ca2800400000410470401c33000000c20c40c40000400000c10000400001000c00000410810000c1000000
private theorem rows31_0 : rowCheckAll 31 3 w31_0 gaps0_128 = true := by decide +kernel
private theorem primes31_0 : primeRows (psOf 31 3 w31_0 gaps0_128) := by decide +kernel
private theorem wk31_0 : Work 31 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target31) rows31_0 primes31_0
private def gaps128_244 : List ℕ := decode 64 0x3841430c10c20430870c230304504b2410cb0420c70860c61021c21840c62430810830430810ce0c70810872420c60c31031410871851020480462431430c11460c40810c21c51870811440831811831862012420c6042 116
private theorem gapOK128_244 : gapScan 1571 3463 gaps128_244 = true := by decide +kernel
private def w31_128 : ℕ := 0x3001851062041870001071870001013c70820c50c114d0c10001c00001c33070000411410000c73c40414830c410c0430853cd0c70d30430470820ca1c70820c100048c0c00002420810004821060c41013010000c12441420c03062cd0c11c318218518000004910120518c14b5410000460000820470412011c010c0000cd2403430411410001811030cb1000405c50460000c00c10810460c00000820413c11450400002c5144081147000147
private theorem rows31_128 : rowCheckAll 31 1571 w31_128 gaps128_244 = true := by decide +kernel
private theorem primes31_128 : primeRows (psOf 31 1571 w31_128 gaps128_244) := by decide +kernel
private theorem wk31_128 : Work 31 1571 3463 :=
  block gapOK128_244 (by omega) (targetPrime target31) rows31_128 primes31_128
private theorem ans31 : (a 31).Prime ∧ (a 31+4).Prime :=
  answerOne target31 (primeRows_sound cousin31 (by simp)) (workJoin wk31_0 wk31_128)
private theorem target32 : Target 32 7687 7691 246011 := by decide +kernel
private theorem cousin32 : primeRows [7691] := by decide +kernel
private def w32_0 : ℕ := 0x1c01431021030c438d0810001830c00810002801800003001831400430840002490d200008d1461800401821411830c30c31410000c020318918124004214d0c10000c00c00c30001000001030001033c300004b1881c208a0000c31001820402040c00000c61821401831001430461430c20810000430001c00400002470000812803c10000480c00c31432830000800860401410491840001023020c42430400002090c00840000490000400001830001840c10000c6040000081000000
private theorem rows32_0 : rowCheckAll 32 3 w32_0 gaps0_128 = true := by decide +kernel
private theorem primes32_0 : primeRows (psOf 32 3 w32_0 gaps0_128) := by decide +kernel
private theorem wk32_0 : Work 32 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target32) rows32_0 primes32_0
private def w32_128 : ℕ := 0xc80c00c60801c808708d2820cc14404000028910e1473840430000860460000890c91820c50c30403460000c00001033010001c81800000d01000420401031441c00c02432823ca0c408f08c2c00423c00430001c00810002431410000c31861c014318f0000460423481000400810433001803024410000491cb10e0400422470000c00001821c80c30811843c100014714408104b1c60000c01000861860401c20810000c01c20462490c10000c20451022003030002400c40400c3000043
private theorem rows32_128 : rowCheckAll 32 1571 w32_128 gaps128_256 = true := by decide +kernel
private theorem primes32_128 : primeRows (psOf 32 1571 w32_128 gaps128_256) := by decide +kernel
private theorem wk32_128 : Work 32 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target32) rows32_128 primes32_128
private def w32_256 : ℕ := 0x30b1861433c81830001c30800841c50430002801000002410001810540c33451431440c30c400004220d30310300014c20100024008004e1c00400c51410430c014304f00008940340204c1811002c00431860493810003451810861411441c00c50863000000c00512460cb1410c30000c510204c05b0000c018308014324b2071441030c218218220d50308a2011492003c31001c218304c3030004050400003c20c00001870000c01410001021030430c10c21800c41430460873c004b106
private theorem rows32_256 : rowCheckAll 32 3623 w32_256 gaps256_384 = true := by decide +kernel
private theorem primes32_256 : primeRows (psOf 32 3623 w32_256 gaps256_384) := by decide +kernel
private theorem wk32_256 : Work 32 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target32) rows32_256 primes32_256
private def w32_384 : ℕ := 0x1410003010000424800432010400480871800c00c11024023c11c60c30430000c20430002c40480c31890401002c10001464800c82c10c30001840c10c10000c00c51491c03030000c71411441430ca0801082851c03004800c41020c008100018114338908304520a0c20403460c70841861862460ce44100024608904018d3cc3030c53400000870001c30c01410001030430c1251186000483481042081000
private theorem rows32_384 : rowCheckAll 32 5779 w32_384 gaps384_491 = true := by decide +kernel
private theorem primes32_384 : primeRows (psOf 32 5779 w32_384 gaps384_491) := by decide +kernel
private theorem wk32_384 : Work 32 5779 7687 :=
  block gapOK384_491 (by omega) (targetPrime target32) rows32_384 primes32_384
private theorem ans32 : (a 32).Prime ∧ (a 32+4).Prime :=
  answerOne target32 (primeRows_sound cousin32 (by simp)) (workJoin (workJoin (workJoin wk32_0 wk32_128) wk32_256) wk32_384)
private theorem target33 : Target 33 31387 31391 1035791 := by decide +kernel
private theorem cousin33 : primeRows [31391] := by decide +kernel
private def w33_0 : ℕ := 0x881c10c11811421881480000851040850001010850000c10821932440850002021450001880c124708514210d04124710d0410001011011040822050c11810820000821451420001040003050003014420003850473041420000c404404118110104700008e0c104418d0822840413c20880410000850002440c40000c20000851c10c20001820440442840410001c10c20850410c50820000411c10c20440820000c10c10c10000820001870000410001c10820000821870000c1000000
private theorem rows33_0 : rowCheckAll 33 3 w33_0 gaps0_128 = true := by decide +kernel
private theorem primes33_0 : primeRows (psOf 33 3 w33_0 gaps0_128) := by decide +kernel
private theorem wk33_0 : Work 33 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target33) rows33_0 primes33_0
private def w33_128 : ℕ := 0x820c220204d3050c10c50441c10c22020003072840851041420002c558100008204414224410a1870440001040002411820000ce1420000411884c138204418d1010822450c41820c50410412452410881c70000c11930000d11820001820850ca0822c500010a2051872440470c23042c53011840410003011451820441811420000c700010a29018130709a0c20000c22050471450410000820440441012021c144200014e1013820820c20002050c41480c51ca00014218d0440850000c4
private theorem rows33_128 : rowCheckAll 33 1571 w33_128 gaps128_256 = true := by decide +kernel
private theorem primes33_128 : primeRows (psOf 33 1571 w33_128 gaps128_256) := by decide +kernel
private theorem wk33_128 : Work 33 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target33) rows33_128 primes33_128
private def w33_256 : ℕ := 0x1810850c22442110000442020c218208e0001c10c20002c50001011c12c51c108204404408200018124104d1450002c53c100020230428708e0820c51451041450c16410000c43440851420411041823822022410850003411841811011011041820c10c700024110104118810424700010411f1015c200004124720504d0c20c528a24128d24118a6411c10441043020c10c12c81422451011040003c408200028a0880002450001421450000ca1421480470c51844c418a1420441810411c1
private theorem rows33_256 : rowCheckAll 33 3623 w33_256 gaps256_384 = true := by decide +kernel
private theorem primes33_256 : primeRows (psOf 33 3623 w33_256 gaps256_384) := by decide +kernel
private theorem wk33_256 : Work 33 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target33) rows33_256 primes33_256
private def w33_384 : ℕ := 0x4108510a3cd1421810410c720508508800008248d4480c40004820000820003c100008500028a0852441421821420cd0c41010c41010c208218d18204400014504100018224a1940c220814e0c50000470c11840470c100004d10418a0001c10c210a0410820002472872410473c51010412410440c524434108228730700008214518204404424114214204408e0c28025050470440c20000410c10470c10412080440820002470003070c13c20000852c52c208e0c70000c41ca0441c1000
private theorem rows33_384 : rowCheckAll 33 5779 w33_384 gaps384_512 = true := by decide +kernel
private theorem primes33_384 : primeRows (psOf 33 5779 w33_384 gaps384_512) := by decide +kernel
private theorem wk33_384 : Work 33 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target33) rows33_384 primes33_384
private def w33_512 : ℕ := 0x411422840000440820002c23051c10000411040c10850000440c12020c51840c22841010821cd0000412081942452413c20850000821870000881010c70411810000c51840001450440411881840000cd0ce2411105870820410470001010c20440c51810005440820850471013070cd1821420000c11812021810c21ca0440002410443c40470000410000470ce1012440c50590d91040001c14850410000470c528400034134a0002c20c20c24ca0002411450c43010411040c20002c81c1
private theorem rows33_512 : rowCheckAll 33 8123 w33_512 gaps512_640 = true := by decide +kernel
private theorem primes33_512 : primeRows (psOf 33 8123 w33_512 gaps512_640) := by decide +kernel
private theorem wk33_512 : Work 33 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target33) rows33_512 primes33_512
private def w33_640 : ℕ := 0x4871480003c808e0c10851043413081881452050c71010820003c40440c21880c500028a5052021d00c20c70ca04710104d0ca3c120230400010a3c11cd0c538500004114208200004410a00008514500024824710124424508e10a1881013824c12870820000850003011450c10411012474810ca2840822c200004108825110a5080000911880c52452056c70885843cd0c104118e1541044820c51453010c23820c40004480003051d00850003020850c11840530c2047000385148311101
private theorem rows33_640 : rowCheckAll 33 10343 w33_640 gaps640_768 = true := by decide +kernel
private theorem primes33_640 : primeRows (psOf 33 10343 w33_640 gaps640_768) := by decide +kernel
private theorem wk33_640 : Work 33 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target33) rows33_640 primes33_640
private def gaps768_896 : List ℕ := decode 64 0x2070cc08610234c2010842010831020c12c10810831021842c32470c218418810204204528504534224c1091410c52832012060450451c60890421c314108d08718b18318328320708124608a2010c20420451812452411410c2241081093182 128
private theorem gapOK768_896 : gapScan 12791 15259 gaps768_896 = true := by decide +kernel
private def w33_768 : ℕ := 0x8224e0441012412051193c80c41c104400010a0413c50001480820851810410003010001010001c104418418a08e4010ca0442870415450c51011810c11822452080002450000820852020000850441450851df1812452c200014224718e0c12020001ca0c40000ca0000440c10c40ca1010001843d00ce0850001c13c25480c42481010880441422840822413440442110000c230240a3010820000c10410001c70003440d40001013c20c70002080001420d02870000c700005c0c518a482
private theorem rows33_768 : rowCheckAll 33 12791 w33_768 gaps768_896 = true := by decide +kernel
private theorem primes33_768 : primeRows (psOf 33 12791 w33_768 gaps768_896) := by decide +kernel
private theorem wk33_768 : Work 33 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target33) rows33_768 primes33_768
private def gaps896_1024 : List ℕ := decode 64 0x1470c51c20c11830c80460861c23421810c210224408d1441821050c11850421c30831860432c108a1430c12451c824114430614d2422412c31020c11413841432410c51c91430451c204b0420450460c61821842c40810c90861c30c20c4081 128
private theorem gapOK896_1024 : gapScan 15259 17599 gaps896_1024 = true := by decide +kernel
private def w33_896 : ℕ := 0x14e2841042412841816020001810c23080440000c50c10c220510a0c11010880000440850470d010d2531c10c71043412d16410853c13820001c19050002450413045420c10c50470002c20c20001420850412c81420000c20440c11871420000850822990c50ca1c72410470470000444424010651450001840001041190851011820000823c42411821010c10001872411420001820002020000c20000d418e0412082451871810ca1c71810001880c11870ca3413081424812c20c1247000
private theorem rows33_896 : rowCheckAll 33 15259 w33_896 gaps896_1024 = true := by decide +kernel
private theorem primes33_896 : primeRows (psOf 33 15259 w33_896 gaps896_1024) := by decide +kernel
private theorem wk33_896 : Work 33 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target33) rows33_896 primes33_896
private def gaps1024_1152 : List ℕ := decode 64 0x14124e0c92411442420c118314310908718618e0420c31c35450c31031860c21050450c108f3421c308118518d08714d1431c20ca14910b0c31c309504b10534204330204e0452470c308c0c108f0c13840c51030831c30c3144089286188046 128
private theorem gapOK1024_1152 : gapScan 17599 20347 gaps1024_1152 = true := by decide +kernel
private def w33_1024 : ℕ := 0xc50003020c22840c70c70001820823821813a30000470c12452c51813442451010880c214524700008530d1871c10d13470853822051c12026055421012d40ca0ca0000410410002410c10ce0440851451810000c70d11880850c10c10c71842440c41013410c11012440c20820c74421c11ca1c12470ce0000c11011450c154a0001820c50410001c700010428720504408e04138210a00028a0c10850001040823c408818a0c11451811870c72842451c71012081450c43c1044202000145
private theorem rows33_1024 : rowCheckAll 33 17599 w33_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes33_1024 : primeRows (psOf 33 17599 w33_1024 gaps1024_1152) := by decide +kernel
private theorem wk33_1024 : Work 33 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target33) rows33_1024 primes33_1024
private def gaps1152_1280 : List ℕ := decode 64 0xc70831c204530118314724e1862410c20420c34c30c60c50c30430c20460cc20a0810832410c51030cb2490c318124504204530310204818124914414108414120a0870810871410c22410c24890c30430c32c60c40c90c22460490c5042283 128
private theorem gapOK1152_1280 : gapScan 20347 22739 gaps1152_1280 = true := by decide +kernel
private def w33_1152 : ℕ := 0x2873c40c108e30410100004d3440001811c73471870e30440ca0c20c40003ce0850000c43c50c22021010c41480820440c524e0000c210a10a0002020854010413ca3050001812844010000c70c50850882450471570c20ca14e60100018a0410001420003112451883046c100014e1010002021421823c10440001042022020003c40471c12841450001ca0850c20004c40d00410000c208e2020c40c12c80002411013851012413443ca10a0850821420441450002470410c1000088241044
private theorem rows33_1152 : rowCheckAll 33 20347 w33_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes33_1152 : primeRows (psOf 33 20347 w33_1152 gaps1152_1280) := by decide +kernel
private theorem wk33_1152 : Work 33 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target33) rows33_1152 primes33_1152
private def gaps1280_1408 : List ℕ := decode 64 0x1031461812013811890c210510638d08118504330204c2014820c31c20ca1411473811431030836c10841461cb0430831c504324f0c308c0423450462040890450480460920c42072031050c71862421032031020450c408a149243301141203 128
private theorem gapOK1280_1408 : gapScan 22739 25439 gaps1280_1408 = true := by decide +kernel
private def w33_1280 : ℕ := 0x1c10c20853471420004420000850002501811930411040c50c70470c43c82450003820d40002022051940000c10c20002451010c72c519d0c70c124720200008224e2050001040c51840c11842c50410005814011872412450c200010124114508525c0001043411812054040443c20001011840ca00008e1d90852c20820000410000c50002080c718d0c408218a10a10108214e08504d2411451420c74c10c534430d30204120200018e0c53c21c10471483471420c5202000244000041448
private theorem rows33_1280 : rowCheckAll 33 22739 w33_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes33_1280 : primeRows (psOf 33 22739 w33_1280 gaps1280_1408) := by decide +kernel
private theorem wk33_1280 : Work 33 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target33) rows33_1280 primes33_1280
private def gaps1408_1536 : List ℕ := decode 64 0x2450422441411892011411410830c10c204c2c41472030ca08c0452911030c51c50c91050431821031461c20451830c418e1870830c304914934f14708408310609204318614334204211404c0810831091471470810cb18318124504e342102 128
private theorem gapOK1408_1536 : gapScan 25439 28087 gaps1408_1536 = true := by decide +kernel
private def w33_1408 : ℕ := 0x2990c10001040475c50880003011422470001c70001010002451101420002840c20006021840820411ca2450c52870c71044010001870881d031a24731018a0c20c114510d1450c40003020822412053410c40d90ca14200008808524554d08840a5c818a2840ca0821c10c40001451420c730460e0590411811421d01840c70443041820005870c26022022872050c70003080c21810001420850000411c15c204d30230120505f0470000ca1814c40c50c70001810410000c21811450441c1
private theorem rows33_1408 : rowCheckAll 33 25439 w33_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes33_1408 : primeRows (psOf 33 25439 w33_1408 gaps1408_1536) := by decide +kernel
private theorem wk33_1408 : Work 33 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target33) rows33_1408 primes33_1408
private def gaps1536_1664 : List ℕ := decode 64 0x481c34853062411831851810c90c90c210c1440c50c324718314c0c10c810b24a0c23430c52412ca1430c30451020c40842420c61030c51023c12012cd3020421092430870c21061430420c10c30830cc2440870842480c604f0871431c30c3 128
private theorem gapOK1536_1664 : gapScan 28087 30707 gaps1536_1664 = true := by decide +kernel
private def w33_1536 : ℕ := 0xc12053851010c50c40c408e0002c23070880820c20000850414810c50c12411843c42841824420441c10c40c20c73c10850821840850004510c50850440c71810441811011880880850820001810c51421450cd3c50003c80820cd04708e1010850c218118e0820c23012c80853c40411010002110004811421042870001040880821423c128410d38524138e0416820d00002412020002020c50c13080c72840c204d10114214820204104408505000024a0c71c11450851010c2245142
private theorem rows33_1536 : rowCheckAll 33 28087 w33_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes33_1536 : primeRows (psOf 33 28087 w33_1536 gaps1536_1664) := by decide +kernel
private theorem wk33_1536 : Work 33 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target33) rows33_1536 primes33_1536
private def gaps1664_1699 : List ℕ := decode 64 0x23420c90420c40812460810842031030c524328528308324a245 35
private theorem gapOK1664_1699 : gapScan 30707 31387 gaps1664_1699 = true := by decide +kernel
private def w33_1664 : ℕ := 0x14524408820208e0005532540441cd0002502841010003413c20c70c10c50850c54c41810c40854042c51d0202104287085784211
private theorem rows33_1664 : rowCheckAll 33 30707 w33_1664 gaps1664_1699 = true := by decide +kernel
private theorem primes33_1664 : primeRows (psOf 33 30707 w33_1664 gaps1664_1699) := by decide +kernel
private theorem wk33_1664 : Work 33 30707 31387 :=
  block gapOK1664_1699 (by omega) (targetPrime target33) rows33_1664 primes33_1664
private theorem ans33 : (a 33).Prime ∧ (a 33+4).Prime :=
  answerOne target33 (primeRows_sound cousin33 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk33_0 wk33_128) wk33_256) wk33_384) wk33_512) wk33_640) wk33_768) wk33_896) wk33_1024) wk33_1152) wk33_1280) wk33_1408) wk33_1536) wk33_1664)
private theorem target34 : Target 34 8419 8423 286367 := by decide +kernel
private theorem cousin34 : primeRows [8423] := by decide +kernel
private def w34_0 : ℕ := 0x4a20c2431011823c10470001820c51810002c504100008608508010108b00008c1810001481020852470c30c21812400411070002420c30c01811012423413020003010c02420001070001010000c51c10001c218004b04a00004b1cd08918124a1810001430831800881010421450920801010000410001481420000850001073411450000801011420861480000800c30c20411450410001430c304d2811c10001430861420001010000850001820001010c2000182181000041000000
private theorem rows34_0 : rowCheckAll 34 3 w34_0 gaps0_128 = true := by decide +kernel
private theorem primes34_0 : primeRows (psOf 34 3 w34_0 gaps0_128) := by decide +kernel
private theorem wk34_0 : Work 34 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target34) rows34_0 primes34_0
private def w34_128 : ℕ := 0xc31850860c00c22812811cb3c008b10100014510210728d1850000860c70003050882430c01421010410000c200010a0410001823070002c80c518328114b0411421c508814604114b1020421400420831810002411420001822410000420dd1c11821810001c72c00c31880414c104708b0801830410001c118238605624214500004a0002030c22432480c50c500014508b1422c62420000802050420c80886450c800008504b04114210100010e0801c50451820000831c11423820003c1
private theorem rows34_128 : rowCheckAll 34 1571 w34_128 gaps128_256 = true := by decide +kernel
private theorem primes34_128 : primeRows (psOf 34 1571 w34_128 gaps128_256) := by decide +kernel
private theorem wk34_128 : Work 34 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target34) rows34_128 primes34_128
private def w34_256 : ℕ := 0x28218104518004d00024504b0cd24224d0002412500001c70000410801080c32481011821820001050410880470002401070002411400423500c704524714e10b4020c20001020c22c30411422c514024d0c31c10850001801420801420413080c25422810001c20860c70831851160000c21400c70410001801c71460450c52452810881c24461050500481c10c52c314040704a1c20862813820002420c20001490410000d000008518d00018520b2080c518314004a1430411451800c60c2
private theorem rows34_256 : rowCheckAll 34 3623 w34_256 gaps256_384 = true := by decide +kernel
private theorem primes34_256 : primeRows (psOf 34 3623 w34_256 gaps256_384) := by decide +kernel
private theorem wk34_256 : Work 34 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target34) rows34_256 primes34_256
private def w34_384 : ℕ := 0x2c218b0c00881021c51c20804c12811450002001010831010000ce0002870002810002050000c304a0972412450801010502001826020421882422872410003064420000c23062481cd2020c50500001400cb38314b1810002050c218100010118514c18110d00008514b2051051c104b0c61461850c510b14e10238208b0003012490420c31cb30124640104708b0881820cb0830c30410001400c31070410c85030c004100004d00010120534700008524b0411025ce0000c21ca0c3145000
private theorem rows34_384 : rowCheckAll 34 5779 w34_384 gaps384_512 = true := by decide +kernel
private theorem primes34_384 : primeRows (psOf 34 5779 w34_384 gaps384_512) := by decide +kernel
private theorem wk34_384 : Work 34 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target34) rows34_384 primes34_384
private def gaps512_527 : List ℕ := decode 64 0x818d1411850c31c3081146 15
private theorem gapOK512_527 : gapScan 8123 8419 gaps512_527 = true := by decide +kernel
private def w34_512 : ℕ := 0xc514b48604700004518a1421c12821800c8000041041
private theorem rows34_512 : rowCheckAll 34 8123 w34_512 gaps512_527 = true := by decide +kernel
private theorem primes34_512 : primeRows (psOf 34 8123 w34_512 gaps512_527) := by decide +kernel
private theorem wk34_512 : Work 34 8123 8419 :=
  block gapOK512_527 (by omega) (targetPrime target34) rows34_512 primes34_512
private theorem ans34 : (a 34).Prime ∧ (a 34+4).Prime :=
  answerOne target34 (primeRows_sound cousin34 (by simp)) (workJoin (workJoin (workJoin (workJoin wk34_0 wk34_128) wk34_256) wk34_384) wk34_512)
private theorem target35 : Target 35 15919 15923 557303 := by decide +kernel
private theorem cousin35 : primeRows [15923] := by decide +kernel
private def w35_0 : ℕ := 0x28430114104410420b1010001003c11cd00004408b0000c608e0400c10c10003810c50001013041481880c60c808e1441c10c80001440404441853c11002080c80001c10841010000c10000c10000442c800010020108d1130001000c11443c11011c10001412c42401c40c11410c51440400440000c100018530400010100010110428100008d1c42847000c10001001410c50442050c10002860400c11011010001442010c10000c50000c50001c40000440440000400c10000c8000000
private theorem rows35_0 : rowCheckAll 35 3 w35_0 gaps0_128 = true := by decide +kernel
private theorem primes35_0 : primeRows (psOf 35 3 w35_0 gaps0_128) := by decide +kernel
private theorem wk35_0 : Work 35 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target35) rows35_0 primes35_0
private def w35_128 : ℕ := 0x2461000404c01801850c804020104410100018504034130104400018d08b0000c11c13c01001881c114b0001040001c104400004008e0003c51010c14042813011010c10c524004414b1441800403040c60440003041040000400c80001801c45813c414b0001010841411c41851011010441001442050001040c61410c50401c10000440001444411802050c11040000c10c51c11090c100045309a2860c50c104f1480000442011041c11c40001443c10c60400440000c11010441c10001d0
private theorem rows35_128 : rowCheckAll 35 1571 w35_128 gaps128_256 = true := by decide +kernel
private theorem primes35_128 : primeRows (psOf 35 1571 w35_128 gaps128_256) := by decide +kernel
private theorem wk35_128 : Work 35 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target35) rows35_128 primes35_128
private def w35_256 : ℕ := 0x4024b1090840440000c12862811000440003c41850005810001011000cf14114110410424400020120b08e1c100014410400020824008d2c51852461012442010c139a0000c61013811040441c10cd2442861010d00000401041410442812810c10400440002441803c41c60c508b0001801892050d00001001482c40c11411c10c10c53062012011c12890441c118f10004d1010842893044c400014410400024014800008e0003c120500014105304408b3cf2400c12402080c8480144044
private theorem rows35_256 : rowCheckAll 35 3623 w35_256 gaps256_384 = true := by decide +kernel
private theorem primes35_256 : primeRows (psOf 35 3623 w35_256 gaps256_384) := by decide +kernel
private theorem wk35_256 : Work 35 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target35) rows35_256 primes35_256
private def w35_384 : ℕ := 0x1971c114104d28618910f1092840440c10001c64852010c10001c40000c80000c10003cb0000840441480c53c424008b1c13811011801802440441011c10001801c10002c52442452440c51c10c10001440c10400c128400004424504400020b1090c104d18500008b1010c11001c118d0401d50c13cd1c61482c410108e00010114d0400841442050401010442813c40c11c43c11803410002c40900cb0441442461c91c40000c100004408e10400004428408b0c134100018020804f310000
private theorem rows35_384 : rowCheckAll 35 5779 w35_384 gaps384_512 = true := by decide +kernel
private theorem primes35_384 : primeRows (psOf 35 5779 w35_384 gaps384_512) := by decide +kernel
private theorem wk35_384 : Work 35 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target35) rows35_384 primes35_384
private def w35_512 : ℕ := 0x8ea8118d00020b18500010448b2840001851c41411010003c430120508405920104034d0c11c10001804801013411412456410000c12050001c40c62018010440000c50c80002811000c118d1850002c41c40c10c16402450401c40003013060c10c11c10001800c11090900c10c11011802c50001c40401011851410cd10400004010168e1c40001c40001850840cd0c10cb0d01000c80003c00c11010002011002440000c61cd00004d1012491880002890c50d73c11002d91880001c14c1
private theorem rows35_512 : rowCheckAll 35 8123 w35_512 gaps512_640 = true := by decide +kernel
private theorem primes35_512 : primeRows (psOf 35 8123 w35_512 gaps512_640) := by decide +kernel
private theorem wk35_512 : Work 35 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target35) rows35_512 primes35_512
private def w35_640 : ℕ := 0x1c619400010008e18e08b2402840c60840c50c518924b1c100008b08d1440400440001c10c12453cb1011445cb0520c50c50c10d030d1480000443c01c91041c10002442460c80001001850000c13410000402402010c108d0c520110918d3c61091480c50001c100014b0c108e1003040403463c01850cf0c80001c11943c10401010003040c10401850c53400c504018010914b1443c10441000c82861883011001040001040002440401850002816010d404f0cd0531010001883c01c1185
private theorem rows35_640 : rowCheckAll 35 10343 w35_640 gaps640_768 = true := by decide +kernel
private theorem primes35_640 : primeRows (psOf 35 10343 w35_640 gaps640_768) := by decide +kernel
private theorem wk35_640 : Work 35 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target35) rows35_640 primes35_640
private def w35_768 : ℕ := 0x3012c40403811041042010533406012c50000c13040cb0005051041000441010003010000c10000c50c11800c114814418d1c41010844800441011800841c414114b0004c40000c14c60c10001d00400440c81011893c02c500004020805210944800004448500024400008e1410403c124b0000441890c12810001850902443c134010114e0c118d1c11c61000c520d1040001801410cd34004d0000403c10000970000441c100004f1041c400020b0000401c150e000244000148240084284
private theorem rows35_768 : rowCheckAll 35 12791 w35_768 gaps768_896 = true := by decide +kernel
private theorem primes35_768 : primeRows (psOf 35 12791 w35_768 gaps768_896) := by decide +kernel
private theorem wk35_768 : Work 35 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target35) rows35_768 primes35_768
private def gaps896_936 : List ℕ := decode 64 0xc51c91430451c204b0420450460c61821842c40810c90861c30c20c4081 40
private theorem gapOK896_936 : gapScan 15259 15919 gaps896_936 = true := by decide +kernel
private def w35_896 : ℕ := 0x2441010843811040440001102491850002450001040004040000c114428904f2142841411c41441c10008400c60c10441500c61410c504d141481000
private theorem rows35_896 : rowCheckAll 35 15259 w35_896 gaps896_936 = true := by decide +kernel
private theorem primes35_896 : primeRows (psOf 35 15259 w35_896 gaps896_936) := by decide +kernel
private theorem wk35_896 : Work 35 15259 15919 :=
  block gapOK896_936 (by omega) (targetPrime target35) rows35_896 primes35_896
private theorem ans35 : (a 35).Prime ∧ (a 35+4).Prime :=
  answerOne target35 (primeRows_sound cousin35 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk35_0 wk35_128) wk35_256) wk35_384) wk35_512) wk35_640) wk35_768) wk35_896)
private theorem target36 : Target 36 12979 12983 467371 := by decide +kernel
private theorem cousin36 : primeRows [12983] := by decide +kernel
private def w36_0 : ℕ := 0x2411871423851011852840000411840850000c51820000443820c11011c10000851420003c41480c70820850821810c708214b0000c418218410130110d0c43c10000471011c10001c70000c20000c11070001822441011820001421040c70c50441040000c20c10410c50412412441c114208200018100008b0820000c200018210108200028108808204104a0000c51420c21010440c10000411451012810470001c10c11c10002c20000c20000c50000c11810001c11420000c5000000
private theorem rows36_0 : rowCheckAll 36 3 w36_0 gaps0_128 = true := by decide +kernel
private theorem primes36_0 : primeRows (psOf 36 3 w36_0 gaps0_128) := by decide +kernel
private theorem wk36_0 : Work 36 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target36) rows36_0 primes36_0
private def w36_128 : ℕ := 0x2080c51c10c508218414e2cb08b0410410003822050c20440820002810c70000470c51012811c10825410000c40000c10ca0000c114800018a1c110104708e1c11040c42410410821840441c11420410882c20001011810000c21450001040410444870c50000c22441812c50dd30508b1c10c73012050000c10410c11c10410470001d30000c504430d1c10c12c80000820cd14b2481c70000c41843885451811c10880001811820442410500001011820820cb091000181053281302000088
private theorem rows36_128 : rowCheckAll 36 1571 w36_128 gaps128_256 = true := by decide +kernel
private theorem primes36_128 : primeRows (psOf 36 1571 w36_128 gaps128_256) := by decide +kernel
private theorem wk36_128 : Work 36 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target36) rows36_128 primes36_128
private def w36_256 : ℕ := 0x4704118204a4850000c130a1421cd3880005c84010000470000c80440c21840c13c10414c70001ca3110c11c10001c11810000413c12441011041c11481481842c52110001070c10c20c45452411450c854114508200014e0411040820c20c10821c12020003c21823020c12930820001820441844c100018e5501882054422056c11041042cb2440411c11013011100c11015cb18a1820c80c100004d0c10000c51480000470000c22020001420882051822c81042c818230a0c1205050082
private theorem rows36_256 : rowCheckAll 36 3623 w36_256 gaps256_384 = true := by decide +kernel
private theorem primes36_256 : primeRows (psOf 36 3623 w36_256 gaps256_384) := by decide +kernel
private theorem wk36_256 : Work 36 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target36) rows36_256 primes36_256
private def w36_384 : ℕ := 0x34718224e1041811047c10d31c130108200024d04419410400020500018100008200014b0001c12c22811422871042c504110104718a10118208228a08e0002451010001423410411811480882840000412415470ca0410002841870c70002410c21c10c444200004728704a0820441041010c83011011812414012441480000412c528104d1821881820c50c21040c80c21422440d10c20003c51820c21873c824a0410c80001480001871450820000911c40c110120200020b0820c5104000
private theorem rows36_384 : rowCheckAll 36 5779 w36_384 gaps384_512 = true := by decide +kernel
private theorem primes36_384 : primeRows (psOf 36 5779 w36_384 gaps384_512) := by decide +kernel
private theorem wk36_384 : Work 36 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target36) rows36_384 primes36_384
private def w36_512 : ℕ := 0xc26c22480004c10c10000c43015080000471880470c20001100c10c12411040c80881824420c100010108b04104a3c10851c10001870440000440c11040c508200004130d0000c110d38210a2810001010c20c10c528a2c210d3880005c22020c10411420001482080c12870470cd04424510100018524114e0410822c82420002412410c10820000470001820c530b24404a0d40412440000c10c52c80001c41041c10000850ca0002422c230a4c10001040441072841820c50c20001c40c7
private theorem rows36_512 : rowCheckAll 36 8123 w36_512 gaps512_640 = true := by decide +kernel
private theorem primes36_512 : primeRows (psOf 36 8123 w36_512 gaps512_640) := by decide +kernel
private theorem wk36_512 : Work 36 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target36) rows36_512 primes36_512
private def w36_640 : ℕ := 0x2c210a0001423822ce44b1c40885481811c13041c14843c500018431018208b0470001c714224120b0410881c718d2021013013012450d40002480851c404404d0000850c10470004c11450000c11820002c218510148a04d24134a2840c13051c12051420001810000850c204408810104104a4013851820470001101c41011010c40001481c41c72c25024422410ca0c20c21880c108804104124e1c12410821820c70000cd0001850c11420003411821011810c81420820001042c81c1044
private theorem rows36_640 : rowCheckAll 36 10343 w36_640 gaps640_768 = true := by decide +kernel
private theorem primes36_640 : primeRows (psOf 36 10343 w36_640 gaps640_768) := by decide +kernel
private theorem wk36_640 : Work 36 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target36) rows36_640 primes36_640
private def gaps768_778 : List ℕ := decode 64 0xc2241081093182 10
private theorem gapOK768_778 : gapScan 12791 12979 gaps768_778 = true := by decide +kernel
private def w36_768 : ℕ := 0x2811450c70001010000c13021010cd
private theorem rows36_768 : rowCheckAll 36 12791 w36_768 gaps768_778 = true := by decide +kernel
private theorem primes36_768 : primeRows (psOf 36 12791 w36_768 gaps768_778) := by decide +kernel
private theorem wk36_768 : Work 36 12791 12979 :=
  block gapOK768_778 (by omega) (targetPrime target36) rows36_768 primes36_768
private theorem ans36 : (a 36).Prime ∧ (a 36+4).Prime :=
  answerOne target36 (primeRows_sound cousin36 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk36_0 wk36_128) wk36_256) wk36_384) wk36_512) wk36_640) wk36_768)
private theorem target37 : Target 37 10099 10103 373783 := by decide +kernel
private theorem cousin37 : primeRows [10103] := by decide +kernel
private def w37_0 : ℕ := 0x890c40431820451861c80003841811430000c63420001410421411850c30000c31050001c20ca0420863c10c52061870422450001030c10c110524b0c14430c60000830c40c80000830001c80000c20c80002410810810c90001811460430481022480001c62411c64c20c204308c24c08708f0000860002460830001050000c31022490001c324208f0c10830000c41c30420860450450002c428c1831490450002011412060002420000420000c50000450c20000c10420000c3000000
private theorem rows37_0 : rowCheckAll 37 3 w37_0 gaps0_128 = true := by decide +kernel
private theorem primes37_0 : primeRows (psOf 37 3 w37_0 gaps0_128) := by decide +kernel
private theorem wk37_0 : Work 37 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target37) rows37_0 primes37_0
private def w37_128 : ℕ := 0x14a04930614110318b0862830872450420000c22411430c21860003030830001812091831411431c814f0000c30000ce3c30001cf0830000450d12c418228204b28e2410c20810c20c24031062c70c105814900024208300014a1430001811461851c30c20001490430813c92420c20451c20ca0433c60000890841c30c30c314300004200018130720a1880c60450001831894430810c50001811050c60860c35440830001430810cc2490cf0000c404604c18a1020001c614c042182000045
private theorem rows37_128 : rowCheckAll 37 1571 w37_128 gaps128_256 = true := by decide +kernel
private theorem primes37_128 : primeRows (psOf 37 1571 w37_128 gaps128_256) := by decide +kernel
private theorem wk37_128 : Work 37 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target37) rows37_128 primes37_128
private def w37_256 : ℕ := 0x4841431031cc1890001462040832040c500030c0420001c200030b3030c60931811052460cb0000ca1891052c30002c16c30002482011061460920870cf1c214d10f08300024130b0c11c204510214708308d18f0420002412060431c230808f14d14a0420001441c60830c310210e0001060430922450005c71880c704904f0c91850cb0c40520840cb1812822c60c11410c30890c31030c21850000c70830000810ce0000c300018204e0000cc1c52822422071031050490860c22040431c2
private theorem rows37_256 : rowCheckAll 37 3623 w37_256 gaps256_384 = true := by decide +kernel
private theorem primes37_256 : primeRows (psOf 37 3623 w37_256 gaps256_384) := by decide +kernel
private theorem wk37_256 : Work 37 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target37) rows37_256 primes37_256
private def w37_384 : ℕ := 0x2033051811461920c40c31c31110512450000463030c10540000830000450001490000510000810831866121833c71050c80c10c314408448808308c1c80000871880001111441432464020c904e0000811c50c604828500010508f1490000db2070cd24504200029404504b0870c60ca0c328f0c204908114924a0481430003890c108d18a10384610918828b0c21461c614c3151c31c20001920840422060c10462430c20005030001c50453c30000421493481c93050001cf102444048000
private theorem rows37_384 : rowCheckAll 37 5779 w37_384 gaps384_512 = true := by decide +kernel
private theorem primes37_384 : primeRows (psOf 37 5779 w37_384 gaps384_512) := by decide +kernel
private theorem wk37_384 : Work 37 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target37) rows37_384 primes37_384
private def gaps512_624 : List ℕ := decode 64 0x830c720a2421050430c20c708304518114a2430812090421c50c30460831031471410872c31810c91860c60842010870831c91411820c30450481030c22441411891410cf1410c204818d1411850c31c3081146 112
private theorem gapOK512_624 : gapScan 8123 10099 gaps512_624 = true := by decide +kernel
private def w37_512 : ℕ := 0x4431c50c81810e00810d22c308a0c50001410581831891831430c600024828500038f3c91032411520001022060002820c32c31020510000cc10b14608a14d0c31440420001890cf0c214628200010619208d0431090c75c61030830002061840c51852042471860000c43481c508600004200004204914148324c1822c70c30000c40c450c0001471870c30000c118200010b18c0c114f0001031884831861c61060d20000c2288
private theorem rows37_512 : rowCheckAll 37 8123 w37_512 gaps512_624 = true := by decide +kernel
private theorem primes37_512 : primeRows (psOf 37 8123 w37_512 gaps512_624) := by decide +kernel
private theorem wk37_512 : Work 37 8123 10099 :=
  block gapOK512_624 (by omega) (targetPrime target37) rows37_512 primes37_512
private theorem ans37 : (a 37).Prime ∧ (a 37+4).Prime :=
  answerOne target37 (primeRows_sound cousin37 (by simp)) (workJoin (workJoin (workJoin (workJoin wk37_0 wk37_128) wk37_256) wk37_384) wk37_512)
private theorem target38 : Target 38 26683 26687 1014007 := by decide +kernel
private theorem cousin38 : primeRows [26687] := by decide +kernel
private def w38_0 : ℕ := 0x14008b08518628214008300018118b10200018b2460003c21462c80802c000014b0c30003c00470860830c20421851421430c20000470880440831801c11021400000831841430000c80001c20000801550000c51450c204b00010128b04104b18b0c60000c70821010452400c70c34851c41860000830000c22400001c20001082401c20000440892001c10420001c41c12030800c21400001450851861400830002411450c20000c30000420000800000801800002420420000c0000000
private theorem rows38_0 : rowCheckAll 38 3 w38_0 gaps0_128 = true := by decide +kernel
private theorem primes38_0 : primeRows (psOf 38 3 w38_0 gaps0_128) := by decide +kernel
private theorem wk38_0 : Work 38 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target38) rows38_0 primes38_0
private def w38_128 : ℕ := 0x2052c20850c72050450830850410c20c30000861850c01400c50001c10480000440c22411850422430800000c60001c50420003c854200020014008528214c24010238b1c50411cb3000c41072051820501860001802000001810420006c10802421451820001400c41841053c01820831401071420860001401910440862480420000c600024218104a0830cc3030000c82427852811820001010c210108024008218500008344b0982c00450000c21c42810c11400001c4045086383000080
private theorem rows38_128 : rowCheckAll 38 1571 w38_128 gaps128_256 = true := by decide +kernel
private theorem primes38_128 : primeRows (psOf 38 1571 w38_128 gaps128_256) := by decide +kernel
private theorem wk38_128 : Work 38 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target38) rows38_128 primes38_128
private def w38_256 : ℕ := 0x8b5421810c204500044018d0c21820420001852000000c300008608b1010c70441020c00c00002443482090c80002871400003c31010c108028508208f10258424d0c80001840c50411c20800c62471801822460830001810800410953000c20c42020860000c414205a30d14018c0001c10821430830002c20420c13470c108610b2090474871850c01810c20cf2024452941802c20882c01400000c53860000c50c30000c20000c30c200014218624c5030c404a0c94c12430c63c4101086
private theorem rows38_256 : rowCheckAll 38 3623 w38_256 gaps256_384 = true := by decide +kernel
private theorem primes38_256 : primeRows (psOf 38 3623 w38_256 gaps256_384) := by decide +kernel
private theorem wk38_256 : Work 38 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target38) rows38_256 primes38_256
private def w38_384 : ℕ := 0x2c01c80c144014510d1810442420862430000cd0d51c40c30002030001020000420002000002020c61c21cb05a04410b14010114004119114304504214300015454000014048410828810210504200009a08908b04b1400001401851020002c61822873830860000c32821026020cc1040c50822850c11010c61810861080001860c80441c40c10801040420c30451431820c615418b18200008204129d5421010c40c11430000800000c34402400001831401401421020001851403c1042000
private theorem rows38_384 : rowCheckAll 38 5779 w38_384 gaps384_512 = true := by decide +kernel
private theorem primes38_384 : primeRows (psOf 38 5779 w38_384 gaps384_512) := by decide +kernel
private theorem wk38_384 : Work 38 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target38) rows38_384 primes38_384
private def w38_512 : ℕ := 0xc53c11020001863030001021080860002002421421c20001800c20c52411402c84821860c124000010104a0422850851020800000c88c30004c20441812411020002122030006dd04719e3051400000c214c10b1c12871461811080003003041d12491cb0000d00c22413821011450801c11080001401011861cb0c408b30900021d0c00802000000860000c318a1c40c51802431c10c00003441c43c30002411c11850002c21820000890482080800003822881400c20c504404200018368c
private theorem rows38_512 : rowCheckAll 38 8123 w38_512 gaps512_640 = true := by decide +kernel
private theorem primes38_512 : primeRows (psOf 38 8123 w38_512 gaps512_640) := by decide +kernel
private theorem wk38_512 : Work 38 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target38) rows38_512 primes38_512
private def w38_640 : ℕ := 0x3c11020000c12880803c03850831c41c40c60c03820480800000c20c20412020c500004b0862430c61054871082811820c20831c50820c20000450c22021400c000050c1841460000914830001400c600010708518410b1c11050c72c51c520b2871cb1020002d20001430c21461c11800413c138b1890ca0420001c50c92020c70860000c80850c10450950c11800411040410861450c21801c10451872421421810420003c000004a2022000001831012400c208f0482cc000083287345146
private theorem rows38_640 : rowCheckAll 38 10343 w38_640 gaps640_768 = true := by decide +kernel
private theorem primes38_640 : primeRows (psOf 38 10343 w38_640 gaps640_768) := by decide +kernel
private theorem wk38_640 : Work 38 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target38) rows38_640 primes38_640
private def w38_768 : ℕ := 0xc50d00c138524c1c80851020c50500c30002092481820001861430852c60c20001430002420001852460851c214014804b2c02421c40c82c60802473820860851020000800000c31c41460000c60410483081c21570c52030002020450852c52850000c80450001c20001021011841861830002550821010c50003c058118628a1041862091801820c318118a0860c10830001822411c270408600008508900008000030824c0001c114314000004b0002440454c20000800001851420c4143
private theorem rows38_768 : rowCheckAll 38 12791 w38_768 gaps768_896 = true := by decide +kernel
private theorem primes38_768 : primeRows (psOf 38 12791 w38_768 gaps768_896) := by decide +kernel
private theorem wk38_768 : Work 38 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target38) rows38_768 primes38_768
private def w38_896 : ℕ := 0x4b1451071800411863420000412470820830003473082851450831011401430002c20892501051551c10c20cd0836012c51643010c32460002cb2c60000c80412050861405484020000441430000c20410801c20d20001850c00501431080000860cd4811810c91cd0410c82c00000544c52410c30800000830000482421403c018c0000d40c328108209b1430002c01841460000420000450000d40000820c114b0c40452c00c51802412090001d01010c84c22421c404404b0831c1309000
private theorem rows38_896 : rowCheckAll 38 15259 w38_896 gaps896_1024 = true := by decide +kernel
private theorem primes38_896 : primeRows (psOf 38 15259 w38_896 gaps896_1024) := by decide +kernel
private theorem wk38_896 : Work 38 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target38) rows38_896 primes38_896
private def w38_1024 : ℕ := 0xc30001850c214020320000024214b24b4831800002441812002854810442c01010c51820c11430001c824034824111344b0861430c22470c53c40c10c81c21841050000c30420002c00c204a3c21011841520003043c310b0441d108520c0c124c0c50c20d20800441050c90c518b1c838c18a0850c21980001461420420c20c900018d1c43c30000450002032480500880854c20861400000c248628800018f08b1010892441c11430802471812420c518304a0510c80c11c40440830000c7
private theorem rows38_1024 : rowCheckAll 38 17599 w38_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes38_1024 : primeRows (psOf 38 17599 w38_1024 gaps1024_1152) := by decide +kernel
private theorem wk38_1024 : Work 38 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target38) rows38_1024 primes38_1024
private def w38_1152 : ℕ := 0x28b0411801400c21cb0000890420000505c20801421850c51852431050001852c60001461052c00c21010d01421010c014c1800002415050c30001c418104104218a0c80001405401820000445000c54012054830c01cb8000c30c30001040420001820000d22820481940c80000830c80006040442030410420001400820420001890ca2c004a1830000861814460000531852430001c10892490c30450c00001816022c50421806da1420851811480483c01c20001c40560c2000600184185
private theorem rows38_1152 : rowCheckAll 38 20347 w38_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes38_1152 : primeRows (psOf 38 20347 w38_1152 gaps1152_1280) := by decide +kernel
private theorem wk38_1152 : Work 38 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target38) rows38_1152 primes38_1152
private def w38_1280 : ℕ := 0x3501010833080420000830000540000c10c854148968514004a34a1942022420003c42420001450820cc0000410830001012093c33c60850c33c60410420000c30c70c60004cb6060c20c20c010530600034214b28b10508504800008508908630130900038540a0410440441460c20001400c10d50001c40480c51d12850001430000860000850c304b30328a2822814c224010108630c30a1c12473851801161420c20890c50c90000c25002021830c41080c30c51c51800001920002030c2
private theorem rows38_1280 : rowCheckAll 38 22739 w38_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes38_1280 : primeRows (psOf 38 22739 w38_1280 gaps1280_1408) := by decide +kernel
private theorem wk38_1280 : Work 38 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target38) rows38_1280 primes38_1280
private def gaps1408_1463 : List ℕ := decode 64 0x914934f14708408310609204318614334204211404c0810831091471470810cb18318124504e342102 55
private theorem gapOK1408_1463 : gapScan 25439 26683 gaps1408_1463 = true := by decide +kernel
private def w38_1408 : ℕ := 0x1c17401820440c42462da30b24a3c914308b1c10c61400002421011c11c20cf3440c000038c1043480000410480001400802426051800c43c01072090001844830800c51020001872420000481011430c118b
private theorem rows38_1408 : rowCheckAll 38 25439 w38_1408 gaps1408_1463 = true := by decide +kernel
private theorem primes38_1408 : primeRows (psOf 38 25439 w38_1408 gaps1408_1463) := by decide +kernel
private theorem wk38_1408 : Work 38 25439 26683 :=
  block gapOK1408_1463 (by omega) (targetPrime target38) rows38_1408 primes38_1408
private theorem ans38 : (a 38).Prime ∧ (a 38+4).Prime :=
  answerOne target38 (primeRows_sound cousin38 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk38_0 wk38_128) wk38_256) wk38_384) wk38_512) wk38_640) wk38_768) wk38_896) wk38_1024) wk38_1152) wk38_1280) wk38_1408)
private theorem target39 : Target 39 22027 22031 859091 := by decide +kernel
private theorem cousin39 : primeRows [22031] := by decide +kernel
private def w39_0 : ℕ := 0x3021cb14308014320c0480002c30c20800000800420001400421430890ce0000420420001403830c014310518b0c91912002850000c20c50c23450c91401430800000420c20c000004200018500008c04b0001430420832c00001082420802422c00420000c01c22031c22430800c82030800d10001430001c21c20000830000c03050800000422821880801430000c21490800c01400420000c02cf0800800480001430c21c20000890000830000c50001c2143000083042000080000000
private theorem rows39_0 : rowCheckAll 39 3 w39_0 gaps0_128 = true := by decide +kernel
private theorem primes39_0 : primeRows (psOf 39 3 w39_0 gaps0_128) := by decide +kernel
private theorem wk39_0 : Work 39 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target39) rows39_0 primes39_0
private def w39_128 : ℕ := 0x3020800c514f2090c91430830802c30ce0001831431c20c22030002821820000421400421400482000c200014300018b2420002030c00000c014f0422031052033422820c21401402c02031430420c510b10500038018200004224200010e0c06c20482030001402482420c21820c81082c00831820c00002851881820420831430001c20002420c00570c210518b0001431c21821c21850001083020801831c20c214c00004208018518218b0001c2183083482243000042149042443000083
private theorem rows39_128 : rowCheckAll 39 1571 w39_128 gaps128_256 = true := by decide +kernel
private theorem primes39_128 : primeRows (psOf 39 1571 w39_128 gaps128_256) := by decide +kernel
private theorem wk39_128 : Work 39 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target39) rows39_128 primes39_128
private def w39_256 : ℕ := 0xc53000c518b0800000c23c30481822c30004890420000c20000831da30018f04814904828200018508044004200020c3030000890890482c90c81c20c01400c224304200014304208c08304204e0422c30c508014300020c0800c00c518c10514328224200008020008f1832030c50001c20830423020000c20c00c210530c08020004b2000c90cb0800cc0c94831831c208330908018c18e0c80000422c300018208f0000800003000830000c00831c20513800891401c50513020c5042042
private theorem rows39_256 : rowCheckAll 39 3623 w39_256 gaps256_384 = true := by decide +kernel
private theorem primes39_256 : primeRows (psOf 39 3623 w39_256 gaps256_384) := by decide +kernel
private theorem wk39_256 : Work 39 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target39) rows39_256 primes39_256
private def w39_384 : ℕ := 0x422c30c91854c50801403832421c214300014308310b2820000420002000000c20000420000c50833802432000c80c23482450c50800830511080830890000c20830001820800c034b0c808020000014c10b0800421820000cc2480420004401402880423c90003c51c50c22c01c20420802c01c54401431c21c23030420005420c51082c01c20cc3030801400c21ce1430c80422430c000008310e0801c208334220314900020000028e0c23110000c23c00c80420510002030420c21cb000
private theorem rows39_384 : rowCheckAll 39 5779 w39_384 gaps384_512 = true := by decide +kernel
private theorem primes39_384 : primeRows (psOf 39 5779 w39_384 gaps384_512) := by decide +kernel
private theorem wk39_384 : Work 39 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target39) rows39_384 primes39_384
private def w39_512 : ℕ := 0x1430c21c20001c50420001431493050004400c204814000014014010828e10860320f1821c21830000ce34b1832400c014334200014914000010b2421c50833030002820c50002402d82821c510800038c04224c3c21c20802000830001c50834404ce1430000481493830422403c334e14318c0000802000c24821431434020002093830800ce0003420000892821053022c008004b1c20001c54802820002c31432090002490830002480c00c00c20003031911051c510804b0800001c21c5
private theorem rows39_512 : rowCheckAll 39 8123 w39_512 gaps512_640 = true := by decide +kernel
private theorem primes39_512 : primeRows (psOf 39 8123 w39_512 gaps512_640) := by decide +kernel
private theorem wk39_512 : Work 39 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target39) rows39_512 primes39_512
private def w39_640 : ℕ := 0x3c30c50001523c52422421951050c81825452432432880480005402c34801053090003cc0c01401891822434021402002c04920420420c200004220c1c50c20420000c81081830001142000000ce0510000802402c05452420543c30421400421c21850ce00038300008038010b2c008008c1c50420801491400003421853800c20d50000481c22033090801c204b3c21c82851431822c01821c52c03c81850801402c30003020002402402000001c20423c510508014314300028b0890c9042
private theorem rows39_640 : rowCheckAll 39 10343 w39_640 gaps640_768 = true := by decide +kernel
private theorem primes39_640 : primeRows (psOf 39 10343 w39_640 gaps640_768) := by decide +kernel
private theorem wk39_640 : Work 39 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target39) rows39_640 primes39_640
private def w39_768 : ℕ := 0x2425000427020421433054801d40c20c90001401430420000c220928224b3020000c00000cc0000c21110483c52400c00890420c50c51c20800d11084c51432853c50003030005821830480002030480422431494023891c20000c00420c90ce0420003001520000800001c22091832400830000c50c23c204200080f0571400c0383080105188111080b0024f04b0ce0420001890cb20c10524c0000420420000800001c21400001552cc0d200008000020324224300008300008f0421c5302
private theorem rows39_768 : rowCheckAll 39 12791 w39_768 gaps768_896 = true := by decide +kernel
private theorem primes39_768 : primeRows (psOf 39 12791 w39_768 gaps768_896) := by decide +kernel
private theorem wk39_768 : Work 39 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target39) rows39_768 primes39_768
private def w39_896 : ℕ := 0x2821491d13022002c02000000831432854c200060218305110508338018224300010508018318b2852095820421834c804818504b0421490001432820003c32032431c50830c80cf0003c23050001051430c208c2030000c814324c0891080000420420c01c528e0ce0ce2c020300010b08c1080c83420000420000890c53023c50800005420420cb0c228204800024314f2430002480003890001c20001401110541c218304b0803831832000003c81881401402c3482042080048080042000
private theorem rows39_896 : rowCheckAll 39 15259 w39_896 gaps896_1024 = true := by decide +kernel
private theorem primes39_896 : primeRows (psOf 39 15259 w39_896 gaps896_1024) := by decide +kernel
private theorem wk39_896 : Work 39 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target39) rows39_896 primes39_896
private def w39_1024 : ℕ := 0x25d00018824528530018b0002001c208314f04200028819104208c0801431c214938c3c018504200014020c1883800480c50c02001851821401820d23c01cb0ce0cb0000801400004822451821402822c00c900010b10804e1832c00800802421891912c02001c55911050831c230508c14c30518b1052420000c21430c02824520000c92400420000420000c81c50d419118938014c14000018960014c0001430c02455823420800c51c214018c1c53c20420802482c318218f10b18b0003c0
private theorem rows39_1024 : rowCheckAll 39 17599 w39_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes39_1024 : primeRows (psOf 39 17599 w39_1024 gaps1024_1152) := by decide +kernel
private theorem wk39_1024 : Work 39 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target39) rows39_1024 primes39_1024
private def gaps1152_1241 : List ℕ := decode 64 0x60cc20a0810832410c51030cb2490c318124504204530310204818124914414108414120a0870810871410c22410c24890c30430c32c60c40c90c22460490c5042283 89
private theorem gapOK1152_1241 : gapScan 20347 22027 gaps1152_1241 = true := by decide +kernel
private def w39_1152 : ℕ := 0x2820834020ce1895030000800801430001820420510cc38318504208c0c20480c20000cf2430002450000ce0c90d218234200008c1400003033022031403cc00008024b3830002420484820830c00000c008024200018318b1430001c228b0890806800420002432512880802850ce2c92c93002430803481080001821c20480000540c22c3
private theorem rows39_1152 : rowCheckAll 39 20347 w39_1152 gaps1152_1241 = true := by decide +kernel
private theorem primes39_1152 : primeRows (psOf 39 20347 w39_1152 gaps1152_1241) := by decide +kernel
private theorem wk39_1152 : Work 39 20347 22027 :=
  block gapOK1152_1241 (by omega) (targetPrime target39) rows39_1152 primes39_1152
private theorem ans39 : (a 39).Prime ∧ (a 39+4).Prime :=
  answerOne target39 (primeRows_sound cousin39 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk39_0 wk39_128) wk39_256) wk39_384) wk39_512) wk39_640) wk39_768) wk39_896) wk39_1024) wk39_1152)
private theorem target40 : Target 40 46687 46691 1867631 := by decide +kernel
private theorem cousin40 : primeRows [46691] := by decide +kernel
private def w40_0 : ℕ := 0x2851c008a1405401c21ce0002500401800001020c600014118b3c11854820000c10450001401c92c61023462402820c108028200028c1c01841400800841401020002c60c11020001020002850001800800001801470c124000008a2422c128b1021050000400400d324208c0c40c22070841400000cb0001401c200024600008c1801c20001001461400841c20002070c11c20c62060c20000403002c01460c20000401c01890002c00000800000800000c2186000144146000140000000
private theorem rows40_0 : rowCheckAll 40 3 w40_0 gaps0_128 = true := by decide +kernel
private theorem primes40_0 : primeRows (psOf 40 3 w40_0 gaps0_128) := by decide +kernel
private theorem wk40_0 : Work 40 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target40) rows40_0 primes40_0
private def w40_128 : ℕ := 0x842100460c71862061865401412852c00001051811020802c90000871460000401ce1000400800c61400000800000c238000018904500008f0803001c50800891c21841401800801021840841470c60872450001c23860000840c20001000800c21001800000c62071471462401c20801020c13811050002c00844841c50840890000cb0000844470401400451140001c23002401811460001cc2c61441401402c12c00001801000802461400002c40c41410c13800000c4140140102000342
private theorem rows40_128 : rowCheckAll 40 1571 w40_128 gaps128_256 = true := by decide +kernel
private theorem primes40_128 : primeRows (psOf 40 1571 w40_128 gaps128_256) := by decide +kernel
private theorem wk40_128 : Work 40 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target40) rows40_128 primes40_128
private def w40_256 : ℕ := 0xc108008a0c11850001c50460c63c13420000c210200024c0002c00c12470841c92851400800004000800c60450000460890004400c70c41c220c1060450c92c11801c20000405c90400892401c21440450400891020001410c20c10452420802072071800000d008a2851810c22c90001411811c21860000401852c13090c114f08008020710030a0c22401861400400842401c214424148b1890002041860000401850001460001401800000841800802461000c1140181300185240084242
private theorem rows40_256 : rowCheckAll 40 3623 w40_256 gaps256_384 = true := by decide +kernel
private theorem primes40_256 : primeRows (psOf 40 3623 w40_256 gaps256_384) := by decide +kernel
private theorem wk40_256 : Work 40 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target40) rows40_256 primes40_256
private def w40_384 : ℕ := 0x2823c638a2820c724004f2412453022d50000460c21000800002d80002420001050001c50000402c00c91462421441850cb0c91401891003052401c21110002412060000c22c11401c21c21401460001cc28214419518000018008018000018010004004e1800002823423000c10c230004014124c1002801858ca1851c20001802860840c42041850c708c1400c20800462850c72410cb0000400d31801c204024110c1400000c900004b0803420001851c22c01800450003c00454c0080000
private theorem rows40_384 : rowCheckAll 40 5779 w40_384 gaps384_512 = true := by decide +kernel
private theorem primes40_384 : primeRows (psOf 40 5779 w40_384 gaps384_512) := by decide +kernel
private theorem wk40_384 : Work 40 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target40) rows40_384 primes40_384
private def w40_512 : ℕ := 0x8004004e0000453420001400c910200038608918a2c00000893803021411021c01840c20c43420003490402450c21800c20c900004514000024f0c62040c60da00024010b00018b0c104518008000024018514614104008928f1c50000801440d518938c0000c918f0c62c11841060800402910001460c12821c214110018500024160530228b0000450000450cc10014104504514104e0004c01411c50000400400c200004930f0000c63861410c200018a3801803c6141100045000080302
private theorem rows40_512 : rowCheckAll 40 8123 w40_512 gaps512_640 = true := by decide +kernel
private theorem primes40_512 : primeRows (psOf 40 8123 w40_512 gaps512_640) := by decide +kernel
private theorem wk40_512 : Work 40 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target40) rows40_512 primes40_512
private def w40_640 : ℕ := 0x2070800000c92c024f0c61412c90c41473c01c51000cb1050001c510f1410c90c90000cb10508f3c234b2c41c50c15821801402452470c200038f1c00873022820001851c02c60002040890000c90d10001800c630a3001c00cb0c61891021411812851050002850002403020894441054c01411441850460890001c518008718108f0002400401411461c20870804061412011051001403000841852011803872070d10001020000cc1c01c200008c0462c01893090802c9000089100080149
private theorem rows40_640 : rowCheckAll 40 10343 w40_640 gaps640_768 = true := by decide +kernel
private theorem primes40_640 : primeRows (psOf 40 10343 w40_640 gaps640_768) := by decide +kernel
private theorem wk40_640 : Work 40 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target40) rows40_640 primes40_640
private def w40_768 : ℕ := 0x24618134c0491941c20c62910c10c91c20002c924110b0001850ce2c110b2820000d10002060001407c530050610210c2060c64c20c71060c218014a1440c90c41850001140003050400c600004e0401023c52c60400842850003c73000c118114000024f04b00008f0002454896003004c20003052412c41400003422c12420c404015529d0452c01c204018120629b2850004061470541003860000c40c20000c200010b3000006401401020000c90002c418610200028e00044f2011c00cc
private theorem rows40_768 : rowCheckAll 40 12791 w40_768 gaps768_896 = true := by decide +kernel
private theorem primes40_768 : primeRows (psOf 40 12791 w40_768 gaps768_896) := by decide +kernel
private theorem wk40_768 : Work 40 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target40) rows40_768 primes40_768
private def w40_896 : ℕ := 0xcc3c620414c31314008c0002010843000c20001410891850c42420c60c628e0002010c22413c06001811851002423c02010c224a0cb0d10001862c60001022861811853804891050002411490002c00c61021c20c900018930004608c0800002420c40c11001861530492821850000c208004008028200038000004518125434210200004018068110018018000054918114000004e0003cb0002c000018008718120108038018604524a0800001413491856060401c00c60c9300040140000
private theorem rows40_896 : rowCheckAll 40 15259 w40_896 gaps896_1024 = true := by decide +kernel
private theorem primes40_896 : primeRows (psOf 40 15259 w40_896 gaps896_1024) := by decide +kernel
private theorem wk40_896 : Work 40 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target40) rows40_896 primes40_896
private def w40_1024 : ℕ := 0x8000008750060208c4c20002855401db08018f0002402411c23024810c914904020730425b1800000801028821892400cc24014c1021cc0402411411812400872850001051d10006004820553c60401410c90001000c220624a2851a40c20c11401852891400cc0c104514f2ca2060c62c02010493002c60002401001401c01460001c018608900018600014014c14138718a18608014f0001853000800001401810841d10870c11400800c72102402861050c938c24b04018918a0890000c7
private theorem rows40_1024 : rowCheckAll 40 17599 w40_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes40_1024 : primeRows (psOf 40 17599 w40_1024 gaps1024_1152) := by decide +kernel
private theorem wk40_1024 : Work 40 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target40) rows40_1024 primes40_1024
private def w40_1152 : ℕ := 0x1022010c21404000890000cc3cf0000c42013003d00c110220c1403c200004038000014030210208414124008708a1861801050001411471110001810c62042400c104500018530210500028c0c20c11000c91c51980cc1853020890000c16050000c60001020c608f0461c200060530900018128014018018500038054a3000004d10d00c21841400001020401860002411c51c200014740b24204b1405400003461860960c924c1861004810c40c60c60c918b0000400c90800003800c1186
private theorem rows40_1152 : rowCheckAll 40 20347 w40_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes40_1152 : primeRows (psOf 40 20347 w40_1152 gaps1152_1280) := by decide +kernel
private theorem wk40_1152 : Work 40 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target40) rows40_1152 primes40_1152
private def w40_1280 : ℕ := 0x14129520c0c918b00048600018b0004841442010c21c01862ca2460c62895400000c10cb0000c71c01020000840c600050408f3423cc0c908030c0400450003022861800001890451c00c60450450800004491440c65823581400001000802460843420002041c054f0401c01c56800002821840c20002013803c41ce2850001400001c20004090c23c60805801c208a2c031118124c2401c00401442860c928f08708004e1905820003003421801801840891c21800800c20000450003020c9
private theorem rows40_1280 : rowCheckAll 40 22739 w40_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes40_1280 : primeRows (psOf 40 22739 w40_1280 gaps1280_1408) := by decide +kernel
private theorem wk40_1280 : Work 40 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target40) rows40_1280 primes40_1280
private def w40_1408 : ℕ := 0x14725a0000c214038a08c0000961813050001400000c20001021c508900018f3c00003090800460c92043051020c20c11c23860001461c02451440491063000401051d104b1472550003040840452800400c218514144000010b1400800802401801490cc18619508c0c63c20000c12820982070962450870c91810cb1c53c00930c20cb0000490cc0402c00450c108000004e1c00890000400c600018f0c614a18618b2400891411c500018011124009b14600008718b0001c214410524a10b
private theorem rows40_1408 : rowCheckAll 40 25439 w40_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes40_1408 : primeRows (psOf 40 25439 w40_1408 gaps1408_1536) := by decide +kernel
private theorem wk40_1408 : Work 40 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target40) rows40_1408 primes40_1408
private def w40_1536 : ℕ := 0x10204014a3cc1d108008004e0001802010401860800002401c00840c13c11c20874000452041861401801491801472401060453421460000c10cc18115510218420145b0c408a28c0c20450000801000457853c060000028240004524b04020638a2860c60540890842c12411051890cb0450001020000c60c420418500014c08738114128028508a15004b08414414004e0002852420000403810c23c00540e00c604030c1841803000400457020800001003021c0380180207580144040
private theorem rows40_1536 : rowCheckAll 40 28087 w40_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes40_1536 : primeRows (psOf 40 28087 w40_1536 gaps1536_1664) := by decide +kernel
private theorem wk40_1536 : Work 40 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target40) rows40_1536 primes40_1536
private def gaps1664_1792 : List ℕ := decode 64 0x1830810831c80c40833060c10c81c62c108714108d0c52890840842060430c31850ca08120114130c0c21841851050421860c73840860cc1c518118314114414610504315e0423420c90420c40812460810842031030c524328528308324a245 128
private theorem gapOK1664_1792 : gapScan 30707 33247 gaps1664_1792 = true := by decide +kernel
private def w40_1664 : ℕ := 0x402011850005092091812453cb2042c008008038018f0001440c21c91410800001d12c410b0002823ca0c11800c610f24208408008a5001800006011061440c114f2061d80cc0003c90000c200030a08a08a1401020c61c01851001c50001c23001c21801812c61806c93000c21021440c21c20000c930c0c900030e0401c50801473420001443cb0c20000450c414930004500024b04e0400ce0002c104004e00004e4001403cc0d62460842c01801400490c66c00c10451800cc0841cc0c2
private theorem rows40_1664 : rowCheckAll 40 30707 w40_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes40_1664 : primeRows (psOf 40 30707 w40_1664 gaps1664_1792) := by decide +kernel
private theorem wk40_1664 : Work 40 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target40) rows40_1664 primes40_1664
private def gaps1792_1920 : List ℕ := decode 64 0x1440c30872030c43d10cc0c11442c60432c60c10c50c31063833010841821813c61490c60460cb0430891020c414604308a1820c30432092441821051021c51c30c31415420cd2420ca0831841461032462060450c610b1023460c80c10c518a 128
private theorem gapOK1792_1920 : gapScan 33247 35899 gaps1792_1920 = true := by decide +kernel
private def w40_1792 : ℕ := 0x802042860466420841c23ce1462012414401c5102180000080240080582000b440983420450001810c60c21803c00d33093860c600058204004024b2400002891001ce1805cc0800001000c73c60001812460cc2042c00c224004b2850000840800c110038018b0c20000401141020801063c11c20c158504018b6001401003c03c10460450000c608914024f49b3860c20961800805820400451c50c11560d614714c0450000801c21021c01492410c64531471410802400001470c628b084
private theorem rows40_1792 : rowCheckAll 40 33247 w40_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes40_1792 : primeRows (psOf 40 33247 w40_1792 gaps1792_1920) := by decide +kernel
private theorem wk40_1792 : Work 40 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target40) rows40_1792 primes40_1792
private def gaps1920_2048 : List ℕ := decode 64 0x871431c224654310f1461810cc0832443092421c50450432c70861050c424c0871460c40c20452411851062c41884051870c51093051062010c20450c418e0420c73020c72420c10c20421812c31112860c22433c124518610e0421050c70c3 128
private theorem gapOK1920_2048 : gapScan 35899 38707 gaps1920_2048 = true := by decide +kernel
private def w40_1920 : ℕ := 0x1d118935a1800491c20c23021495402015801021800800000c10491401c21863c10401000990800401860001020000460cc0960c62423073091c22c10c10552420871400d11490c154018500038f0450003c90c24870c14402c40400451c00c21800400400801410c608a0c250a28c2c60001cc10b0000cc18510028924600034e2c02070cc20918b2c11000c20c20000c72c00002452420002c00455072402400c11842150c20c211100010010b78234208a24000044c2403cf2464c018014a
private theorem rows40_1920 : rowCheckAll 40 35899 w40_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes40_1920 : primeRows (psOf 40 35899 w40_1920 gaps1920_2048) := by decide +kernel
private theorem wk40_1920 : Work 40 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target40) rows40_1920 primes40_1920
private def gaps2048_2176 : List ℕ := decode 64 0xc11850490d40421034831850431460481020420ca3c32421840c30c20c10c320124908f3510c60430c318608c0425411440831c20cd0841820421c20432c328204c0811490c10841520c31c21c61430462011413032450c61032430841460c1 128
private theorem gapOK2048_2176 : gapScan 38707 41243 gaps2048_2176 = true := by decide +kernel
private def w40_2048 : ℕ := 0x8000025038000014124c1c20000450c11412403c15c46cc0000402451ce0000c21000450002820454843c618a14124b0cb04018408a0c904518600028c14124500004068a3cc0c27810451141400003c92800c91811c01461020003801800004890c118519515078504b28028e0495411460003020c90c200018030224014420c0000400890005007026000002820401e01800c920c0c60c60c910018b3860000d008000024b00018624624120624028e2808c11800c11c50963001804c2000
private theorem rows40_2048 : rowCheckAll 40 38707 w40_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes40_2048 : primeRows (psOf 40 38707 w40_2048 gaps2048_2176) := by decide +kernel
private theorem wk40_2048 : Work 40 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target40) rows40_2048 primes40_2048
private def gaps2176_2304 : List ℕ := decode 64 0x24118308d1940463052861440c92c32461020423c31c20cc10c08c2410c81060c614624114d1440840841441882920811410c22410c31470840842c304908a08c0c71411441831440840840c24832881c20451021890450c40c31880c324d245 128
private theorem gapOK2176_2304 : gapScan 41243 44027 gaps2176_2304 = true := by decide +kernel
private def w40_2176 : ℕ := 0x800000c109608c4002c42c60000c40c43800d51811860c45c45404953801806053c43020002420c624010018f0c20890491000c91020c90004060c61c01060840840c20c22c60004891814c208a10b2c11050491023813461850c60d510200018b0001c01400800001c01c014f0460c67c02851c934b2150001860c20873862c91804000cb0003c01c00400c15005074cb3c61051001410801850890c72461064400001020c16802456020003c55401801863071cf44c2403004401cc30a105
private theorem rows40_2176 : rowCheckAll 40 41243 w40_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes40_2176 : primeRows (psOf 40 41243 w40_2176 gaps2176_2304) := by decide +kernel
private theorem wk40_2176 : Work 40 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target40) rows40_2176 primes40_2176
private def gaps2304_2427 : List ℕ := decode 64 0x21050451c60890c10871410870cc1851c23450c10c62c108a18c08310e18904b0c10cb1060872034050cd0c63c60cb0433832820422531410c20450ca08310204530f0c30480462421050c30c40990c548304e0460831c20421840c8 123
private theorem gapOK2304_2427 : gapScan 44027 46687 gaps2304_2427 = true := by decide +kernel
private def w40_2304 : ℕ := 0x1c50462510002851810401852c01890000c218630c0004894001443461801802802c01860c218e0000400c90800002c00c614150a4402420c140b50020c00010264e0001810800c11811c20d324030014130010208a0400c60c43c02473020001813001020c424500024030020718500014714000055a25504018f1052ca2420001021052c00cc44900008900038a1443001811c548b1021802413861c914418028518000024500010614924015948e0001053023c0087045
private theorem rows40_2304 : rowCheckAll 40 44027 w40_2304 gaps2304_2427 = true := by decide +kernel
private theorem primes40_2304 : primeRows (psOf 40 44027 w40_2304 gaps2304_2427) := by decide +kernel
private theorem wk40_2304 : Work 40 44027 46687 :=
  block gapOK2304_2427 (by omega) (targetPrime target40) rows40_2304 primes40_2304
private theorem ans40 : (a 40).Prime ∧ (a 40+4).Prime :=
  answerOne target40 (primeRows_sound cousin40 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk40_0 wk40_128) wk40_256) wk40_384) wk40_512) wk40_640) wk40_768) wk40_896) wk40_1024) wk40_1152) wk40_1280) wk40_1408) wk40_1536) wk40_1664) wk40_1792) wk40_1920) wk40_2048) wk40_2176) wk40_2304)
private theorem target41 : Target 41 79687 79691 3267223 := by decide +kernel
private theorem cousin41 : primeRows [79691] := by decide +kernel
private def w41_0 : ℕ := 0xd60c91c50840c408114a0000c510b1cc0000c32010001020ca1830811410000c50460001031880c13433830c42c42820c630a0001023032031030903c208a0c40000c30831030004440000c60002410c10001890482431810002032c12450840c33430001081430c52830c11050c12451460c10000430000cc1440000870001830810460000890810841c51c30001580c22041c30810810002430420c93c30840000422030c40002010003810000c4000181141000042141000043000000
private theorem rows41_0 : rowCheckAll 41 3 w41_0 gaps0_128 = true := by decide +kernel
private theorem primes41_0 : primeRows (psOf 41 3 w41_0 gaps0_128) := by decide +kernel
private theorem wk41_0 : Work 41 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target41) rows41_0 primes41_0
private def w41_128 : ℕ := 0x90805460320308644a3011c51025070810002440c90871410c30000483810000830c314f3c310308a10300020a00014d2ca0000cb0490000c70811881410812410c10c50810833c41c634b1054850cc04204900014d4440001c20c400010b2431031081860001840451831811441411441473c21c50c70000c32851850812452410000c30000861861430871c62410001cc18a05808318400014f2462822c40c178230f0000c10420c10870c60001c51050453081410000c81411c30840000c7
private theorem rows41_128 : rowCheckAll 41 1571 w41_128 gaps128_256 = true := by decide +kernel
private theorem primes41_128 : primeRows (psOf 41 1571 w41_128 gaps128_256) := by decide +kernel
private theorem wk41_128 : Work 41 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target41) rows41_128 primes41_128
private def w41_256 : ℕ := 0x2451440d11c83c70003060c214418510300018114d00020700018404b1c23050c50ca1832c40000891844831030001cb3c70000c32821cb0812461460c91410c21431470001850430c20c10433014c20c70831c30810000420871050c604304f04b0c21410000cb08f14124e1c61060000893051841030000cb1c30452420452073991c30cb0830c21830c520d1832820420c42c730209808d0810000c60810000570490001440000c618400018e0553011c31851430ca0421c310c1c2245309
private theorem rows41_256 : rowCheckAll 41 3623 w41_256 gaps256_384 = true := by decide +kernel
private theorem primes41_256 : primeRows (psOf 41 3623 w41_256 gaps256_384) := by decide +kernel
private theorem wk41_256 : Work 41 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target41) rows41_256 primes41_256
private def w41_384 : ℕ := 0x2c418304218108f2451820832470c32410000c30843421c30002070002d30000c60000d00000cc04658318d1410892831c61c50cf0c21432831441812860001082430001c938638408410c5412410000d24412452d00430006c608108d00004c3091c20493030003c614734f20c0c30c215214f0460d21831410c224c2440001872093031860c31813cc44710310608430320410504218f0002423c80842c410818c0480430000cf0003010c714100018910314110e0c100014304314908a000
private theorem rows41_384 : rowCheckAll 41 5779 w41_384 gaps384_512 = true := by decide +kernel
private theorem primes41_384 : primeRows (psOf 41 5779 w41_384 gaps384_512) := by decide +kernel
private theorem wk41_384 : Work 41 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target41) rows41_384 primes41_384
private def w41_512 : ℕ := 0x5041c21830000cd1c900018120478900014718f0c21890001470812463831832030c218428520a0000511081cf2ca2431440d30003460870003030c81853420870000430870003011c504928304300018204c08a1c228214410504600044a1c53c61d20c10000831431433c20c234818709b04900010c0420c90c43422030c10000c208709014100004f00018a3033062034416070c32410001c51d105500004e1053c10001c23490003064841891030000c21c91843012432420490000c1207
private theorem rows41_512 : rowCheckAll 41 8123 w41_512 gaps512_640 = true := by decide +kernel
private theorem primes41_512 : primeRows (psOf 41 8123 w41_512 gaps512_640) := by decide +kernel
private theorem wk41_512 : Work 41 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target41) rows41_512 primes41_512
private def w41_640 : ℕ := 0x2c62c40004cb0432432440450c41c515214130628208a1440000cd20f04e1c80c600004914170c1811891c544a3022011c31c30c404b04300014420c1c50ca0810004470451830000c308d0001410c60002911820450dc0c61c32450860ca0c92820c40c90001410000c40c41c31850c418308618f1811820840000c40c71886451830000834c828e1c618908318f0c50cb2d204610508d1c33022c10c20811460831cf0000c10000c93081090000490830810480c71412460003841860cf0c4
private theorem rows41_640 : rowCheckAll 41 10343 w41_640 gaps640_768 = true := by decide +kernel
private theorem primes41_640 : primeRows (psOf 41 10343 w41_640 gaps640_768) := by decide +kernel
private theorem wk41_640 : Work 41 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target41) rows41_640 primes41_640
private def w41_768 : ℕ := 0x815c31ce0c85435011912011496155c40004830891030003c61c60421470c40005c70003070001813061890c618708924128305204b0c20c40c30cb0420843050cc0002040007c948308d0000492c31470c31561850830cf0001880c724e2420810000c7a8100008a00030324918510308400014a0c21d404300018638604c2520451410810c11471031430c51831850430001080450ca0420c30002911810000c40000ca1500001460c91840001410004050c31810000cf00014121818b0d3
private theorem rows41_768 : rowCheckAll 41 12791 w41_768 gaps768_896 = true := by decide +kernel
private theorem primes41_768 : primeRows (psOf 41 12791 w41_768 gaps768_896) := by decide +kernel
private theorem wk41_768 : Work 41 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target41) rows41_768 primes41_768
private def w41_896 : ℕ := 0x1412821851c60c208420a0003421c518508400004224910908310324c0c40810001821411491c33c61430d62c33c104e0c61990c211510900018e3090000431851080870c42920840002036190002041821030460d20002880c60c81c30cf0000cf0831050861031431821c950400039f1c60421811870002010000c10830c41412070002453124021050c719200005214c0c70000870001440001c60003480452455450430c31821c30d14c60002156425441410830cc0866c30c10c9087000
private theorem rows41_896 : rowCheckAll 41 15259 w41_896 gaps896_1024 = true := by decide +kernel
private theorem primes41_896 : primeRows (psOf 41 15259 w41_896 gaps896_1024) := by decide +kernel
private theorem wk41_896 : Work 41 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target41) rows41_896 primes41_896
private def w41_1024 : ℕ := 0xcf0000c808a3153490c30000c114320f0c108a0000cc6420c41471980c50c30421432850c20c600018310634f18c1055821cc08d0c72916033453050c22411882460000c108a0000810c70830813021852c400004b30c04630b0c31052441860901c61c80433810832411811460c43160cc0ce04230719e0002c104510c2490c10000c82423d800004900018308a04e0c20422c720718d0003433c10c100004314304b5920890cf2862071ce0c524c38914134504918a0831d114f3c4000303
private theorem rows41_1024 : rowCheckAll 41 17599 w41_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes41_1024 : primeRows (psOf 41 17599 w41_1024 gaps1024_1152) := by decide +kernel
private theorem wk41_1024 : Work 41 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target41) rows41_1024 primes41_1024
private def w41_1152 : ℕ := 0x30128258c3010421890001c61830001053541922091cb0c92010491410003833090000c710314a0420c26cb2450e008708d3430002c35420ca0000ce24310205204204f0001832863c40000d23461820c31490c618415c04c0841810002822ca0000430003010812833030c40000430460000c20c52c41431090002ca1892500001180450cf18320100008a0c20930001881810c10001463810c11031c330100024510b1c81c90cc30410810b0c21820c1109307000242342103000547191188
private theorem rows41_1152 : rowCheckAll 41 20347 w41_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes41_1152 : primeRows (psOf 41 20347 w41_1152 gaps1152_1280) := by decide +kernel
private theorem wk41_1152 : Work 41 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target41) rows41_1152 primes41_1152
private def w41_1280 : ℕ := 0x1ce2c308d0812c10001060002010001021021491864851c31434432070830c70002451c90002c310804300038608100014c18114704c18e44415608c3cf0001832c62470001c32013c224630710604300004604e0492c11c514d0004021cf2041050c10000831823c31861832861440002073033c10000de2411520c95860000c40002460001080431873c30c51413cc3015580ce08a28334e10e0c20cb2c11460c52461c32882c100008d1441c50c10c20c72c40490c324d0001c6000103741
private theorem rows41_1280 : rowCheckAll 41 22739 w41_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes41_1280 : primeRows (psOf 41 22739 w41_1280 gaps1280_1408) := by decide +kernel
private theorem wk41_1280 : Work 41 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target41) rows41_1280 primes41_1280
private def w41_1408 : ℕ := 0x2431830001cf0870860c10002030450520003010000870000ca0c720100008318a0001821c62430430891030811440860460c400008114614a40e18350f08d1c82070550c93481830002430893c33023d70c41410c22c70001d21c914430604518524c0463421471120c35040003ce1412492461862412490460830461060c20862471930001430c81c53812162850c40001811861440003c209300018c1814c20452c424318c2431810003cb2413031d524f0002c62c40000c10480497460c3
private theorem rows41_1408 : rowCheckAll 41 25439 w41_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes41_1408 : primeRows (psOf 41 25439 w41_1408 gaps1408_1536) := by decide +kernel
private theorem wk41_1408 : Work 41 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target41) rows41_1408 primes41_1408
private def w41_1536 : ℕ := 0xc91851491461413840813c70002450511851094870000c62cc18c1c21822c10cf5031120c20c52496032c40c728218218538a0c768d00030c1410c918708a2850480e71d41084050810c400014a0cc24108a1870c10000c114914a1843892c414314f0c40ca2ca1430c210b0810420c12070001090001030cb0c210300004c30c4831e31822831020c22c10451c20c640300020724400048c18214418708418118118838728210c0c32881031c67cf0003080cc506106144245092083048
private theorem rows41_1536 : rowCheckAll 41 28087 w41_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes41_1536 : primeRows (psOf 41 28087 w41_1536 gaps1536_1664) := by decide +kernel
private theorem wk41_1536 : Work 41 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target41) rows41_1536 primes41_1536
private def w41_1664 : ℕ := 0x8f08c14a0003843871881810491430461831061813930004c82830830831810002430451860001842030c54030c35853460c608121508714400010510214f04b0c41c32453810000c30003c70001430c270218a54f3c61851c30cc4810001093102c430334b3813420991410431471491894090001551051410002013c53cf1c924e0900003030430c40003cc1053010c118d00018c24130c1440001866c63c40001c314f0c718718e1c21081030840c948908d31120f4c32430c124b30b08d
private theorem rows41_1664 : rowCheckAll 41 30707 w41_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes41_1664 : primeRows (psOf 41 30707 w41_1664 gaps1664_1792) := by decide +kernel
private theorem wk41_1664 : Work 41 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target41) rows41_1664 primes41_1664
private def w41_1792 : ℕ := 0xca0c624e3c22c46cc1471811440c90422c13c709918700014a08304324a0001880462c10c100028220a09c04330325a10f14148700024324b1820d81410001051430d204904c1060001c530e0c40002881860930862c77810dd1c3090000042181b492461472c124600038f2832c160458514f0901050c71431c62850cc3022451020c32860001462433cd1c81830c10491820871092ca0830c708d0420860c92cc18d0c600011524110c11a0c10c33c70c31c23052503010000ce0c91410c3
private theorem rows41_1792 : rowCheckAll 41 33247 w41_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes41_1792 : primeRows (psOf 41 33247 w41_1792 gaps1792_1920) := by decide +kernel
private theorem wk41_1792 : Work 41 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target41) rows41_1792 primes41_1792
private def w41_1920 : ℕ := 0x8a1831c31813ce2891063c41c60433031520c408114100010538c0431c614454f3c22851490811c82890003060000420ca2465432011830c92c72c90c82421830894874411831c52031830000c62040000c21810c629108105a2030431890c60812430421030c20833861812450cc2410003420c40001503041430480c700005b0490cf2822501d20cb20318f3810001c22ca00030728300004c0431c508434e4851051d50c104c14d0000c26041921cc0833030000cd1050491831951c50c2
private theorem rows41_1920 : rowCheckAll 41 35899 w41_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes41_1920 : primeRows (psOf 41 35899 w41_1920 gaps1920_2048) := by decide +kernel
private theorem wk41_1920 : Work 41 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target41) rows41_1920 primes41_1920
private def w41_2048 : ℕ := 0x24300018524a00024224878300024738c09e18224610218a0000c50490c10003c11822070000871810453c338f1c52041060cb04e1081ce1c32410001836423430003061830cc1902091c94475010002450c208630c08624d3c10000966c10002462852c13c30c31842c11c81031c224c59b0001871520cc00018540f14704810600014324c0002c10c10490003cd1890462531062449061471c20831030840001cb38a00031b0000423c31850464871891081433c21490c12c3189049544000
private theorem rows41_2048 : rowCheckAll 41 38707 w41_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes41_2048 : primeRows (psOf 41 38707 w41_2048 gaps2048_2176) := by decide +kernel
private theorem wk41_2048 : Work 41 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target41) rows41_2048 primes41_2048
private def w41_2176 : ℕ := 0x1440000c22cc2471081460810003420421c320f0c50c31052cc0ce14a4811033843c524c0002192441c30c21c91473c61850830c94441c30001082861022911461891412411810000901050c30c24811cb2c730c1591830cb1031c53c208a0000c10000420c608100004208308a3020c40c338d10530648100018510620309c2c404304b08a00030604518504854d0c50c11431411c20c204944720d44f2890c53c40003091833460c31410001c31841c508331204e144186043243042185241
private theorem rows41_2176 : rowCheckAll 41 41243 w41_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes41_2176 : primeRows (psOf 41 41243 w41_2176 gaps2176_2304) := by decide +kernel
private theorem wk41_2176 : Work 41 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target41) rows41_2176 primes41_2176
private def gaps2304_2432 : List ℕ := decode 64 0x1411430421050451c60890c10871410870cc1851c23450c10c62c108a18c08310e18904b0c10cb1060872034050cd0c63c60cb0433832820422531410c20450ca08310204530f0c30480462421050c30c40990c548304e0460831c20421840c8 128
private theorem gapOK2304_2432 : gapScan 44027 46747 gaps2304_2432 = true := by decide +kernel
private def w41_2304 : ℕ := 0x20100028f08a0002472512460000cf0480c51411811830000cd1050c70001031430c21925437817c50c41080810ca0000cf0573810000431c80c60831530461c20c65551410003033010003832440c9092c461c24414411020c90c43834430450c230348304600010b10340608f18d0003ca0491851090001431810000460c13d70813430c504600020774a10304c04300064c0000c21671030451472040ca0ca0422460c20cf0c41872010001060001820cc3030830490003c42411c808f144
private theorem rows41_2304 : rowCheckAll 41 44027 w41_2304 gaps2304_2432 = true := by decide +kernel
private theorem primes41_2304 : primeRows (psOf 41 44027 w41_2304 gaps2304_2432) := by decide +kernel
private theorem wk41_2304 : Work 41 44027 46747 :=
  block gapOK2304_2432 (by omega) (targetPrime target41) rows41_2304 primes41_2304
private def gaps2432_2560 : List ℕ := decode 64 0x18b0c408624108a1460460861ce0c108720414f0c31032ca1830c31860c20c414d20604228218304804210e1833c31c30c23421080c70ce3c30421c23c60c40c92032851060871441442070c31460c32440872cf0450421870a13490c2049141 128
private theorem gapOK2432_2560 : gapScan 46747 49627 gaps2432_2560 = true := by decide +kernel
private def w41_2432 : ℕ := 0x28504f0c121b0841060df0000430c93c32c40001522431c30860460cf0003871c51061ce14125f0c718104b1083c11851862c314f0832422820c618a1c60c914740b1840cc00014430810608118300024d00018a0c21060c76041c31411822032880463c6147189189283591b030490841840001811830c61cf08d34624e34504e1871031910990c20c86522062100832864850c324e0c818330624c1034410840452830c521c1530000c40000521441082c71814832d23830870000831cc000
private theorem rows41_2432 : rowCheckAll 41 46747 w41_2432 gaps2432_2560 = true := by decide +kernel
private theorem primes41_2432 : primeRows (psOf 41 46747 w41_2432 gaps2432_2560) := by decide +kernel
private theorem wk41_2432 : Work 41 46747 49627 :=
  block gapOK2432_2560 (by omega) (targetPrime target41) rows41_2432 primes41_2432
private def gaps2560_2688 : List ℕ := decode 64 0x892851051891062454021c314318414c1c20450c41822430c708408a0810831890491411462413053c30c10cf1472061d22c418314114708124204318b24318114130504620114c0c408108624118608c0430871470c20c11412420c42c1183 128
private theorem gapOK2560_2688 : gapScan 49627 52267 gaps2560_2688 = true := by decide +kernel
private def w41_2560 : ℕ := 0x1062c41893812a32012860c13d710b2453190d404604e4c22831832043030811d20483870000814833081496434813030cc0c229b1ce14a3031870000cd1094531410003860840000463812010000c50870d918c1440000c51050cc18904308d1850c54811c808c0cf3ca00018948324300010e3c10003869c55010490871c3000144000302049000285c8a0000d238720d0d82070002c71092c70001851080437090000481410421471c24851062830001840000450ca0c304224a0005c30c6
private theorem rows41_2560 : rowCheckAll 41 49627 w41_2560 gaps2560_2688 = true := by decide +kernel
private theorem primes41_2560 : primeRows (psOf 41 49627 w41_2560 gaps2560_2688) := by decide +kernel
private theorem wk41_2560 : Work 41 49627 52267 :=
  block gapOK2560_2688 (by omega) (targetPrime target41) rows41_2560 primes41_2560
private def gaps2688_2816 : List ℕ := decode 64 0x1060c908414618744114a0ce34308310630314408a1410c22413861080451020421895410c330218c1870830c118204e0c70861c314f10314a1850463c204c2011850c708f18f2412c12010c81050453462451051870812c1081188781084486 128
private theorem gapOK2688_2816 : gapScan 52267 55259 gaps2688_2816 = true := by decide +kernel
private def w41_2688 : ℕ := 0x3ce48c0c52452161cb3818441c32434c60003011020c308718210e1c318330520344320314168310c1860c600010e1c31cc0001443ca3420870003840833040001441410d320a00004228814c30a08d0c71502482430cd0430000c82040001471c32452012861832482432c144c21b1622540860c10006030c30c400010218f0000c508d0430830960c418308140900020700004f00008308128214400044a0cb3c208314424308d0810860870002070001c300004b0991c30000cf28e143045
private theorem rows41_2688 : rowCheckAll 41 52267 w41_2688 gaps2688_2816 = true := by decide +kernel
private theorem primes41_2688 : primeRows (psOf 41 52267 w41_2688 gaps2688_2816) := by decide +kernel
private theorem wk41_2688 : Work 41 52267 55259 :=
  block gapOK2688_2816 (by omega) (targetPrime target41) rows41_2688 primes41_2688
private def gaps2816_2944 : List ℕ := decode 64 0x2c11462830890c12450422835040c818414a2c41442c10c30871430c41410830cc0cc1050c70c530414604314414610204c0c23030421060c60cc18c0c80462070812421833091052411881c504308318d14604608310620918c1c3302042288 128
private theorem gapOK2816_2944 : gapScan 55259 57991 gaps2816_2944 = true := by decide +kernel
private def w41_2816 : ℕ := 0x6040002c40cc4051830463070870002880c90002430422851411822427442c40cf0ca2061500482890830c300004224228c1860c105b08a14f1980000870c70845413c605530204911214608c2894870cf3810c10001055490c904c0c10cf1cc0003c90450432041440002c12420c23c50c65820890831886c53c600015520a1c51650004890d00812012522413c30c310300008c1440c21810000c504c04348604e1121890000420c70461053c210f31b3810cf18208608c0840002c414f081
private theorem rows41_2816 : rowCheckAll 41 55259 w41_2816 gaps2816_2944 = true := by decide +kernel
private theorem primes41_2816 : primeRows (psOf 41 55259 w41_2816 gaps2816_2944) := by decide +kernel
private theorem wk41_2816 : Work 41 55259 57991 :=
  block gapOK2816_2944 (by omega) (targetPrime target41) rows41_2816 primes41_2816
private def gaps2944_3072 : List ℕ := decode 64 0x1431cc2042421061431020c14435442ca0cf0c21ce1c31410c25471500844830860451021c20421842c74411411830831c25850450c61022410c61431c31430c11494cb1022440c308c1c60c620f0c31020c30c15c70c50421c50490c8183049 128
private theorem gapOK2944_3072 : gapScan 57991 60919 gaps2944_3072 = true := by decide +kernel
private def w41_2944 : ℕ := 0xc708118548204604b24608111118b1871412090c125200024309c1860d71cc3021891d108308721b2012821853c400004818a2950c51030c304c60618304208d1830001813c515010e28600014d2441431840420c70003840006480454d518324208d14c0870002861c31862242c108a0000860c23132c70892c30c775008400019030108c4413110840933420c31c80460431024111880c218904c08a48104224108a3010840003d23022490430000465432d600004210b081087283000051
private theorem rows41_2944 : rowCheckAll 41 57991 w41_2944 gaps2944_3072 = true := by decide +kernel
private theorem primes41_2944 : primeRows (psOf 41 57991 w41_2944 gaps2944_3072) := by decide +kernel
private theorem wk41_2944 : Work 41 57991 60919 :=
  block gapOK2944_3072 (by omega) (targetPrime target41) rows41_2944 primes41_2944
private def gaps3072_3200 : List ℕ := decode 64 0x831c81c31411411471851050cd24314c0461830872c10c80c63460873030890461431831c620610224a2011410c20540c41470c31471821c20c108328c0871911c51051020c11851830460811410c23c61050422823420cf3422820c1150141 128
private theorem gapOK3072_3200 : gapScan 60919 63607 gaps3072_3200 = true := by decide +kernel
private def w41_3072 : ℕ := 0x1031840422410c20d468400048100008d0421cb1091824090460c51c84c218c6cc00008c4882c90c70c23460003c91033060c719714324c0ce04528220704900034214a08d18614724514618438114318104915e10300054d0001830c40002430d00480c748614f0832460831831860c508414d00064318404e2422446421861c32454810c51c619b0c74c300008c04608110f0000952070000810001c230c04f1812c62410000c41833490c50c40871833420c92430c13840001c310b046000
private theorem rows41_3072 : rowCheckAll 41 60919 w41_3072 gaps3072_3200 = true := by decide +kernel
private theorem primes41_3072 : primeRows (psOf 41 60919 w41_3072 gaps3072_3200) := by decide +kernel
private theorem wk41_3072 : Work 41 60919 63607 :=
  block gapOK3072_3200 (by omega) (targetPrime target41) rows41_3072 primes41_3072
private def gaps3200_3328 : List ℕ := decode 64 0x860481c518305220c0d20450c11501431872040810816030c20c904c0c210308114a20604324b0491472450420451810831c224408d1821c308f1c51110c12490c344420324148210504228224414720604b0d92c610504e102103141083241 128
private theorem gapOK3200_3328 : gapScan 63607 66499 gaps3200_3328 = true := by decide +kernel
private def w41_3200 : ℕ := 0x4c0ca0002042c628618104300010504c0ca14d0430000d011200024118e1890871410c30430831470001840001c80c508924314414700030318314718f0833cf0000810831830c100054834518a0000cb3091cb0c23c10001030001440c60000ca0cd1c214729e1823c40c928508d08c1080ca30714f04f0452071c300048504808314318c1d12cd18a1810002032410cc30a00054d30304f0c31822042820870c10000461410831810811460c90001060891411490cf2c700048a3030ca000
private theorem rows41_3200 : rowCheckAll 41 63607 w41_3200 gaps3200_3328 = true := by decide +kernel
private theorem primes41_3200 : primeRows (psOf 41 63607 w41_3200 gaps3200_3328) := by decide +kernel
private theorem wk41_3200 : Work 41 63607 66499 :=
  block gapOK3200_3328 (by omega) (targetPrime target41) rows41_3200 primes41_3200
private def gaps3328_3456 : List ℕ := decode 64 0x890c70c21023490c23041460420c42c71411880c30461472c604218408904b1c52882830832462430c40c92420c60420490841860c61410871851c50c31c30831020c334510308c04824610308630918928b0c10c20491433c70c338a384306 128
private theorem gapOK3328_3456 : gapScan 66499 69247 gaps3328_3456 = true := by decide +kernel
private def w41_3328 : ℕ := 0x18718428c3c20c52d34ce6c61853c518f0c40840450cd04600004c1812061030cc1440001c22c404c4410000d209c1c504914400004324640e1cc10600018620c0431080813051880ca14414430105b1033041431c808918354128324100014400018c08440515e1850480cc18400040c1023420813022830810cf0c808310c04308338a3cf20d0c624930824c30a1470005430610c608330854318440604618618a30230d18a0001524840001464871870870d131208f0c11856c11436c2086
private theorem rows41_3328 : rowCheckAll 41 66499 w41_3328 gaps3328_3456 = true := by decide +kernel
private theorem primes41_3328 : primeRows (psOf 41 66499 w41_3328 gaps3328_3456) := by decide +kernel
private theorem wk41_3328 : Work 41 66499 69247 :=
  block gapOK3328_3456 (by omega) (targetPrime target41) rows41_3328 primes41_3328
private def gaps3456_3584 : List ℕ := decode 64 0x2432c10c31430430843030831895820421c21150c61850421c60830c60430832864850450463c51030c20c72070c31852981411830831834051c20c42c718e3040841461030c50c40c510320714328314c0c118c45528218118204614109b043 128
private theorem gapOK3456_3584 : gapScan 69247 72139 gaps3456_3584 = true := by decide +kernel
private def w41_3456 : ℕ := 0x3953452410000e00420460c10003020c42033082c90cf3041cc0431cb1830001410480490480c20ce1cb1860c40000cc04518604349914d0c90000a10463c62033c904e30c00009000014614318f1d41881853ca0810422431c20d70c31c28462420453460002823090c71c610c2c70d51831461442074c51c30830c60c420130e11218b2d348a0c25820cc0c71440cc20308d0cc5480810cc2831c309220310634f1090000c84021412830c55531c60002030cc0001860870001030c90000c8
private theorem rows41_3456 : rowCheckAll 41 69247 w41_3456 gaps3456_3584 = true := by decide +kernel
private theorem primes41_3456 : primeRows (psOf 41 69247 w41_3456 gaps3456_3584) := by decide +kernel
private theorem wk41_3456 : Work 41 69247 72139 :=
  block gapOK3456_3584 (by omega) (targetPrime target41) rows41_3456 primes41_3456
private def gaps3584_3712 : List ℕ := decode 64 0x34914304b0c13020c31030c20d00c61441411493421c52831823031090840c81c50451cc0812061020c60490c51871470891831862830d20840c50460c811d2431050453c70830460c324e0460c20c708604540204b2493010cf1441460432c7 128
private theorem gapOK3584_3712 : gapScan 72139 75011 gaps3584_3712 = true := by decide +kernel
private def w41_3584 : ℕ := 0x6482093900c40000c11030001820c70c314134e08318308104931118224f2491c518900010614720c2041c521630244334b08118331528b2852070ce30c2832820870002890c330214100044118918318724910600030228808d0431c828334514724f14129210f0db2c61432c62031414491881870002092430461d40c614d1c628b0c100024340c24530918400048e14f1c86020810003540832c11093860ca0430003070420c40001841831031cc0001cb0540a22450c4141000209043111
private theorem rows41_3584 : rowCheckAll 41 72139 w41_3584 gaps3584_3712 = true := by decide +kernel
private theorem primes41_3584 : primeRows (psOf 41 72139 w41_3584 gaps3584_3712) := by decide +kernel
private theorem wk41_3584 : Work 41 72139 75011 :=
  block gapOK3584_3712 (by omega) (targetPrime target41) rows41_3584 primes41_3584
private def gaps3712_3840 : List ℕ := decode 64 0x430810830c70c91411830842430861032460810842030c114130505e1850c71460c60c61033170c414604624608114408a14408318a14610318b0431850420ca0870c204324c60518318114114a0870c80c40863060431851844430432d5051 128
private theorem gapOK3712_3840 : gapScan 75011 77747 gaps3712_3840 = true := by decide +kernel
private def w41_3712 : ℕ := 0x4208700018325014a10b2880c24470001c52850840c33923cf24a0842090420c20830430000810451876071840000840001050cc0000c660c0c11092544470c70c120118d0cf1890832430c325004e1033060002881053c830d00024429708a0ce2892033430ca1868850d50cc10b1881880870003082421900000c77473868471c21833c40002881d13051891c31814090930001840002413950c41491431410430c214118c0c718400018e04508110c14308a2860001c83810c4000504
private theorem rows41_3712 : rowCheckAll 41 75011 w41_3712 gaps3712_3840 = true := by decide +kernel
private theorem primes41_3712 : primeRows (psOf 41 75011 w41_3712 gaps3712_3840) := by decide +kernel
private theorem wk41_3712 : Work 41 75011 77747 :=
  block gapOK3712_3840 (by omega) (targetPrime target41) rows41_3712 primes41_3712
private def gaps3840_3917 : List ℕ := decode 64 0xe04c1475060430c50cc2411472c708108708418504234f20c1050c109210c1441832071820c70cf14904618e0c30c118f147182108348046389 77
private theorem gapOK3840_3917 : gapScan 77747 79687 gaps3840_3917 = true := by decide +kernel
private def w41_3840 : ℕ := 0x2c400008f2432451030840004850c20ca1414830840001866480811c80cc0002836092042c348b5410001030861430431860c924a24d0002431c33c321514148314c04224720918324619210204818304918d0000c208f0840c73431c60000c80831410c51c81864c538a2031c60001021440c1
private theorem rows41_3840 : rowCheckAll 41 77747 w41_3840 gaps3840_3917 = true := by decide +kernel
private theorem primes41_3840 : primeRows (psOf 41 77747 w41_3840 gaps3840_3917) := by decide +kernel
private theorem wk41_3840 : Work 41 77747 79687 :=
  block gapOK3840_3917 (by omega) (targetPrime target41) rows41_3840 primes41_3840
private theorem ans41 : (a 41).Prime ∧ (a 41+4).Prime :=
  answerOne target41 (primeRows_sound cousin41 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk41_0 wk41_128) wk41_256) wk41_384) wk41_512) wk41_640) wk41_768) wk41_896) wk41_1024) wk41_1152) wk41_1280) wk41_1408) wk41_1536) wk41_1664) wk41_1792) wk41_1920) wk41_2048) wk41_2176) wk41_2304) wk41_2432) wk41_2560) wk41_2688) wk41_2816) wk41_2944) wk41_3072) wk41_3200) wk41_3328) wk41_3456) wk41_3584) wk41_3712) wk41_3840)
private theorem target42 : Target 42 15439 15443 648563 := by decide +kernel
private theorem cousin42 : primeRows [15443] := by decide +kernel
private def w42_0 : ℕ := 0x2803c11000ca0400c30810001890814000005411440000812831870c00c30002470400000403041841440840c00c72ca1800400000400c42830c414a1413432010000c10810c600020d0000c100010308100004f0c40400430001410810401003030c10003490403870810c10c60840870c60430000c10001410d20000900000841800400000c30812440402400001001000c00841c00810000401811441810810001000400400000c30000810000c40001c6081000040040000040000000
private theorem rows42_0 : rowCheckAll 42 3 w42_0 gaps0_128 = true := by decide +kernel
private theorem primes42_0 : primeRows (psOf 42 3 w42_0 gaps0_128) := by decide +kernel
private theorem wk42_0 : Work 42 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target42) rows42_0 primes42_0
private def w42_128 : ℕ := 0x811443870c31441800811060460842470000437412011c01030002011410001810400400400c104f0840000c60000c30810000c14000000460401000c02801811410811800c11c30c004010004638a0400870000403c10000841000000432410460c72440000401841811033092410c10c73040461c900030318a1410c10400c00000810000cd0400840400cd0840000900400c30400400000c10551800c40433c01800000430c11830c40460001810810c00401410001442460c1081000400
private theorem rows42_128 : rowCheckAll 42 1571 w42_128 gaps128_256 = true := by decide +kernel
private theorem primes42_128 : primeRows (psOf 42 1571 w42_128 gaps128_256) := by decide +kernel
private theorem wk42_128 : Work 42 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target42) rows42_128 primes42_128
private def w42_256 : ℕ := 0x3404440c10812400000c72800461440400001801810000c10001440811800811441061031000000d93010401410002800840002010cd0813014411c01060402801410400000c10431411830c61410c60401810ca0cd00024d0842460c32400401441001440002800c62830433011000000430810840c10003401060c00400c10431800461000490c30c61800c00c31801c30401500c60843010870000811410006400400000c10000c11c00000431831030433435012071411c014a08d0c4144
private theorem rows42_256 : rowCheckAll 42 3623 w42_256 gaps256_384 = true := by decide +kernel
private theorem primes42_256 : primeRows (psOf 42 3623 w42_256 gaps256_384) := by decide +kernel
private theorem wk42_256 : Work 42 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target42) rows42_256 primes42_256
private def w42_384 : ℕ := 0x2460c10cd0c01c02804840430c33011c30000430c308120d0000ca0003810001800000c10002801440810c42402dc1c61831871800c419510014114a1440000d20c70002830810400460c00ca0c30000cd0400c41c60c60002410c11500000400434002400c400020118108108130a0402802471c03402011410c13010c10000872460812ca0c108d2410400c42800c10401000431000c000018004f0431000840cd0430c30006000001031801090000430404860c10400000c31440c1180000
private theorem rows42_384 : rowCheckAll 42 5779 w42_384 gaps384_512 = true := by decide +kernel
private theorem primes42_384 : primeRows (psOf 42 5779 w42_384 gaps384_512) := by decide +kernel
private theorem wk42_384 : Work 42 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target42) rows42_384 primes42_384
private def w42_512 : ℕ := 0xc71001840000401090003c024004300018a0c00c10810001801812830400c32440840d22833040000461811440812010c008700008408d0000811032411411800003093490000810873811802c70002410401030c11150401442830000400c11032442c40003011001831413491411413010400002411410840460c12490870002836c40c00cd0000c30002441800c030108d1061410810001803842410003c60870c10000491000000431c31440840000811001412072c40c3144000081081
private theorem rows42_512 : rowCheckAll 42 8123 w42_512 gaps512_640 = true := by decide +kernel
private theorem primes42_512 : primeRows (psOf 42 8123 w42_512 gaps512_640) := by decide +kernel
private theorem wk42_512 : Work 42 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target42) rows42_512 primes42_512
private def w42_640 : ℕ := 0x810c000080404044d2471c004604009610314118110018f00004004004004008100020118a1c01c33180870c13c01800462011000812c40003c714170f0c34830001001031c60002802c40001810430000810c11873430430810461441030c02011891410001030000c10401810c01000c70c33c104010048a0000c60810403c11410001000401030d23c10c31801412443090400c31031410c10c04cf0c01004842070000430000d51806400000811090900841802440430000c308d0c1040
private theorem rows42_640 : rowCheckAll 42 10343 w42_640 gaps640_768 = true := by decide +kernel
private theorem primes42_640 : primeRows (psOf 42 10343 w42_640 gaps640_768) := by decide +kernel
private theorem wk42_640 : Work 42 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target42) rows42_640 primes42_640
private def w42_768 : ℕ := 0x1030c03870c70c10c13c04802011c60400000ca0c12070001901811000841060001800005400000d650404020a04014408160d1802463c11443811440811445c758300018f0002011870430001804875433c33c01841832010000402472800c00430000c14410002800002410842830811000000c10c30402410000460cd0460c10c10c30810550c11441800401410402010001c025608124d3430000460c00001890000811c60001060432c70005010000435800c10002400000400c0046150
private theorem rows42_768 : rowCheckAll 42 12791 w42_768 gaps768_896 = true := by decide +kernel
private theorem primes42_768 : primeRows (psOf 42 12791 w42_768 gaps768_896) := by decide +kernel
private theorem wk42_768 : Work 42 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target42) rows42_768 primes42_768
private def gaps896_908 : List ℕ := decode 64 0xc90861c30c20c4081 12
private theorem gapOK896_908 : gapScan 15259 15439 gaps896_908 = true := by decide +kernel
private def w42_896 : ℕ := 0xc46000430810842410813c1084181201000
private theorem rows42_896 : rowCheckAll 42 15259 w42_896 gaps896_908 = true := by decide +kernel
private theorem primes42_896 : primeRows (psOf 42 15259 w42_896 gaps896_908) := by decide +kernel
private theorem wk42_896 : Work 42 15259 15439 :=
  block gapOK896_908 (by omega) (targetPrime target42) rows42_896 primes42_896
private theorem ans42 : (a 42).Prime ∧ (a 42+4).Prime :=
  answerOne target42 (primeRows_sound cousin42 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk42_0 wk42_128) wk42_256) wk42_384) wk42_512) wk42_640) wk42_768) wk42_896)
private theorem target43 : Target 43 65839 65843 2831167 := by decide +kernel
private theorem cousin43 : primeRows [65843] := by decide +kernel
private def w43_0 : ℕ := 0x2411820411470871060d00000cb3012470003001000003822c10cb1032010002082400000c00c40490400411831810c21c08410000ca0cd04114418c1871030c10000c40c80840001060001030001810c70002420c20411c30000412832420432430400002421420410400402841030821452440000460000c01060001c00002c10462040000410401000820c600008814b2802011c61410000c42410c104014100004d1420810002400000c00000c30000400c10002081c0000081000000
private theorem rows43_0 : rowCheckAll 43 3 w43_0 gaps0_128 = true := by decide +kernel
private theorem primes43_0 : primeRows (psOf 43 3 w43_0 gaps0_128) := by decide +kernel
private theorem wk43_0 : Work 43 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target43) rows43_0 primes43_0
private def w43_128 : ℕ := 0x3040822c20850821411410c114b1440c10000840411030c01860000410430000c20810411012891c314100010600014d0490000821830000840c02c21832d01803c41813c10c10c008a0c21480cb3820413c100008a18100018118900030504318038e0430001471841011030c11840c30c30471820430006c32842810c41811c00000400001011873411030810840001890400842840c00000412c10820c304010114400004008b0c93461810001452cb2021010840000c7441084100000081
private theorem rows43_128 : rowCheckAll 43 1571 w43_128 gaps128_256 = true := by decide +kernel
private theorem primes43_128 : primeRows (psOf 43 1571 w43_128 gaps128_256) := by decide +kernel
private theorem wk43_128 : Work 43 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target43) rows43_128 primes43_128
private def w43_256 : ℕ := 0x850431421810c10000400440d00c50840000c03c100004300084d1042840cd2c51034c01030000c51921030430001820c30004811810c13cd24a1450811803081422430000c20c41420873c11064420c11421062010000c70c11970c00c40810910410870000c40412833410c11440002420855800cd0002440430850412020c40871030441821452432c53c01410c104a14108105008508a1810001852070000470c70001090000493840000c718318010048718e3031042830c30c20c10cf
private theorem rows43_256 : rowCheckAll 43 3623 w43_256 gaps256_384 = true := by decide +kernel
private theorem primes43_256 : primeRows (psOf 43 3623 w43_256 gaps256_384) := by decide +kernel
private theorem wk43_256 : Work 43 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target43) rows43_256 primes43_256
private def w43_384 : ℕ := 0x2010c10411c004110a10410a2801411870002411031421800001c00000c10001000002460000cd0430814003c434104024108528904150b0430840491890001010430001441010c410008a1c32800000410c308214724400030024038400014110a6c10c00490006003432410c41032441041452c71c11420810413071c600008110444215a1011900c21030d32801c014218468508e0870000d12080c40430cb1420911800000430000402410840000490462400c418300024518014b183000
private theorem rows43_384 : rowCheckAll 43 5779 w43_384 gaps384_512 = true := by decide +kernel
private theorem primes43_384 : primeRows (psOf 43 5779 w43_384 gaps384_512) := by decide +kernel
private theorem wk43_384 : Work 43 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target43) rows43_384 primes43_384
private def w43_512 : ℕ := 0x10914224300008a20700008a28c3c00001031411421c00000c428010618710018e0411000413c10003040cd2920811043073c10003043c900010314504714b14400024f1090001c61c10432802400000d10901870ce2440c93851830005040ce1410db2490003c10cb24124508b0c21801423070001810c430f0c324808520100010d24419028900018400014108230504a1410c00c22d000024804424a00014518548c0006d00c00001a238d48e04c0000850c018110604d1421810000460c0
private theorem rows43_512 : rowCheckAll 43 8123 w43_512 gaps512_640 = true := by decide +kernel
private theorem primes43_512 : primeRows (psOf 43 8123 w43_512 gaps512_640) := by decide +kernel
private theorem wk43_512 : Work 43 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target43) rows43_512 primes43_512
private def w43_640 : ℕ := 0x4430000018204620720105018690419d0c70cc1c418c10300014d5812c21422460000c91441c908121310d0c0b051843001811030912860000d02470410c70870000c00c20c10002421c90001840430001042cb0c20900c44000820c11410821480490c60001810002070d81800821860c118a0413c01041840000c32801c42051000001c124b2873000c41540810c508504108a1d63431c00410c30cd10618708b1cc0002400000c80470c10000c14011803d614a1c008a000040205081184
private theorem rows43_640 : rowCheckAll 43 10343 w43_640 gaps640_768 = true := by decide +kernel
private theorem primes43_640 : primeRows (psOf 43 10343 w43_640 gaps640_768) := by decide +kernel
private theorem wk43_640 : Work 43 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target43) rows43_640 primes43_640
private def w43_768 : ℕ := 0xc11011ca20215f0c42840c92812450810000462ce30c0000ca08425128314400004900004c0000811c90473c004604408108a0d00c74011000c00ca0410400c80c90001830001c00851840001000c448f5c408110a24158900034414740109408a00038d2c10000430000400c10410c71440004861420411870002801161801880c22401031412430811420c23c42111030003040413402050840002c80c000004300004014400014e183184000144000142250100000253000241104305243
private theorem rows43_768 : rowCheckAll 43 12791 w43_768 gaps768_896 = true := by decide +kernel
private theorem primes43_768 : primeRows (psOf 43 12791 w43_768 gaps768_896) := by decide +kernel
private theorem wk43_768 : Work 43 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target43) rows43_768 primes43_768
private def w43_896 : ℕ := 0x4008218110c1510c42010001822c218220100004a0812412081c93c10c10c700015104c0c72c10523ce08120b0461420411c334a1c02830003c21030001c60823411000461002890001810c700020104108448020100014b10004110018300018a0d30c50c20c01071040c00c600014a1064811c00c10002010002891821564870490005411001c10c24800c60002803473c70003000000c600004000004708528710d1410460410c71821840002423824032d01c42080823012410c40c0000
private theorem rows43_896 : rowCheckAll 43 15259 w43_896 gaps896_1024 = true := by decide +kernel
private theorem primes43_896 : primeRows (psOf 43 15259 w43_896 gaps896_1024) := by decide +kernel
private theorem wk43_896 : Work 43 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target43) rows43_896 primes43_896
private def w43_1024 : ℕ := 0x1800002020841801002130001440852080c40c30000c71c130125f24418a1c01c40440881452c70002440c00581855450c21005c11060d608b7014420c40c70440c400048904600030018018a28f1813d44030000c71873060c10c00cb0811c11c310618a0461c34870c01472471840c41805841421d820400050724a04328104c0000c20470810000cd0002472011420cb30d0c11030460001c30c30c60002c14843ca18605304120a1410c41421483851410c42432402410ca0c544a00028a
private theorem rows43_1024 : rowCheckAll 43 17599 w43_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes43_1024 : primeRows (psOf 43 17599 w43_1024 gaps1024_1152) := by decide +kernel
private theorem wk43_1024 : Work 43 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target43) rows43_1024 primes43_1024
private def w43_1152 : ℕ := 0x1890c80843c03c224a0003811470002c220b1413c82811c61c02830c10000414c30002c148019320b10110a20208208404614100010d0472040002c81040440c32873840000c11c314a0000500842420c51c70cc1410871030461cc0001821030000c600010630314424208a0000401840000853042401420810002431453400000cc1ca2433d00870003010470430000853103c900018128c20724714124000030124228409c0400c11820c804404114a0d814700010d0c12860000c704114b
private theorem rows43_1152 : rowCheckAll 43 20347 w43_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes43_1152 : primeRows (psOf 43 20347 w43_1152 gaps1152_1280) := by decide +kernel
private theorem wk43_1152 : Work 43 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target43) rows43_1152 primes43_1152
private def w43_1280 : ℕ := 0x18230e14710040c0000c90002410001c114504704314210004114b2863c20c90005532430001851910840000c20870000cb4c910308109d0c01032422890000c11421c000030308414818b0840c714100044d1871002501420c40002cb1c018d3c41440000c10411040852450c010c0000d63070400002c21004010c718100005b0002040004c105b24110031008118208a0461870430401512840c218110c3440470461931881c30000c71001c13ca1cd0430401c91c00c300018a0001470c3
private theorem rows43_1280 : rowCheckAll 43 22739 w43_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes43_1280 : primeRows (psOf 43 22739 w43_1280 gaps1280_1408) := by decide +kernel
private theorem wk43_1280 : Work 43 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target43) rows43_1280 primes43_1280
private def w43_1408 : ℕ := 0x1813010002410431853900003820c20c600050a00004300008454c0490000411000000410c41040811421c90c724618524304300021618140608504120218a0c805b2832c404418a0000cd2020810821c10c30401014470005893c41031c618404a10024310d14a3060c70460000c238a41204a1ca1810c81835870c01860413411411810000c42410851c01411824c90000403473840000c11000001c92c10472020401811812440c000020b2402c11841030007c408d00004c2080c024a147
private theorem rows43_1408 : rowCheckAll 43 25439 w43_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes43_1408 : primeRows (psOf 43 25439 w43_1408 gaps1408_1536) := by decide +kernel
private theorem wk43_1408 : Work 43 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target43) rows43_1408 primes43_1408
private def w43_1536 : ℕ := 0x1410c520e54114a0430400430005440c11453c010300004408e18210a4011844010471c30c70823d01802800c41042c20821531865c100050230304418118441324210328410d2411000c30001001422160c320a0840003031450cc5c42421009c72081c368114114b0883050401810ca0c40000c90000402c50851030000ca2451c42421014c32021870c01850441831c90002431410000470c204308d0843003072020cd2c804c2450c40c00c10ea0000c24030ca0c4181245344145842
private theorem rows43_1536 : rowCheckAll 43 28087 w43_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes43_1536 : primeRows (psOf 43 28087 w43_1536 gaps1536_1664) := by decide +kernel
private theorem wk43_1536 : Work 43 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target43) rows43_1536 primes43_1536
private def w43_1664 : ℕ := 0x28a30160400040304008204004038210304c08a1802c10002440990c105034900018610a34f0000c10c210a30a3415021c31011801ca1036490000c114204408230f24360d14400018600018d0000c438e0c118d30d0822870c018204c0001410c41002865051065872c454118128604104318000028a3820840000c90822d304304a0840001423c328300018a0c704644a0430000c31811873c00000c21012c70001801420814000880c118a24324304609105b1250411031120490c5101b46
private theorem rows43_1664 : rowCheckAll 43 30707 w43_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes43_1664 : primeRows (psOf 43 30707 w43_1664 gaps1664_1792) := by decide +kernel
private theorem wk43_1664 : Work 43 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target43) rows43_1664 primes43_1664
private def w43_1792 : ℕ := 0xc30c20ce18a2041040c30401061c11c41830d81cc1410001812c21805c70004421c01031890000410c10461001870853071c654100018c0822055041000000c20c73c10c90435c40002421013000002473810521811c02071c41c90840000cb1c06080c70430cc0840002c20816c31410825410c32451c010104c1e50c10823010d605010c00030a14134030508e0431811d004308114124218121008b1ca24a0411cc0490000400873030411cc4010cd0c41825840c04060000c10c92016c7
private theorem rows43_1792 : rowCheckAll 43 33247 w43_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes43_1792 : primeRows (psOf 43 33247 w43_1792 gaps1792_1920) := by decide +kernel
private theorem wk43_1792 : Work 43 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target43) rows43_1792 primes43_1792
private def w43_1920 : ℕ := 0x811424c318054224a04034c1801813021c10c10401000001810410460811892630470c704418630e3430000c40000c12041ca1831c918118118004428a3050461451031c02403072c52890001890840003140430c10c22c70472020c72c20430c34c40561cf0c20851010ca3070c204600008204c00008a2c110708218100028014118108b3030841821011c314a0001c10870000436000005801414840c405c20204a1800490430c900019005218404c1100cd0001d209128330422308b7c7
private theorem rows43_1920 : rowCheckAll 43 35899 w43_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes43_1920 : primeRows (psOf 43 35899 w43_1920 gaps1920_2048) := by decide +kernel
private theorem wk43_1920 : Work 43 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target43) rows43_1920 primes43_1920
private def w43_2048 : ℕ := 0xc60000440c00000440c188300008114e3040ca4810c20c00000c708a08d0001063160c00000c33c314b2411811c41841863c23821450413401c00001811420c40001073820430cc7821c31922400000822410410c22410811c000014418000004931654148114518144a1850c01191870c100030010d08d0002451870462080430001071cc00011244a08100014a0c225318108a2c40882440c20c204014400018228900024a0000411450470d80842071070d70c20c10ca0820c110018d000
private theorem rows43_2048 : rowCheckAll 43 38707 w43_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes43_2048 : primeRows (psOf 43 38707 w43_2048 gaps2048_2176) := by decide +kernel
private theorem wk43_2048 : Work 43 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target43) rows43_2048 primes43_2048
private def w43_2176 : ℕ := 0x810000ce15a1c03cb14b30c00011c2480d30410c21c03070d109108a1811033814810c00000c310322b0472041411c31c724d0460430c60003820c30440410c20440c71801c00000400500401c15046c20c31420c714b3470c10c10850c30000c60003023c70c70002c20c240c0c82800d13036c76c018900004128004104330304618424900030104724738564f0cb04914b0813021c11c01031801420401c11860000841913c00c01c30000c054114e1850c10c50871032410c1142244189
private theorem rows43_2176 : rowCheckAll 43 41243 w43_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes43_2176 : primeRows (psOf 43 41243 w43_2176 gaps2176_2304) := by decide +kernel
private theorem wk43_2176 : Work 43 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target43) rows43_2176 primes43_2176
private def w43_2304 : ℕ := 0xc900010004c0001c01911440001030c848148a1031810001c30d00c30001800821871882840491820840c53121800002c20410430001411480c21450c10400913c00c020100018a04900018114104114214d4811031810472401902080440c21450c70852580001810840462c21810000812801ca18400018130300034028634118114124724900024108418108d4840002040000c21c40ca1450cc28c3011001820cf1871821031030400000400007823040461c128900018c0c60c414b180
private theorem rows43_2304 : rowCheckAll 43 44027 w43_2304 gaps2304_2432 = true := by decide +kernel
private theorem primes43_2304 : primeRows (psOf 43 44027 w43_2304 gaps2304_2432) := by decide +kernel
private theorem wk43_2304 : Work 43 44027 46747 :=
  block gapOK2304_2432 (by omega) (targetPrime target43) rows43_2304 primes43_2304
private def w43_2432 : ℕ := 0x2440401001041441810c000018370114414a0000c72010403881001860006432c22461041c330708110c0910c104004111c0c408b0c71451c118404024109a0c11850841000003010c820418004f0000c40001c324e1990cf18c08429b2810c72c530024b0c318d18309005f1420ca2520c30000401c710308a2070c13411851822831c03c21a80850c70c11d90c010a2043023010c82c21014c00c00873033840443401c41c92400001830002440c60410430cc1010821421530000c40c1000
private theorem rows43_2432 : rowCheckAll 43 46747 w43_2432 gaps2432_2560 = true := by decide +kernel
private theorem primes43_2432 : primeRows (psOf 43 46747 w43_2432 gaps2432_2560) := by decide +kernel
private theorem wk43_2432 : Work 43 46747 49627 :=
  block gapOK2432_2560 (by omega) (targetPrime target43) rows43_2432 primes43_2432
private def w43_2560 : ℕ := 0x1410871845041452c428010c1c404110425b2451471c71011414470c02841441860410430002413042440c22432402c138d4420cc0851862410c40000403c01030c40000c125b0003840c34030001810460c31060c600028408b0d01820432010c248208a19008525754100010c18114400010418300030444204f1471470c900008a00008e2470000c20430001c00c00c41c11c00001442890840000441484410cc0002930400c41411420411c30c10000400000c21c61c034d0c10000c70c7
private theorem rows43_2560 : rowCheckAll 43 49627 w43_2560 gaps2560_2688 = true := by decide +kernel
private theorem primes43_2560 : primeRows (psOf 43 49627 w43_2560 gaps2560_2688) := by decide +kernel
private theorem wk43_2560 : Work 43 49627 52267 :=
  block gapOK2560_2688 (by omega) (targetPrime target43) rows43_2560 primes43_2560
private def w43_2688 : ℕ := 0x1420850c13440c04870490872413025040002471850c774710158a0c70870c14043821014cc1421001540cc0003852801830000ca30d34a1030001800c44c00005cd0cc2891860001073c21813405830814000412431c00400002080c30003461c319104910318148219008a1570c10870d71451000003010c20430001cd2800002424000c41545c140618008404300005b0000c600030e3431c70490000400ce0c70822401c41831001812010001c00000430001452432cd0003032c8244044
private theorem rows43_2688 : rowCheckAll 43 52267 w43_2688 gaps2688_2816 = true := by decide +kernel
private theorem primes43_2688 : primeRows (psOf 43 52267 w43_2688 gaps2688_2816) := by decide +kernel
private theorem wk43_2688 : Work 43 52267 55259 :=
  block gapOK2688_2816 (by omega) (targetPrime target43) rows43_2688 primes43_2688
private def w43_2816 : ℕ := 0x1c90001440c01010823030c46030001220c10000ca14224208a3c830d60014d04114118b3001010c70c40840000cb7480c32442403460cc0c23070000810811841810c12410c50c73241480d00c10c02453042830000d65412c20430c44011090000c12810874840c10000c334a1870440821c414550514204110600018a18010114100028128010361f30008a0442400870001870c31876840003021c03460433c23840400001ca08114d24504a1440460c10812081074c708a00014120b180
private theorem rows43_2816 : rowCheckAll 43 55259 w43_2816 gaps2816_2944 = true := by decide +kernel
private theorem primes43_2816 : primeRows (psOf 43 55259 w43_2816 gaps2816_2944) := by decide +kernel
private theorem wk43_2816 : Work 43 55259 57991 :=
  block gapOK2816_2944 (by omega) (targetPrime target43) rows43_2816 primes43_2816
private def w43_2944 : ℕ := 0x5800c90c26822410886471800470c21030401c15436090000ca2040c92410c42c23c21c71813c40820401c11810c100020814a2411c10812810c010a1c420204c0e40001c01451c62c234c00008110c0c418108848600048900048228a1030c114b0430822800006060841441813812490001542455282492021870c41801560000c00c12081530cd1440c10c12871d90c31830821810411c78e53cc18a0494c740318790104600008718714b2470000c010714700020b18a0c1240244000407
private theorem rows43_2944 : rowCheckAll 43 57991 w43_2944 gaps2944_3072 = true := by decide +kernel
private theorem primes43_2944 : primeRows (psOf 43 57991 w43_2944 gaps2944_3072) := by decide +kernel
private theorem wk43_2944 : Work 43 57991 60919 :=
  block gapOK2944_3072 (by omega) (targetPrime target43) rows43_2944 primes43_2944
private def w43_3072 : ℕ := 0x3812403011815471840c100010000018a0413851800410c30812021870410c03060000910852841871811800002cb1c34c010024208204c2c20c50c11cf0d00001011801891470431872421861846071900431881120000840001813c00000401061823d30c50c42056d20ce18134c1042982830003ca04f1451c13c309404704c04430a08e04014b0431470000471031801470000ca28900004000018710f0431411451030000842871532083c91410816c80431870cc1090000871ca600000
private theorem rows43_3072 : rowCheckAll 43 60919 w43_3072 gaps3072_3200 = true := by decide +kernel
private theorem primes43_3072 : primeRows (psOf 43 60919 w43_3072 gaps3072_3200) := by decide +kernel
private theorem wk43_3072 : Work 43 60919 63607 :=
  block gapOK3072_3200 (by omega) (targetPrime target43) rows43_3072 primes43_3072
private def gaps3200_3300 : List ℕ := decode 64 0x816030c20c904c0c210308114a20604324b0491472450420451810831c224408d1821c308f1c51110c12490c344420324148210504228224414720604b0d92c610504e102103141083241 100
private theorem gapOK3200_3300 : gapScan 63607 65839 gaps3200_3300 = true := by decide +kernel
private def w43_3200 : ℕ := 0x38d0001420c50821410490cd00004708504038512b08a0000cd14209610000034478104600025014438814524000014700008408a00008128004704328034444730b38b1c33c40e318118c3082c43cb0402400004012483470cb3430ce0520811030000ce2433c21000000812c20de0991880810851871800001411812840c00c30851440000c91813431423c16c40000c330a081000
private theorem rows43_3200 : rowCheckAll 43 63607 w43_3200 gaps3200_3300 = true := by decide +kernel
private theorem primes43_3200 : primeRows (psOf 43 63607 w43_3200 gaps3200_3300) := by decide +kernel
private theorem wk43_3200 : Work 43 63607 65839 :=
  block gapOK3200_3300 (by omega) (targetPrime target43) rows43_3200 primes43_3200
private theorem ans43 : (a 43).Prime ∧ (a 43+4).Prime :=
  answerOne target43 (primeRows_sound cousin43 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk43_0 wk43_128) wk43_256) wk43_384) wk43_512) wk43_640) wk43_768) wk43_896) wk43_1024) wk43_1152) wk43_1280) wk43_1408) wk43_1536) wk43_1664) wk43_1792) wk43_1920) wk43_2048) wk43_2176) wk43_2304) wk43_2432) wk43_2560) wk43_2688) wk43_2816) wk43_2944) wk43_3072) wk43_3200)
private theorem target44 : Target 44 46723 46727 2055847 := by decide +kernel
private theorem cousin44 : primeRows [46727] := by decide +kernel
private def w44_0 : ℕ := 0x1c30480862470811412040001050862c40001031c00001803840c01812040001400c30000c05400c10870c30460400891813840000480860c81890401400c41000002040c50c000004300004300004010f00010b1400c60c30000c01410450c10463070000c01400c01031441403060c00c30c30002410002070c00001830003430400840000481411002460400000860c00810c01c32040000860450430403c00001430c30430001c30000c10000490000cc0430002000c1000040000000
private theorem rows44_0 : rowCheckAll 44 3 w44_0 gaps0_128 = true := by decide +kernel
private theorem primes44_0 : primeRows (psOf 44 3 w44_0 gaps0_128) := by decide +kernel
private theorem wk44_0 : Work 44 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target44) rows44_0 primes44_0
private def w44_128 : ℕ := 0x1050c32400453000400c02402480400430001c00c80810c01030002493460001400cc1851852c42c10400001440000c03040003000c60000813c004e1412070c70811400812460c31471cb0831832000c50810000c70c40001830c40000c00c61cf20028600004f44c1050811000811002c10c61401410002430480511440481440001840001431431851c314148900010308a1831830d30003031413800c01c01850c30001032000840403030000c50c03110c00c000010e186292309000100
private theorem rows44_128 : rowCheckAll 44 1571 w44_128 gaps128_256 = true := by decide +kernel
private theorem primes44_128 : primeRows (psOf 44 1571 w44_128 gaps128_256) := by decide +kernel
private theorem wk44_128 : Work 44 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target44) rows44_128 primes44_128
private def w44_256 : ℕ := 0x4804020914f1890003000c66c13831800000461cf0000c10000c00481800c03000811832400001461830461890000512410000431862000400c01854000400c82060430000c51c03031411804830480c60830c70c00001c80844c80c10400401830c50c10001882061030c52c44060001831460811440000c804908630f0c01810402861430452030811800810433450831000400c00c50cc1440000c50c00000c518100014a0000430c600014344110614738314024114304008a186083204
private theorem rows44_256 : rowCheckAll 44 3623 w44_256 gaps256_384 = true := by decide +kernel
private theorem primes44_256 : primeRows (psOf 44 3623 w44_256 gaps256_384) := by decide +kernel
private theorem wk44_256 : Work 44 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target44) rows44_256 primes44_256
private def w44_384 : ℕ := 0x2801441851470c60c920610508108a1830001490c41461000002860000400006030001840000c60c30c330704314014a2801cb1410c00450c11890c41830000c30490001032433811030c40cf2010001c82430450810c000008a18c0810001030c90d20c10490000461c31411082462030865451121083801800c014724000014178314904504818608608104014124a1830c13c00c60c60001490830810431492000c51030002800003031811000001440c348f0c00810002000c00451c9000
private theorem rows44_384 : rowCheckAll 44 5779 w44_384 gaps384_512 = true := by decide +kernel
private theorem primes44_384 : primeRows (psOf 44 5779 w44_384 gaps384_512) := by decide +kernel
private theorem wk44_384 : Work 44 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target44) rows44_384 primes44_384
private def w44_512 : ℕ := 0x1831431c30001c30430001c90c02010005403815000810002400901032481c03c00c01831832c70001050cc24608118518108100020a1c90000d21400890c304300010008400030630608408a2c70001801411031462400430860840001410c610324008400010530b1891461460921032030490000c00c06090c010820028000020354010324a0004840000c91050830482c110c1433840001c514318100014304e1470002cf0c10000490d23030520000891030c60812004c81830000c0484
private theorem rows44_512 : rowCheckAll 44 8123 w44_512 gaps512_640 = true := by decide +kernel
private theorem primes44_512 : primeRows (psOf 44 8123 w44_512 gaps512_640) := by decide +kernel
private theorem wk44_512 : Work 44 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target44) rows44_512 primes44_512
private def w44_640 : ℕ := 0x863060002031061c00432430401430c50810c40c81811000003035060861850c40002011903c00401c01401830c80432860c71440c80400003c414318014a183000046b001840001460400000430430005481430c02461431500c30e72c11830c00462800002490000c45403c10481830864433800810451410000402410861800c000004e18b1403841441830cc1460c90860841c50c31960833000c01411885c32010000c00001402482c40001830c02c10c50c31830810001000c004f181
private theorem rows44_640 : rowCheckAll 44 10343 w44_640 gaps640_768 = true := by decide +kernel
private theorem primes44_640 : primeRows (psOf 44 10343 w44_640 gaps640_768) := by decide +kernel
private theorem wk44_640 : Work 44 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target44) rows44_640 primes44_640
private def w44_768 : ℕ := 0x8a0c83c31401441c01831811521463040001811490810003000430cb2041800000460001500001411000860c63432030811473c10d20c00435400c33c00491830870000c10000c91403c00000c10c30c43c01411490c52400001431060c52033030000400c40000c30003811463452410460001410480861410001410c00812c014304624720404310014304510014004000010e4c82c11801c00001831410000c00000c90c10003c64410c00000c30003891680810003c100018c183246286
private theorem rows44_768 : rowCheckAll 44 12791 w44_768 gaps768_896 = true := by decide +kernel
private theorem primes44_768 : primeRows (psOf 44 12791 w44_768 gaps768_896) := by decide +kernel
private theorem wk44_768 : Work 44 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target44) rows44_768 primes44_768
private def w44_896 : ℕ := 0x4c33c81850400833c11800000c82002000c00000c31804840452402001832800001830521401120c31891802433070c00c52074490c918f0002033490001800860863431834034840002000c60000c11ce0c00811440003052c43c02040810001000480c80c00810cf18804318c0005800430830460400000c90001560c60c10400c30000c53c70c51861832460001470453060002c100024600014a00008f0832c62c018a14a0861440830c60002480451810462c90c50ce08a1830830c4000
private theorem rows44_896 : rowCheckAll 44 15259 w44_896 gaps896_1024 = true := by decide +kernel
private theorem primes44_896 : primeRows (psOf 44 15259 w44_896 gaps896_1024) := by decide +kernel
private theorem wk44_896 : Work 44 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target44) rows44_896 primes44_896
private def w44_1024 : ℕ := 0xc00001433903002012800003c33081892c10400001ce2001001061832002410487406cb1c80810003c31c31c018030008620108118008618e7401431c81440c05c40001414810000d21415494c60831851000001882010c73000816800c01853c008a2031441800832c14c30481810430811802003460490000d91082010860840003001400840001000002921c318b28b1800c00c654000018c34f2800000c008314008108914004324010e1831400c52c43481502c41400c61431830000d1
private theorem rows44_1024 : rowCheckAll 44 17599 w44_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes44_1024 : primeRows (psOf 44 17599 w44_1024 gaps1024_1152) := by decide +kernel
private theorem wk44_1024 : Work 44 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target44) rows44_1024 primes44_1024
private def w44_1152 : ℕ := 0x2431400810c03800c40003c10520000482851002c64113c32040460430000450c100028f1410c03060c01891460c01060401440000c01800490000c31400c33104491440000403430c10000c93c00c37110c024314414a3c10cf2860003832c70001060000c02802402c00840000c41810000c80830cc5480c300018144638700010f08324604508100004324e2040002883032860002000400c438424c28000014008624024704f0cf0c60c30c91491412403c60000c6405381000081180083
private theorem rows44_1152 : rowCheckAll 44 20347 w44_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes44_1152 : primeRows (psOf 44 20347 w44_1152 gaps1152_1280) := by decide +kernel
private theorem wk44_1152 : Work 44 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target44) rows44_1152 primes44_1152
private def w44_1280 : ℕ := 0x40b1890491832010003c40002040001800c92c004614004314324820118038100004b0840001051462ca00020040c0004490c92460810cf0c41410c00810001893030810000d22800483480c04411000000810860c10c30c61030001430c47810c32010000c00d70c30c01c50cc0c100008124328f0001801030481470430001810001c00001460433031891051415400461002851440c71403050863001801dd0c50c01c30c008100018c1830c50c304808114708138724600020400014a207
private theorem rows44_1280 : rowCheckAll 44 22739 w44_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes44_1280 : primeRows (psOf 44 22739 w44_1280 gaps1280_1408) := by decide +kernel
private theorem wk44_1280 : Work 44 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target44) rows44_1280 primes44_1280
private def w44_1408 : ℕ := 0x5063c10000811031050c90003c51833030002430004440001411c01000000480c100004e2490832010d70810401001880403030000490c50811830921863c12852861032043c30d90000c52001c30c310514108a1c80810003001413810c01431430461c00454411500401000000c51c00402031800400c60c110514a1000860c04411d200024608c1cb0840521850930001c01ce0810000451030001001800890c58401860c00c50c10002430810d218448100030b3c60001c90c0204105040
private theorem rows44_1408 : rowCheckAll 44 25439 w44_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes44_1408 : primeRows (psOf 44 25439 w44_1408 gaps1408_1536) := by decide +kernel
private theorem wk44_1408 : Work 44 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target44) rows44_1408 primes44_1408
private def w44_1536 : ℕ := 0x78120918030014108128918300004b2451402043060002000860c01084803933001080c30482000810c005211e3113030c044a0d61030001403ca1083433cc0c82000520860860c50430c000008408c0c31001805800000843803c10491460873030c00432461c01051806081c01430840810003c40004871054401000000cc0c63051c80c80c118c0834413c01860462400002c10c00000c50832013037c92410462006810c00811430c004f1840c10000833813480c10c010e152246240
private theorem rows44_1536 : rowCheckAll 44 28087 w44_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes44_1536 : primeRows (psOf 44 28087 w44_1536 gaps1536_1664) := by decide +kernel
private theorem wk44_1536 : Work 44 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target44) rows44_1536 primes44_1536
private def w44_1664 : ℕ := 0x2091801440001841032c37031474431471001815800990000c03005402004830000402cc4410002010c32402402401802010cf1060863c33db0002031951050cb0810c60450c10001470000c10001432150920431800c30c82410c30870003c00434440403831030c80c10c32040460c30431000003d23051440000c41490cc3c32c30d90002400811800001c00c92071212460007836041851410001861080490004c61830901c00ce0c80c03520812012c01000481462c41c00874887400c0
private theorem rows44_1664 : rowCheckAll 44 30707 w44_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes44_1664 : primeRows (psOf 44 30707 w44_1664 gaps1664_1792) := by decide +kernel
private theorem wk44_1664 : Work 44 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target44) rows44_1664 primes44_1664
private def w44_1792 : ℕ := 0x8a0c318814308115b0405401000453060c60c620414a0000c92003030c10002c90460db1c00000450c02c71c31891891440460c10001417c85c00813c00001460921c021304018300044018e0460004405461900480551001491841000002033c42030860d01860d30000480c70c13d24432000400480c10830460c31412431ce0c82002040000c020a0d61082cf1031001402010c10872060490c01402030860832431c90002470c00841d40c618308120c60308614a1030002000c11590c0
private theorem rows44_1792 : rowCheckAll 44 33247 w44_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes44_1792 : primeRows (psOf 44 33247 w44_1792 gaps1792_1920) := by decide +kernel
private theorem wk44_1792 : Work 44 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target44) rows44_1792 primes44_1792
private def w44_1920 : ℕ := 0x1862c00814c604e4411c08010400d32402403812430900000c90831c30c00841402031862c90400c01830000c00000480491080c328018f1002461434803002011880c41060c408304518a0004990400001430c10c94880c32c31401471860c91c004530810c0c82432431c00c914008700018024300020a0c43084431000001030c41801496870430c308f2471c300010510c0001832e20001412c40451c90c63c034e1030c90401410000c620124004614004000020a048043343143140045
private theorem rows44_1920 : rowCheckAll 44 35899 w44_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes44_1920 : primeRows (psOf 44 35899 w44_1920 gaps1920_2048) := by decide +kernel
private theorem wk44_1920 : Work 44 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target44) rows44_1920 primes44_1920
private def w44_2048 : ℕ := 0xc00000c32010003d120004000014714628518508314c1440001400c90810000c41400c10000c01410c00c53032880870407430451805511d524900010b2882c40000c00c60d31030c51032c40870000c01080833d10c80400c40000c01030000c134514104318c0402411833811432003120001c30892c10000c00810813800c90001800810002860810400003060d224c14118c0c008610004b2033814c00003831830001470000457434462474800c404804514314918108c204087040000
private theorem rows44_2048 : rowCheckAll 44 38707 w44_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes44_2048 : primeRows (psOf 44 38707 w44_2048 gaps2048_2176) := by decide +kernel
private theorem wk44_2048 : Work 44 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target44) rows44_2048 primes44_2048
private def w44_2176 : ℕ := 0x3460000c62030c10c514c1440001c81051000863801890832000c604014424140914010c0000841831410450433810841050cc31010310f0001401810480861c50c84892c10c10001812491000866030481410cb2012430481440c51433c60001840001401621c00001490c31c304508120020718630354400010e2430c00810430c03c60c90000c32430450cc0870c30c90481060c92000430c11c07433c304504f0004c01801410401560001060c00453c01880c92010c32891066c00c3286
private theorem rows44_2176 : rowCheckAll 44 41243 w44_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes44_2176 : primeRows (psOf 44 41243 w44_2176 gaps2176_2304) := by decide +kernel
private theorem wk44_2176 : Work 44 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target44) rows44_2176 primes44_2176
private def gaps2304_2430 : List ℕ := decode 64 0x1430421050451c60890c10871410870cc1851c23450c10c62c108a18c08310e18904b0c10cb1060872034050cd0c63c60cb0433832820422531410c20450ca08310204530f0c30480462421050c30c40990c548304e0460831c20421840c8 126
private theorem gapOK2304_2430 : gapScan 44027 46723 gaps2304_2430 = true := by decide +kernel
private def w44_2304 : ℕ := 0x811c90001865091440000c31803c818a04678000018114338100090104504518508358318504030018024a00008938005b0000d918e0830540c118a0c31840430430001411c00000860c00861491c31803871c02090840810830c91832030833c51470000c00c104020c0810002800d318810f0002400c90000400c018918a4c30453cc00014a14a1831472c70000c300004b1882c10c318c24120744a0c81471880c30432c11030001120000c83812461c80c10004440c92060c3144
private theorem rows44_2304 : rowCheckAll 44 44027 w44_2304 gaps2304_2430 = true := by decide +kernel
private theorem primes44_2304 : primeRows (psOf 44 44027 w44_2304 gaps2304_2430) := by decide +kernel
private theorem wk44_2304 : Work 44 44027 46723 :=
  block gapOK2304_2430 (by omega) (targetPrime target44) rows44_2304 primes44_2304
private theorem ans44 : (a 44).Prime ∧ (a 44+4).Prime :=
  answerOne target44 (primeRows_sound cousin44 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk44_0 wk44_128) wk44_256) wk44_384) wk44_512) wk44_640) wk44_768) wk44_896) wk44_1024) wk44_1152) wk44_1280) wk44_1408) wk44_1536) wk44_1664) wk44_1792) wk44_1920) wk44_2048) wk44_2176) wk44_2304)
private theorem target45 : Target 45 44683 44687 2010887 := by decide +kernel
private theorem cousin45 : primeRows [44687] := by decide +kernel
private def w45_0 : ℕ := 0x1421810410412470cb04100020b0c80470001420820000c41811421c14c40000c12440000410c11c43c11041071820411811420003c22422440c11821870473040001870c80c400008e0000c100010714200004704110408b00034104110728708208200008224728d1c10822c20410821810410000c40000410410001070001422813410001c10471811070c10000410821810c11c41420001c40821811c11820001420821420002840001c10003020000410c40001810c1000041000000
private theorem rows45_0 : rowCheckAll 45 3 w45_0 gaps0_128 = true := by decide +kernel
private theorem primes45_0 : primeRows (psOf 45 3 w45_0 gaps0_128) := by decide +kernel
private theorem wk45_0 : Work 45 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target45) rows45_0 primes45_0
private def w45_128 : ℕ := 0x1070470c404108218810404124718228100018118144208230b0000c108200008b0c410424718118124e0000470002c21810000cb18200030408b0c41c41420c40412811481041c44010820c818718b1821040001481810001810c10001c418b08b1c11040000411420c414e4012870411c40820410910003822c22440411872c20001480001510820c40411422c20000472442870c11870000c40c40820470c14810c10000560910c11481880001c11420820820500001070c10cd187000296
private theorem rows45_128 : rowCheckAll 45 1571 w45_128 gaps128_256 = true := by decide +kernel
private theorem primes45_128 : primeRows (psOf 45 1571 w45_128 gaps128_256) := by decide +kernel
private theorem wk45_128 : Work 45 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target45) rows45_128 primes45_128
private def w45_256 : ℕ := 0x2c26021420415410001822870c43c24420002442080003010001420410410821871c41c130400004134108208b0000c40c10000c40471c11c12420820411071870411420001420471810d024e0cb0471c71c41810470003021c108b04124e14b2440c11c70003011420c42812c21070002421821821c700040130108b0c12c21820cb1c430b4421c11870820c11821c11824c410430b1810c41040001c41820000412840001870000c10cd00030b0472420823c20c810d30108214208b082407
private theorem rows45_256 : rowCheckAll 45 3623 w45_256 gaps256_384 = true := by decide +kernel
private theorem primes45_256 : primeRows (psOf 45 3623 w45_256 gaps256_384) := by decide +kernel
private theorem wk45_256 : Work 45 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target45) rows45_256 primes45_256
private def w45_384 : ℕ := 0x2420c810d1822841571074840c81c10820000824420c41040000c10001c400004100018100014210d1c71c414208b1883113821812421073012482811810003c414200018148418108b2817012840000411070410410c10002c204148800004120b1c72441070001c108208e1c70cb3c20472870c404d0cb0c404118704100024d1482871c11810820c40c114218220b30b1c11c40c42420003070470410c41424d60472840000c80000c10c12810000912811c414219600028418204d4c7000
private theorem rows45_384 : rowCheckAll 45 5779 w45_384 gaps384_512 = true := by decide +kernel
private theorem primes45_384 : primeRows (psOf 45 5779 w45_384 gaps384_512) := by decide +kernel
private theorem wk45_384 : Work 45 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target45) rows45_384 primes45_384
private def w45_512 : ℕ := 0x471422810001481810000c15471810003c454708220b00008e0c15420c41870c12842d118804d0001131c110d2c218108b20e0002810410001820411422811c40001820470000c11423021420d30002841c71810cb5080411c104700004d0c418128414b00054718110434140134108b4841c10001815021811420c10500820000412080c438200008200004d0c41421822081c104d1c40001821c408b0002421c11040002813010000cb3042811880000822d70c10d704d1810c1000344148
private theorem rows45_512 : rowCheckAll 45 8123 w45_512 gaps512_640 = true := by decide +kernel
private theorem primes45_512 : primeRows (psOf 45 8123 w45_512 gaps512_640) := by decide +kernel
private theorem wk45_512 : Work 45 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target45) rows45_512 primes45_512
private def w45_640 : ℕ := 0x471c400014b16904154b0821c10d31871c41421c40c42c20002810c11c41c10ce0001134421c43020cd0821811870c81040501421041c40002080c40411481810001070821810000c42420000c410400004d05608b1811882c23c204718848120e1d31810003070001c47842812441420471c43411c40c844b0000414c40c444208200020804144e1c40c11c718714b1420823021811881810474011821915810cb1870000410001c118204100018b3c23010c11510820470003013021043c7
private theorem rows45_640 : rowCheckAll 45 10343 w45_640 gaps640_768 = true := by decide +kernel
private theorem primes45_640 : primeRows (psOf 45 10343 w45_640 gaps640_768) := by decide +kernel
private theorem wk45_640 : Work 45 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target45) rows45_640 primes45_640
private def w45_768 : ℕ := 0x1041871880c10d01420c41811041810410000c40ce28100004d4422c21870470000c10001c40000cb1c42810c118104d1871c10411c40413414421043c80501421810002d10001962481040000c11c114214e0822900cb0820000911812471822480000cd0c10001870000c418104708b1c700018108b0c108200008b0c119144214214e3c41810c81871420c43071871c10001811c40820cb2080000470820001480003410410001870c110d00018b00004124430400018d0001041420410c4
private theorem rows45_768 : rowCheckAll 45 12791 w45_768 gaps768_896 = true := by decide +kernel
private theorem primes45_768 : primeRows (psOf 45 12791 w45_768 gaps768_896) := by decide +kernel
private theorem wk45_768 : Work 45 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target45) rows45_768 primes45_768
private def w45_896 : ℕ := 0xcb1870ce1421811810c40004010c46d34c700008204110404d0c414838e5470000410c104d3011c420e0411040822421043413410cb0c80002561810002870825421812483911820000c13020001421810910820410000c430b3c218d1420001511810470820ce38230114e3020001480821d30410c10000c40002812811420821420001421815021041420410000c10470c40000c40000cd0003440006081820cb1c42873822813010471c400024204d3011073021c704d14e0824c7142000
private theorem rows45_896 : rowCheckAll 45 15259 w45_896 gaps896_1024 = true := by decide +kernel
private theorem primes45_896 : primeRows (psOf 45 15259 w45_896 gaps896_1024) := by decide +kernel
private theorem wk45_896 : Work 45 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target45) rows45_896 primes45_896
private def w45_1024 : ℕ := 0x820000cb04d04148d0d00002441820c43d10410000471c430425105604105618808b2441c10c40001c10821070820412811130410cb11630b14224404148439104d0006c10c40001c41c42421871160470820001c42c230b0c13c23cd3041071c130204124e05c1c454808b1042c21070c42c228410714e0001816072811040c80002c21820c100018b00020e48410404104138208210700014e1c40cd0001422811882812420c43010c12c80c41813042841812c21481c11c7341310000344
private theorem rows45_1024 : rowCheckAll 45 17599 w45_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes45_1024 : primeRows (psOf 45 17599 w45_1024 gaps1024_1152) := by decide +kernel
private theorem wk45_1024 : Work 45 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target45) rows45_1024 primes45_1024
private def w45_1152 : ℕ := 0x7c11420471070cb1480004010470002441813c21070c43010c41c13c10000820c10001481812421c12c21040c11c715124e19000005038e1480000c41871c71870c13070001c11810c10000821812810470410411420da4813c12840005080470001c400035f08208214218200004718b0003c418114220b08b00014e1070cb0000d33013013040cb00028d18114200020b38e0ce0000820cb3c12871c11c70000470d018b3021040822d70823011042471970820000c104718b000284047082
private theorem rows45_1152 : rowCheckAll 45 20347 w45_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes45_1152 : primeRows (psOf 45 20347 w45_1152 gaps1152_1280) := by decide +kernel
private theorem wk45_1152 : Work 45 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target45) rows45_1152 primes45_1152
private def w45_1280 : ℕ := 0x2510ce3410821810002440001820000821812cb1511c74010c40c42810472810001880410002844012420006882c200020e2421873c20470ce0823040c400038214205600041c3d01c120e18204114b0001811d020e0820502420002c25424842811c40002480c108224204130108b0001c40470c10000c13501512c818100031100030100004120e3c41871072440cd10d2c80c40471c104d5421c10410473c428150221704118b0001c11821c118704104708230114210d0001810000cb041
private theorem rows45_1280 : rowCheckAll 45 22739 w45_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes45_1280 : primeRows (psOf 45 22739 w45_1280 gaps1280_1408) := by decide +kernel
private theorem wk45_1280 : Work 45 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target45) rows45_1280 primes45_1280
private def w45_1408 : ℕ := 0xc11040000c82c21c42c80001870c10470001c100030b0002440470c10003013440000411870c86c214224208e1c114b1c718b0003412083c119c1d31421c169a5021811422870c40000c45871420c108e5411c44c71c40000414811421421421602440c414b1911812871070000820c850220e0411c444240784b08b3412811420c80410006041811c41810c41042420001822421c10000c16020001821811821870c10c404719754100024738204d3414880001870820003102d1382307287
private theorem rows45_1408 : rowCheckAll 45 25439 w45_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes45_1408 : primeRows (psOf 45 25439 w45_1408 gaps1408_1536) := by decide +kernel
private theorem wk45_1408 : Work 45 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target45) rows45_1408 primes45_1408
private def w45_1536 : ℕ := 0x1c13820c83411c418210410400004728d08208b3a000014808208b1484012cb0cb3c10820c420810705f0412842440ce2c20471815470000c10821820c80c40820c12d12c21c10c41c10c40003411c40c10415021420000c42c21480413c72471880411823410cb1c70471420411810cb3c70001420002843c130708200014b1070c124720b3cb1811815ce3c20c10c110700004714200024d1c40412810821c41870c11481881810911423021421130000c10cd08b0913010910ce3cb0c4
private theorem rows45_1536 : rowCheckAll 45 28087 w45_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes45_1536 : primeRows (psOf 45 28087 w45_1536 gaps1536_1664) := by decide +kernel
private theorem wk45_1536 : Work 45 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target45) rows45_1536 primes45_1536
private def w45_1664 : ℕ := 0x6071c42440001811c40cb4843014811870c104d14b2810001c42c21821d31c40006021c40c10001821c43011881041042c23cb08b1040c13410001c11420d00c408e34d24230e0000c400008200008b04730445105009d24404110d1870001c144b0910ce14b5840822420cb0410c10501c46080001c424d08e0001820c434d18240124700008e1872c200014834408b10718700018748b3023010000c12530c40001822c20562816410821d00c13041071c10c42841c10471871c10820cd281
private theorem rows45_1664 : rowCheckAll 45 30707 w45_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes45_1664 : primeRows (psOf 45 30707 w45_1664 gaps1664_1792) := by decide +kernel
private theorem wk45_1664 : Work 45 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target45) rows45_1664 primes45_1664
private def w45_1792 : ℕ := 0x1815082870410c80c118b24204d4075810821813070c100004108215a3070003820c10821c100019005018264d1043c13820c114200044e18b0415410470002810c418210d3821420002871071070000410c148124d19a1822c21071070003070c40c110d0c40d31810008c22c82425080c121d1423010d30c408214210d2c814e1420c41c100004d28d08254719a18d48118730e0c40dd10d1c40411c13020c10c41041880001c41420410822441070411045470cb10d1810002d13042d104d
private theorem rows45_1792 : rowCheckAll 45 33247 w45_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes45_1792 : primeRows (psOf 45 33247 w45_1792 gaps1792_1920) := by decide +kernel
private theorem wk45_1792 : Work 45 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target45) rows45_1792 primes45_1792
private def w45_1920 : ℕ := 0x3411812c21071c77103c12870c41c128d1d03042870c10003c20c81c104110418d14810720e24244b0c10001420000ce1811c10822425471420471480470411c11c42c20824972440c80c80002cb30100024230734110708e2873040470823011c704d14b20e0c41c70c408b4420820c40002811480001c43410c41c104700018b0c11c10ce1424010823820c11420001480470003072470001813070c104114b2441424812423419020005421821600471821070000470411482c808208b047
private theorem rows45_1920 : rowCheckAll 45 35899 w45_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes45_1920 : primeRows (psOf 45 35899 w45_1920 gaps1920_2048) := by decide +kernel
private theorem wk45_1920 : Work 45 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target45) rows45_1920 primes45_1920
private def w45_2048 : ℕ := 0xc40001071810001c70cb18200020e04728118214b1c414200020b0c42480003cd1482510003023c11870411421c43411420c40821872c21821420003111c40ce0001881811883c710704d2421480002420413c85410c10821c400014210d0001420410c11481900410c140128d1c10c85c800018104708200055010418708204d0001d00c100004724e04d0002871c70412481c116004108208e08b0c114800061130700040700034d3161040cd14208214b1421c13014810c41c41810ce000
private theorem rows45_2048 : rowCheckAll 45 38707 w45_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes45_2048 : primeRows (psOf 45 38707 w45_2048 gaps2048_2176) := by decide +kernel
private theorem wk45_2048 : Work 45 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target45) rows45_2048 primes45_2048
private def w45_2176 : ℕ := 0x2960001420473501875501c40001070c10470c40c11c11c718124d0500d009a1042c20c40000471c40c12811070470823821421c10d004d0000c43011810823021c154124705c0002d11c41423c414234104704d4016470c80c43821c108b0000c40001072441420000c10820470cb2c230b0411424420c10000c114804124214b0c424440100014b1481c41811422440911821823cb08e1815471882420472810820000c12c215a1072c200010404118715a0c12812081c74883014813021c4
private theorem rows45_2176 : rowCheckAll 45 41243 w45_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes45_2176 : primeRows (psOf 45 41243 w45_2176 gaps2176_2304) := by decide +kernel
private theorem wk45_2176 : Work 45 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target45) rows45_2176 primes45_2176
private def gaps2304_2335 : List ℕ := decode 64 0x80462421050c30c40990c548304e0460831c20421840c8 31
private theorem gapOK2304_2335 : gapScan 44027 44683 gaps2304_2335 = true := by decide +kernel
private def w45_2304 : ℕ := 0xc10000820471042c21071880412c208e2441820c43881423040003da0006087421132422440002c2244608344148
private theorem rows45_2304 : rowCheckAll 45 44027 w45_2304 gaps2304_2335 = true := by decide +kernel
private theorem primes45_2304 : primeRows (psOf 45 44027 w45_2304 gaps2304_2335) := by decide +kernel
private theorem wk45_2304 : Work 45 44027 44683 :=
  block gapOK2304_2335 (by omega) (targetPrime target45) rows45_2304 primes45_2304
private theorem ans45 : (a 45).Prime ∧ (a 45+4).Prime :=
  answerOne target45 (primeRows_sound cousin45 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk45_0 wk45_128) wk45_256) wk45_384) wk45_512) wk45_640) wk45_768) wk45_896) wk45_1024) wk45_1152) wk45_1280) wk45_1408) wk45_1536) wk45_1664) wk45_1792) wk45_1920) wk45_2048) wk45_2176) wk45_2304)
private theorem target46 : Target 46 14887 14891 684923 := by decide +kernel
private theorem cousin46 : primeRows [14891] := by decide +kernel
private def w46_0 : ℕ := 0x5810c00c30c254830204a0001433060c100020b04100004b1850801810c10000c01c10001420480410850450410c11404871450002820c60c31c184b0c00c70440000c41021010000440001010000822410002000cc0891c100008908230315704110a0002003060451c71424801010800c31010001480000c10410000850001843cb0410001401c11422000440001460830c21c11820440001430c80441420410000c01880440000c20001810001c10000c11840000c0181000184000000
private theorem rows46_0 : rowCheckAll 46 3 w46_0 gaps0_128 = true := by decide +kernel
private theorem primes46_0 : primeRows (psOf 46 3 w46_0 gaps0_128) := by decide +kernel
private theorem wk46_0 : Work 46 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target46) rows46_0 primes46_0
private def w46_128 : ℕ := 0x1020830c028e1c21070c21404830c10820004810450441422470000c51450001800c41492060c12c20c50001010001420c80001860c20002411071461013c410a10108c3412060410c80c00c32820c00c81480000c40c400014018100018024104d38614b0000440c31ce0820c21420443c11400890880000410c01021811053010000410000480cc4c518538810a0000411040c22c02410000c214b0831840441881c40000c10830c81c10c10002821801400423160002c0148044241000101
private theorem rows46_128 : rowCheckAll 46 1571 w46_128 gaps128_256 = true := by decide +kernel
private theorem primes46_128 : primeRows (psOf 46 1571 w46_128 gaps128_256) := by decide +kernel
private theorem wk46_128 : Work 46 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target46) rows46_128 primes46_128
private def w46_256 : ℕ := 0x2001040421861850002842001480c22c50001c11850003c100054a1462001833802442421010005002900471c10001431c40000822421021042413c90441810c22003c10001400c77940c21c41821cb3c14050c424a0001821c124318210a2810803800c50004020c004104b1842020000c20c80c228100048020b1804c230f2411480c13860c50420446c64420820c510209a0c10c818018160700010504a0001851c100010400004a2c50002001010c13820481860c10890c50820c80830c2
private theorem rows46_256 : rowCheckAll 46 3623 w46_256 gaps256_384 = true := by decide +kernel
private theorem primes46_256 : primeRows (psOf 46 3623 w46_256 gaps256_384) := by decide +kernel
private theorem wk46_256 : Work 46 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target46) rows46_256 primes46_256
private def w46_384 : ℕ := 0x1852452421881802420c02c00c41421160001054cd1431450000c80000c50000c20000410000c00c21041010c534e04138524308b08308304d0850471010003061c100004128821414234a1821820000801c40860c20c50001811812440000821cb1402410440001811455480c00411850891021040c91c21040831422840001850452450865d86040c02c514504128a2000d40451806c10000832034850c80c01460891070003c50000440d30820002080820410c51c1000140082246041000
private theorem rows46_384 : rowCheckAll 46 5779 w46_384 gaps384_512 = true := by decide +kernel
private theorem primes46_384 : primeRows (psOf 46 5779 w46_384 gaps384_512) := by decide +kernel
private theorem wk46_384 : Work 46 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target46) rows46_384 primes46_384
private def w46_512 : ℕ := 0x1c40c014e0000820c70001011840410003411c70c01420000d014268510208e3001cb04a2cf1450004832031cd3c40c61c10c10000c10c20001c10890421430880002023c500014808310104d38500018c0c51c41401051042032410004880451821423820005063452150c00830897811401480000d04802411c11086c01840004491450412450003080000821802032400c804a2400c700010e0c51810000c21805410004832810001422051461480001080c204a2c214008c1880000c229f
private theorem rows46_512 : rowCheckAll 46 8123 w46_512 gaps512_640 = true := by decide +kernel
private theorem primes46_512 : primeRows (psOf 46 8123 w46_512 gaps512_640) := by decide +kernel
private theorem wk46_512 : Work 46 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target46) rows46_512 primes46_512
private def w46_640 : ℕ := 0x1021dc0000c20c53414c178314e08028e1160cb1cb11008800030410b04e2030c40002051812411c43c414f0410c30412420821450c30c10001010c30c32c210700008504e0c40000481480000820410000801830480410801810c01020cd4cb0c61811c10000c20001820881880831852001081460471801810001c11c10c51431810004852c31020da1822421041433c60c81cd1400410d02006c21461c70c50c02080000d60002c31435440002450c25840833c41010410000e0089301107
private theorem rows46_640 : rowCheckAll 46 10343 w46_640 gaps640_768 = true := by decide +kernel
private theorem primes46_640 : primeRows (psOf 46 10343 w46_640 gaps640_768) := by decide +kernel
private theorem wk46_640 : Work 46 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target46) rows46_640 primes46_640
private def gaps768_880 : List ℕ := decode 64 0x831020c12c10810831021842c32470c218418810204204528504534224c1091410c52832012060450451c60890421c314108d08718b18318328320708124608a2010c20420451812452411410c2241081093182 112
private theorem gapOK768_880 : gapScan 12791 14887 gaps768_880 = true := by decide +kernel
private def w46_768 : ℕ := 0x820c14830880c50000c20002050001070410c00cd2842c00410854480860c31851422880c80825004c10000880003851400c10000c20c00881840820832820c10001891880c03892810000c508200024b0000c110538630124d00020b0c05430440001423cb14b0c014918208b1901c118d08914324b2c30c100008604b3820c32410000c01c100011300004110100010810110a00018500004518120200024b0000c82c00c33c4
private theorem rows46_768 : rowCheckAll 46 12791 w46_768 gaps768_880 = true := by decide +kernel
private theorem primes46_768 : primeRows (psOf 46 12791 w46_768 gaps768_880) := by decide +kernel
private theorem wk46_768 : Work 46 12791 14887 :=
  block gapOK768_880 (by omega) (targetPrime target46) rows46_768 primes46_768
private theorem ans46 : (a 46).Prime ∧ (a 46+4).Prime :=
  answerOne target46 (primeRows_sound cousin46 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk46_0 wk46_128) wk46_256) wk46_384) wk46_512) wk46_640) wk46_768)
private theorem target47 : Target 47 58963 58967 2771383 := by decide +kernel
private theorem cousin47 : primeRows [58967] := by decide +kernel
private def w47_0 : ℕ := 0xc40460811101011c10c20000811c90c20001c41820000520852830820880001800c70001822801010821c30c10ca1800c40410000872830c31010821c33440850000c21031450002870000850000410c50003001030c31840000c01040c01842420440000810870c41421451803c40c90c70850000c20000c40ca00008e0002471c104a00008a0411421800c20000460400c41420410440000811440850410c40001810432410000c20000410000410000c40470000c0041000181000000
private theorem rows47_0 : rowCheckAll 47 3 w47_0 gaps0_128 = true := by decide +kernel
private theorem primes47_0 : primeRows (psOf 47 3 w47_0 gaps0_128) := by decide +kernel
private theorem wk47_0 : Work 47 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target47) rows47_0 primes47_0
private def w47_128 : ℕ := 0x2400cc1061c91030c41420c720425120500004704640118818400004f20b0006030470403841450823880000820002422470000430c40000c52872861810412441010871c12803c20c11001c61c00ca0c31810004010440000c018500014438208b2860c70003c21001031c73020822020c10c40401810002c20c33841ca09018b00018e0003092861861c130214800018414e0820c33820000c40c80811070c70c31010000881c60c20c72450001861870492433c40001000412020820000c2
private theorem rows47_128 : rowCheckAll 47 1571 w47_128 gaps128_256 = true := by decide +kernel
private theorem primes47_128 : primeRows (psOf 47 1571 w47_128 gaps128_256) := by decide +kernel
private theorem wk47_128 : Work 47 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target47) rows47_128 primes47_128
private def w47_256 : ℕ := 0x1001450871030c20000cb28018104018200028418400004100030808470020120418204d0850003c418b3012410003041cd0000c20810431c41c73c41510c81410400c400020a2990c004a14530704618514d1c72c80002011010c10c12080c42460c034100018110c04a0c01842810000870c404118100008a1012801830433410880822462801871422013021820464c30c72484412401040850001c008200009011000030100004a10100020108e18224a18638a34108114b04d0c704c1c4
private theorem rows47_256 : rowCheckAll 47 3623 w47_256 gaps256_384 = true := by decide +kernel
private theorem primes47_256 : primeRows (psOf 47 3623 w47_256 gaps256_384) := by decide +kernel
private theorem wk47_256 : Work 47 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target47) rows47_256 primes47_256
private def w47_384 : ℕ := 0x10110a2c10821030462950492871822420002800c10431420000820000850000c200008500010618a1881040852400410c74c38052c12431420d91841820001032020000910842810442871870410001003010c01ca14200030118708500014b3c10c00c20c70001011c108e1060820c12433041810c10c42482431811010000880d20ca3071893910c93821820c40532430850c73010c10002100401420c52d62041c004400004a00004724214500010a0411041812810001470c7040041000
private theorem rows47_384 : rowCheckAll 47 5779 w47_384 gaps384_512 = true := by decide +kernel
private theorem primes47_384 : primeRows (psOf 47 5779 w47_384 gaps384_512) := by decide +kernel
private theorem wk47_384 : Work 47 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target47) rows47_384 primes47_384
private def w47_512 : ℕ := 0x1421001010001811420000440c538200020808b1803410000470410821830c40c02071ca0c03020001860c31c118218010714800024a2450003c40c10c11035140002c21420000c430018210d0440001c61c10412072861c12800850002482411821821c400004308a2491440403030410c10c70002080401840c82801c00d60003c31872424450001810000821800870870ce0c41830440001831060c400024d0c01840002800410000c50441870c20001c028a0470410cc0900c7000142442
private theorem rows47_512 : rowCheckAll 47 8123 w47_512 gaps512_640 = true := by decide +kernel
private theorem primes47_512 : primeRows (psOf 47 8123 w47_512 gaps512_640) := by decide +kernel
private theorem wk47_512 : Work 47 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target47) rows47_512 primes47_512
private def w47_640 : ℕ := 0x8720200044418224728408404104028034d2021801c41420001873401c31470850002840c40500820c424c4c71445450411841071805410000850c30c408e2d10000821c31420001862420000853820001811811441420492420c31c008b0c92800c20850002020002024c10c450480b0810841442870c00500005410c80cc2470c40001801031440852021004422831803030c11000411480811c40c31481c00810c200010400044118c1010002051090821c03c2385245000088141085184
private theorem rows47_640 : rowCheckAll 47 10343 w47_640 gaps640_768 = true := by decide +kernel
private theorem primes47_640 : primeRows (psOf 47 10343 w47_640 gaps640_768) := by decide +kernel
private theorem wk47_640 : Work 47 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target47) rows47_640 primes47_640
private def w47_768 : ℕ := 0x1421561441811814450401011811841820002811000cd0000413072802c51010002470000c50000822841033c210410004718728a1500c018b1044810840c72ca24200030100008510908500014208a0c72961812042800440006016412071810c20000c20440002410003100c02802c20440002020c40c31070001041031c114a08a0440c40880530474800c33440c30ca0001811c311604c0440000c70820000c500008504a0002014130940001840001091c130a0000850000cb181109142
private theorem rows47_768 : rowCheckAll 47 12791 w47_768 gaps768_896 = true := by decide +kernel
private theorem primes47_768 : primeRows (psOf 47 12791 w47_768 gaps768_896) := by decide +kernel
private theorem wk47_768 : Work 47 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target47) rows47_768 primes47_768
private def w47_896 : ℕ := 0xce0c03c13013400cb0410000400811034450002040851420870c51410c808200014a2812cd1421450c01c15490441412831421861841c10000c70820001852410ca2451cd2020440001030d00000503031dc10404d0000430c50520c71820002452ca2076c43410c01c30822440001c444804620b04a0002050000853000c72424c10002041480c11471840c50000850841010000820002110000c20000c92071c90c338b0820400881562410001c00c00c70822430c324408224534308e000
private theorem rows47_896 : rowCheckAll 47 15259 w47_896 gaps896_1024 = true := by decide +kernel
private theorem primes47_896 : primeRows (psOf 47 15259 w47_896 gaps896_1024) := by decide +kernel
private theorem wk47_896 : Work 47 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target47) rows47_896 primes47_896
private def w47_1024 : ℕ := 0xc20000430c210d0ce0c20000c11c014104428a0001440810c54811000c41420811890462c10c20001821420443491001c90410c520b1842831c018004008514424800004128a0003910412401480c30c408b00024a30231310304128608b0810c40c52442c208228310d1451980c43822810cf48618118700015a24f1450810850000430870ca0001810000910c70400402012050c70c20001420c118400010a04018320b10014a0c104724014d0c32440c20810820c524f18908118d000052
private theorem rows47_1024 : rowCheckAll 47 17599 w47_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes47_1024 : primeRows (psOf 47 17599 w47_1024 gaps1024_1152) := by decide +kernel
private theorem wk47_1024 : Work 47 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target47) rows47_1024 primes47_1024
private def w47_1152 : ℕ := 0xc50810c83501d21450001c71070001861062020c11871cd0880c43c40000c30410000ca0410880403090871841cf0470c81a60003032df0c20001411c618004110c18100018128110a0002800c45010c310384428704104158a2020000400c70003010000471c40442430c10000ca2420004001c31c70cc0410000c404010a0002450c01421802470002412010c40001872080dd0000c048124a08828424a00018044704c2420823885835011c024710708204a00044a280101000148307480
private theorem rows47_1152 : rowCheckAll 47 20347 w47_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes47_1152 : primeRows (psOf 47 20347 w47_1152 gaps1152_1280) := by decide +kernel
private theorem wk47_1152 : Work 47 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target47) rows47_1152 primes47_1152
private def w47_1280 : ℕ := 0x1002462050822020000ca00044500008150118a0c40c008218018978104325a0003871c40000c90461820000460440000c024250b1041c30cb0471864910000850c41c40001c404d1030c43ca1810c200018124004118b0810820007031842411000850000ca0460cc0c348c04d48700004714718d0000433c71814422c20000410003070002c72415022441060c40401041422831c108218118455534018b28648018214524724500014e2143103851472420c21483011070001880000411c4
private theorem rows47_1280 : rowCheckAll 47 22739 w47_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes47_1280 : primeRows (psOf 47 22739 w47_1280 gaps1280_1408) := by decide +kernel
private theorem wk47_1280 : Work 47 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target47) rows47_1280 primes47_1280
private def w47_1408 : ℕ := 0x2832470001811420c00ce0005c43461ca00004d00008200014b1070d90004802020001470c714a0c23041ca0c130518418210700008814414214a0c01831882d01870911c708a1450002830c01041410c30c71c71870c50000880412c20411801c60821c418628a1822420530001c02ce0c50c90c43414c304a2c72c20823812c418118d00024d2432012470472861cd0001420c10c40001813850000850c11800870822cd3ce18a0820000431d63100881420001001850000411471541cc18b
private theorem rows47_1408 : rowCheckAll 47 25439 w47_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes47_1408 : primeRows (psOf 47 25439 w47_1408 gaps1408_1536) := by decide +kernel
private theorem wk47_1408 : Work 47 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target47) rows47_1408 primes47_1408
private def w47_1536 : ℕ := 0x18108424114418104a0820850000c90ca20a0c50c10000c08860841c01c030524a2441c42591033880c10822c20400810493c52c210a0004d230438118804128628054178f1870c43c410700018a1993025c23c118400050518c3822841060da0c014750204708224344408a5482460c20440000c400028130048938200004d1801090ca0873c718a30104420a14744518200044b1870004832c10c80410911820440435470c03c130c2c11070ce0ce0000c31010c124718218a1c03c3100
private theorem rows47_1536 : rowCheckAll 47 28087 w47_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes47_1536 : primeRows (psOf 47 28087 w47_1536 gaps1536_1664) := by decide +kernel
private theorem wk47_1536 : Work 47 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target47) rows47_1536 primes47_1536
private def w47_1664 : ℕ := 0x14424c7010001810c40403071421c30df0c22410820ca00028f2423812830820000410491010007c108120460d2800400821c01900cc1451420000401920430c13021010ca24100020500030500018628030a0c10cd0490870c18c11c40002cb0c21811c104f10d18c0c72086441070ca0411420002430c008500014218d0470c11cf0470001c31420c20001071c01d628460200034108504010700014a3871c10001870c60410c42801030c919018414b1800c210608420504128410054424a
private theorem rows47_1664 : rowCheckAll 47 30707 w47_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes47_1664 : primeRows (psOf 47 30707 w47_1664 gaps1664_1792) := by decide +kernel
private theorem wk47_1664 : Work 47 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target47) rows47_1664 primes47_1664
private def w47_1792 : ℕ := 0x1810870c01531010550c22872450c33032900c20411010002442411423850001981451421840001863081c10c50c70c01850c118b0002441840d220204400024c18d2604420410ca0001cc04324a0000431040824030410829010505960000c33443c40c31453046080000991071011c718f1c06410460c11c00411c64012401152491c33080001813010c11000811011421564010590c73c10416441031030c12430850ce00014204418418364114404739c18a2831c70c40000c00882c2240
private theorem rows47_1792 : rowCheckAll 47 33247 w47_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes47_1792 : primeRows (psOf 47 33247 w47_1792 gaps1792_1920) := by decide +kernel
private theorem wk47_1792 : Work 47 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target47) rows47_1792 primes47_1792
private def w47_1920 : ℕ := 0x3044001070c42801015080c12482444410d21010883440001834413010ce0441831810841c00d00900c20004420000c009110914b1ca0c01d92480c41475461871800c14881424c604330100004411c0003000c11891840414002011421800823011413103102891091532841411410c200024318400038e4480c730314200020b1451c618110724b2070cf0820440000460410003cd0440001c118704648204905218718224208b0410006c33c218249f1c314b000287084241041181081090
private theorem rows47_1920 : rowCheckAll 47 35899 w47_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes47_1920 : primeRows (psOf 47 35899 w47_1920 gaps1920_2048) := by decide +kernel
private theorem wk47_1920 : Work 47 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target47) rows47_1920 primes47_1920
private def w47_2048 : ℕ := 0xc50000c13470001410402c200005c4440c734330a1811c700008d0473c10002481c31c70002420411860c374414110725110f0812833070412020003c10d020200010914730718b5500411c10c20001063465072800c41012020001851820001010c91c72c21c91073c41c31482802860c20002471800d00000430410c531244200010330e0000410442c20003cb04614b0851425441c90c81843460d00440002432440000c40000c718115314215a2451410840870c00c21c30c7184301000
private theorem rows47_2048 : rowCheckAll 47 38707 w47_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes47_2048 : primeRows (psOf 47 38707 w47_2048 gaps2048_2176) := by decide +kernel
private theorem wk47_2048 : Work 47 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target47) rows47_2048 primes47_2048
private def w47_2176 : ℕ := 0x24200070610310a0812580c20000811c66072c71444042800841951820440414420c014200018118514e0cd10a2814c11001030c20cb0c40003cc20818008104318f1850911810003411031480c04840cc0471803022891811012860811820000440000c31010c50002072c11820813853ca60824028110a0002430471922480911011862020001c45401410c41c70c00c13001c40c60c004a1011884410854060ca00038e18708e1040c70003822962070432494472562422c2388087280181
private theorem rows47_2176 : rowCheckAll 47 41243 w47_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes47_2176 : primeRows (psOf 47 41243 w47_2176 gaps2176_2304) := by decide +kernel
private theorem wk47_2176 : Work 47 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target47) rows47_2176 primes47_2176
private def w47_2304 : ℕ := 0x3110000c12c20001073810850002080810c00411851450002841c30470004011c304c3c30cf2c240320814704730800004024a19300054a30028938474804d1810c218404400004115100004038e1861440c40c318b10d1801072961871030cc6011090c00820000c01013820d21420001c42450c03c40001030850000c19821440d30820402410001c715a10128105c0000ca0001811c03d11cf4c11c11820820cf34428018c0410c804400024a0001811013822801810000c80880400c6214
private theorem rows47_2304 : rowCheckAll 47 44027 w47_2304 gaps2304_2432 = true := by decide +kernel
private theorem primes47_2304 : primeRows (psOf 47 44027 w47_2304 gaps2304_2432) := by decide +kernel
private theorem wk47_2304 : Work 47 44027 46747 :=
  block gapOK2304_2432 (by omega) (targetPrime target47) rows47_2304 primes47_2304
private def w47_2432 : ℕ := 0xc60c41cd1c00441814840004661471012020000842023c21c91c71010002c21c30821800854013050471443400442802ca18029224310608129214208514714b1443082020001dc20729f18b04d0000410001812c10c20411012022843ca1860c024718318704620804104c08424510124100008b2801420c40411ca2410811c98590501032871810811071470443840c448738224114410310415114b28118418318230a1450c500024200030d04d08170a28118310630c3c500024d151000
private theorem rows47_2432 : rowCheckAll 47 46747 w47_2432 gaps2432_2560 = true := by decide +kernel
private theorem primes47_2432 : primeRows (psOf 47 46747 w47_2432 gaps2432_2560) := by decide +kernel
private theorem wk47_2432 : Work 47 46747 49627 :=
  block gapOK2432_2560 (by omega) (targetPrime target47) rows47_2432 primes47_2432
private def w47_2560 : ℕ := 0x3441453c00410c00440c20d618a3c324110734938230304644b08818514a2c21c41062410002870441123c918d1932022840c30cb1473820870c20001881040c408500020a04700018128124a0000c034d1421045c50000c30813881862110c40c40c008224f1003010c20003070840c200018a45400014a18604d3050473c50002450000402470003000c70002c21820820c75440001070c54c100030448125028400018438204f3472801c32812020000440001c309d2841030ca000186043
private theorem rows47_2560 : rowCheckAll 47 49627 w47_2560 gaps2560_2688 = true := by decide +kernel
private theorem primes47_2560 : primeRows (psOf 47 49627 w47_2560 gaps2560_2688) := by decide +kernel
private theorem wk47_2560 : Work 47 49627 52267 :=
  block gapOK2560_2688 (by omega) (targetPrime target47) rows47_2560 primes47_2560
private def w47_2688 : ℕ := 0x1440840c40c01c710f2c21842c20c04810001420841001012521873c20c214a1c30c31120440c31013c014e0000c018208200048e1603005450001422801450001810c205008800004f20124c08238e5c22870c32051071880000c91010000412440cd60515108108114218124010304110c4842ce0000811032e00000461450003431485020840ca1850442c81850002470000880001800821002810007010c708a14a18480d2480440c16010004010002050001891420cd0000c108718624a
private theorem rows47_2688 : rowCheckAll 47 52267 w47_2688 gaps2688_2816 = true := by decide +kernel
private theorem primes47_2688 : primeRows (psOf 47 52267 w47_2688 gaps2688_2816) := by decide +kernel
private theorem wk47_2688 : Work 47 52267 55259 :=
  block gapOK2688_2816 (by omega) (targetPrime target47) rows47_2688 primes47_2688
private def w47_2816 : ℕ := 0x880000c13010c40c02560822420000811480000c40432430d30c30844841811830c418424114714510c0c40000400431810400c11012c25414820000470c114804750e3070841810850491c610114208d0851930000c02452862023c41c01510001800461542410470001c130004610014105b1411812800840910000810820960850000c70c10820c41420c22890c52050000493820400c70005071813ca2c52c11450c20000430471421c00874422021195472c72011061010002021c0104
private theorem rows47_2816 : rowCheckAll 47 55259 w47_2816 gaps2816_2944 = true := by decide +kernel
private theorem primes47_2816 : primeRows (psOf 47 55259 w47_2816 gaps2816_2944) := by decide +kernel
private theorem wk47_2816 : Work 47 55259 57991 :=
  block gapOK2816_2944 (by omega) (targetPrime target47) rows47_2816 primes47_2816
private def gaps2944_2986 : List ℕ := decode 64 0x1494cb1022440c308c1c60c620f0c31020c30c15c70c50421c50490c8183049 42
private theorem gapOK2944_2986 : gapScan 57991 58963 gaps2944_2986 = true := by decide +kernel
private def w47_2944 : ℕ := 0x14b0c218a3c510304a2c20c314410031654118910c0c410c34d18208214530d15108824280200004a3043011c10003883cf1010002460c4182101059000310
private theorem rows47_2944 : rowCheckAll 47 57991 w47_2944 gaps2944_2986 = true := by decide +kernel
private theorem primes47_2944 : primeRows (psOf 47 57991 w47_2944 gaps2944_2986) := by decide +kernel
private theorem wk47_2944 : Work 47 57991 58963 :=
  block gapOK2944_2986 (by omega) (targetPrime target47) rows47_2944 primes47_2944
private theorem ans47 : (a 47).Prime ∧ (a 47+4).Prime :=
  answerOne target47 (primeRows_sound cousin47 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk47_0 wk47_128) wk47_256) wk47_384) wk47_512) wk47_640) wk47_768) wk47_896) wk47_1024) wk47_1152) wk47_1280) wk47_1408) wk47_1536) wk47_1664) wk47_1792) wk47_1920) wk47_2048) wk47_2176) wk47_2304) wk47_2432) wk47_2560) wk47_2688) wk47_2816) wk47_2944)
private theorem target48 : Target 48 13879 13883 666203 := by decide +kernel
private theorem cousin48 : primeRows [13883] := by decide +kernel
private def w48_0 : ℕ := 0x2c21c11887450440820c20000820c130a00008b1820001880471011043010000821840005420c41011011871c42020440c10820000c12c21c41822c80852c51420000c80411870002080001840003c21010000c71011043c10001451810c21c41421010000c42421420c11c10440c10411011c10000470000822470002440000c41420ca0000413410880c40820001c11480c52450822410000c22080c41811450001880c10c200014200004400004d0000821420000c21c4000104000000
private theorem rows48_0 : rowCheckAll 48 3 w48_0 gaps0_128 = true := by decide +kernel
private theorem primes48_0 : primeRows (psOf 48 3 w48_0 gaps0_128) := by decide +kernel
private theorem wk48_0 : Work 48 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target48) rows48_0 primes48_0
private def w48_128 : ℕ := 0x8b04a0c40820411c40c22871040ca10d0001810820850471810000c21880000c20412021480c26c43850000c20001c41130002424480001821c45022811c11871450c208b1420c11c104a14208820508218400014804100030710400018514e3c220520800010404428108204a08b0c51420c51823c20000c10820c72421c71010001810001072813c20c40c818100004d04118138e0c50002410411480820c80411420000411450c10c20ca0001420c80440410c500018a0410470c1000305
private theorem rows48_128 : rowCheckAll 48 1571 w48_128 gaps128_256 = true := by decide +kernel
private theorem primes48_128 : primeRows (psOf 48 1571 w48_128 gaps128_256) := by decide +kernel
private theorem wk48_128 : Work 48 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target48) rows48_128 primes48_128
private def w48_256 : ℕ := 0xc80823850c148700028110424809a2050000c110100024100010434118808e2420410471cd0000c10530472c20000c80c50001420410c81c11450470c41423851453410000411010880c10821870971ca04704714500008218d11310104d0820c11822440000d90852c81c10853410001823011044420001d30881c10411850440c204105919730104d08b5cb0c70821c408215108528708204100024d0410000440c10000c500010a1420000c10882811870410411c40ca10418718a0c2544
private theorem rows48_256 : rowCheckAll 48 3623 w48_256 gaps256_384 = true := by decide +kernel
private theorem primes48_256 : primeRows (psOf 48 3623 w48_256 gaps256_384) := by decide +kernel
private theorem wk48_256 : Work 48 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target48) rows48_256 primes48_256
private def w48_384 : ℕ := 0x3110410c11483442413023c11040882050004010c10826c500028100014500010a0000c200020204a0c40c830110d1480c71c40821481040c71423c40470000470820001821c12441821480c128d0000c73110c25c51820003820c55020000c104a04d2812020000440c41c43c50411c10c41042810c40c518110a0c51840003880440c208b1851820cb0880c70cb0cd0c41010c80c72080000c10c218508520e0d710d1510000c20000410c114200008e30b0410c20c5000182181347244000
private theorem rows48_384 : rowCheckAll 48 5779 w48_384 gaps384_512 = true := by decide +kernel
private theorem primes48_384 : primeRows (psOf 48 5779 w48_384 gaps384_512) := by decide +kernel
private theorem wk48_384 : Work 48 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target48) rows48_384 primes48_384
private def w48_512 : ℕ := 0x1820441040000472020000d00850c10001480410442410001ca10408504118118218704a24b2410001c708b1820cb0c41c13c20000881c10001482c21010440d00001483080002871421420822080000c81ca1c418a0c41ca0cd2c50002050c80911012410000411870c80441c71811c11451420001871cd0881424881c106800008e3ca1822c500020500021118e2cb0c218134d1871820002442412050001871810470005024040000410d40970ca0001011010443020440c10c70000410c1
private theorem rows48_512 : rowCheckAll 48 8123 w48_512 gaps512_640 = true := by decide +kernel
private theorem primes48_512 : primeRows (psOf 48 8123 w48_512 gaps512_640) := by decide +kernel
private theorem wk48_512 : Work 48 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target48) rows48_512 primes48_512
private def w48_640 : ℕ := 0x1c42410001c10562480413c14041850c21421450972450c50000410c204d0823c100024410104708b1010820c81480c50c41c11842500c200030d0823040c830500048d3822410001812c200008530400014e1423c12810880472440cd0ce3c84040c514500008b0001841043444c10470824c420508b2871850000821070440410410000620820c214204408509110d2411843010ca0820c50c41881880c81c12842480000c70003070820c20003820e02c20c50411810c5000085181082101
private theorem rows48_640 : rowCheckAll 48 10343 w48_640 gaps640_768 = true := by decide +kernel
private theorem primes48_640 : primeRows (psOf 48 10343 w48_640 gaps640_768) := by decide +kernel
private theorem wk48_640 : Work 48 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target48) rows48_640 primes48_640
private def gaps768_825 : List ℕ := decode 64 0x51c60890421c314108d08718b18318328320708124608a2010c20420451812452411410c2241081093182 57
private theorem gapOK768_825 : gapScan 12791 13879 gaps768_825 = true := by decide +kernel
private def w48_768 : ℕ := 0xc13441c124d10400004420b1427040000411424c724a10118418268508808860504710118104400018d0c82900415020000440440000c200014208e0000c80d42c20001130003c10822810001820001c13c8608347
private theorem rows48_768 : rowCheckAll 48 12791 w48_768 gaps768_825 = true := by decide +kernel
private theorem primes48_768 : primeRows (psOf 48 12791 w48_768 gaps768_825) := by decide +kernel
private theorem wk48_768 : Work 48 12791 13879 :=
  block gapOK768_825 (by omega) (targetPrime target48) rows48_768 primes48_768
private theorem ans48 : (a 48).Prime ∧ (a 48+4).Prime :=
  answerOne target48 (primeRows_sound cousin48 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk48_0 wk48_128) wk48_256) wk48_384) wk48_512) wk48_640) wk48_768)
private theorem target49 : Target 49 26947 26951 1320427 := by decide +kernel
private theorem cousin49 : primeRows [26951] := by decide +kernel
private def w49_0 : ℕ := 0x14308104f0cf0420c20c20000c31831850000cf1c20002c42852410480450000ca1890001430c31461c22c13030c81c61831850001840811c30c20420810830830001c224d0420000c60000830000c50c20000ca24118c10b0003cc1050810830420450002831442c41432422411461890430c30000c300008f2460000c50000450831050003811821020810450000432430831460c21c20003011441430421c20002830431820001890000c30000830001831c20000810c6000102000000
private theorem rows49_0 : rowCheckAll 49 3 w49_0 gaps0_128 = true := by decide +kernel
private theorem primes49_0 : primeRows (psOf 49 3 w49_0 gaps0_128) := by decide +kernel
private theorem wk49_0 : Work 49 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target49) rows49_0 primes49_0
private def w49_128 : ℕ := 0x2012100c31840c134508930a1840c51c20000c61860861820c200014108300014418218a2040830453030000c20000424860000c10830000420482860c52851853060c91c224104804204330d0840c308a0830001431020003cc0890000c14022d23c124900014c0c10840832850831020830c63030c300010808a1410c20c31830000890000430430ca1430c23c90000453031461411c80000c11823012481051830c30000c208a08918204500004c0c10c12040450000d60c90890450000c3
private theorem rows49_128 : rowCheckAll 49 1571 w49_128 gaps128_256 = true := by decide +kernel
private theorem primes49_128 : primeRows (psOf 49 1571 w49_128 gaps128_256) := by decide +kernel
private theorem wk49_128 : Work 49 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target49) rows49_128 primes49_128
private def w49_256 : ℕ := 0x431020c320a0c20000420c10423041020000831c20000d400020308118a0432042821852880001092850c51cb0001842420003c504908404218604c0c50421411860c60000c10c22411050451050430c33010c210200008a0830c104524b3c30c604c0c30001c92d00c308a1050c80001440430860420000c10450811843c42850c52820840c304c0422442430c228318410224f4410840cf0890000cc1850002430c30001c80000450420001c30c83c31460c90c10420c30451891c6186543
private theorem rows49_256 : rowCheckAll 49 3623 w49_256 gaps256_384 = true := by decide +kernel
private theorem primes49_256 : primeRows (psOf 49 3623 w49_256 gaps256_384) := by decide +kernel
private theorem wk49_256 : Work 49 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target49) rows49_256 primes49_256
private def w49_384 : ℕ := 0x3c50c90ca0c238108108d0c91052851430000c918504304b0000c30002480003860000c20001c32850c21860450c60d110b1440c21c33060c31c228510200014434500005a2830c30d15090c504800014104208a0831020001c204b1850002910431416053860001050c20420811830903430491c80cf0840c208108618200004b50a3812431063830433060833c370b3811431c91c61830000811410c50424c60490d310b0000c30002093c80450000890db0c20812cf000144242081089000
private theorem rows49_384 : rowCheckAll 49 5779 w49_384 gaps384_512 = true := by decide +kernel
private theorem primes49_384 : primeRows (psOf 49 5779 w49_384 gaps384_512) := by decide +kernel
private theorem wk49_384 : Work 49 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target49) rows49_384 primes49_384
private def w49_512 : ℕ := 0xc81411020000424d10004854466830000c314f14d0450003030cc3c21c35c60841863c52012c600008a0c904238310c0c50c30001854880002430491440812030001860830001052410420421020001893c305110628330b2101cb00054b1061c51c214600018944d0c618a2411412821841020001823015030c314438a3140001c310204224600010b00018914a04310c1891c81412c90002520812460001841840c20001062030001050891860420000901cb0420c224324d5030000c6143
private theorem rows49_512 : rowCheckAll 49 8123 w49_512 gaps512_640 = true := by decide +kernel
private theorem primes49_512 : primeRows (psOf 49 8123 w49_512 gaps512_640) := by decide +kernel
private theorem wk49_512 : Work 49 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target49) rows49_512 primes49_512
private def w49_640 : ℕ := 0x2101830002491820831c23c40833c310615214f40f08604200030328624114410500004510b04228204510628514a0480c228218504330800010218610f0421860000c50c924200014d10b0001850c500030630a04c2430c11830c32c10483c414a0860c30005090000831cb1431830832461442010481c30c80000c205128604c0c60002411891890450832011c51c318928318908a3c204b0c34c810608308124624200004500014104c14600010b08a04244114c1c22460000c21c318b2c9
private theorem rows49_640 : rowCheckAll 49 10343 w49_640 gaps640_768 = true := by decide +kernel
private theorem primes49_640 : primeRows (psOf 49 10343 w49_640 gaps640_768) := by decide +kernel
private theorem wk49_640 : Work 49 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target49) rows49_640 primes49_640
private def w49_768 : ℕ := 0x4b1840841442430892c10c521620148800038308408300005118b0811051c80002c90000830002091c21060c31081440830c21430c314a1461081440c90c20c30450000830001055493cb0000c61c310b1981c23c34c63420002521430c31830c600014f2420000860000c50cc1a22850c80004430432432420001825c10c52462c40831820c62490cf70c0c90c21831860003430840cc0431050002410c30001430000c20860001c30892c900024b0002412430890002420000481091c30c3
private theorem rows49_768 : rowCheckAll 49 12791 w49_768 gaps768_896 = true := by decide +kernel
private theorem primes49_768 : primeRows (psOf 49 12791 w49_768 gaps768_896) := by decide +kernel
private theorem wk49_768 : Work 49 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target49) rows49_768 primes49_768
private def w49_896 : ℕ := 0x3052831830481060480c500018a24104328200030a04224618308308d4c82090000c30830c610814668124908448b6060c11433010cf0c200009f0890000c50493813c30c21023060000841a10000421060c20c92c60001442090432420420002850ca1411831c50c91410921460000c214c3011850c200060c0001021c330804224f00019004b2831440d40c20001c23840450000c30006d200018900004c38a04348418204514118528308300034918604818320a0c91843423c53013c8000
private theorem rows49_896 : rowCheckAll 49 15259 w49_896 gaps896_1024 = true := by decide +kernel
private theorem primes49_896 : primeRows (psOf 49 15259 w49_896 gaps896_1024) := by decide +kernel
private theorem wk49_896 : Work 49 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target49) rows49_896 primes49_896
private def w49_1024 : ℕ := 0x24b0001411022092031020001850c91c30480cf0000c308a54220f14408434204c2411831c30480000453cc1c218418438a18311a1082010c30493011c60831061050000891c500018304814a34204c18408300020104504224a0831c604b1c308304554d0c50c90cc1831c825608604204208d1c30421020002820c60c82c134b00008a0434820000c300004b1cb2462430430c50c50420001c234234200004b4061440832833031850cf1830c31840c104508115214f2893011441850000c9
private theorem rows49_1024 : rowCheckAll 49 17599 w49_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes49_1024 : primeRows (psOf 49 17599 w49_1024 gaps1024_1152) := by decide +kernel
private theorem wk49_1024 : Work 49 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target49) rows49_1024 primes49_1024
private def w49_1152 : ℕ := 0x18520a6023833013060003c85850002831cf1c514160618530c0c604500018634500034230518634324919f0840811821050c20001062440420000812411c604214130600019a2850450002c118908a14d1cc24b10520324818b1830001c310b0000420001850511c548f50300004b0830001c90840890810860001c54410c50004820c10c51c61d70001021060830001410c50cf0001410424c50c21c23420001410610d30c50c50c60c30c93031863cb08f203000144241083000243189184
private theorem rows49_1152 : rowCheckAll 49 20347 w49_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes49_1152 : primeRows (psOf 49 20347 w49_1152 gaps1152_1280) := by decide +kernel
private theorem wk49_1152 : Work 49 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target49) rows49_1152 primes49_1152
private def w49_1280 : ℕ := 0x4904c1020c208300034b0000c90000cf14408d1431061020ca2040832c40420000c308300010c24a0c50004841020003060450cc04230f1830421063050004c51840480004020c93431cf0863c33420005032014883050c30450000cc0c50830840c500018614130f0cf1860c92030000420c110200024325b30a0890c60001850002c900004c24218308f04c7020c31821461410420c21561412013c13450c608a14324234c1830000c50cc10c1053841431861821d10450003c20000420cf
private theorem rows49_1280 : rowCheckAll 49 22739 w49_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes49_1280 : primeRows (psOf 49 22739 w49_1280 gaps1280_1408) := by decide +kernel
private theorem wk49_1280 : Work 49 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target49) rows49_1280 primes49_1280
private def gaps1408_1477 : List ℕ := decode 64 0x51830c418e1870830c304914934f14708408310609204318614334204211404c0810831091471470810cb18318124504e342102 69
private theorem gapOK1408_1477 : gapScan 25439 26947 gaps1408_1477 = true := by decide +kernel
private def w49_1408 : ℕ := 0x1050830c304204308a0c31083434491460c93c200004914f2881c31440c21c34081411820c218a0c10c520c00014108418910b0c20431850000cc18a2c90003810c50000c20c514430c0c20c920c2410860000c60d40c51c20c60000cf0450007c51413c30c1248
private theorem rows49_1408 : rowCheckAll 49 25439 w49_1408 gaps1408_1477 = true := by decide +kernel
private theorem primes49_1408 : primeRows (psOf 49 25439 w49_1408 gaps1408_1477) := by decide +kernel
private theorem wk49_1408 : Work 49 25439 26947 :=
  block gapOK1408_1477 (by omega) (targetPrime target49) rows49_1408 primes49_1408
private theorem ans49 : (a 49).Prime ∧ (a 49+4).Prime :=
  answerOne target49 (primeRows_sound cousin49 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk49_0 wk49_128) wk49_256) wk49_384) wk49_512) wk49_640) wk49_768) wk49_896) wk49_1024) wk49_1152) wk49_1280) wk49_1408)
private theorem target50 : Target 50 77587 77591 3879527 := by decide +kernel
private theorem cousin50 : primeRows [77591] := by decide +kernel
private def w50_0 : ℕ := 0x2000441870420c53421430000c53c20800000830420002021401820c02450000c41400000c51823c00800c41400c20440830420003c50441450c01402c21c50830000c00c20c90001400000800001822400001820820440c20004480c00880c20c50420001040c51841821430c20c02840c50830001400002451c50000c20000420421430000440c20802440800003021840801c80c22000000822842400c01830001820820c00002400003420000c20000831400000820c0000083000000
private theorem rows50_0 : rowCheckAll 50 3 w50_0 gaps0_128 = true := by decide +kernel
private theorem primes50_0 : primeRows (psOf 50 3 w50_0 gaps0_128) := by decide +kernel
private theorem wk50_0 : Work 50 3 1571 :=
  block gapOK0_128 (by omega) (targetPrime target50) rows50_0 primes50_0
private def w50_128 : ℕ := 0x852440820c40472002482142020c54820000c010428210510e0000442000000c41833c420530304208300008000004e1820000c20830000802853071400481820ce0471c50820802880821452052c23070c20003000420000c20480000441490800472c30002001881c70831831400c00831420c50830004022052450420c22430003c20000820c51ca2c30c21080000c51830422022000000442430853892480440420001430c50801080830002021820850c41080000c23831830800000c5
private theorem rows50_128 : rowCheckAll 50 1571 w50_128 gaps128_256 = true := by decide +kernel
private theorem primes50_128 : primeRows (psOf 50 1571 w50_128 gaps128_256) := by decide +kernel
private theorem wk50_128 : Work 50 1571 3623 :=
  block gapOK128_256 (by omega) (targetPrime target50) rows50_128 primes50_128
private def w50_256 : ℕ := 0x822822022020420000c208214010a0c90001831c50000830005c00852052440852c92002400001820c02001830000820c00001403050c50421880851820c50c22483cc0001041400c728808c1430c50480822430480000820832840c210518818204410500018d0881c51820831080000c54453802090000c20c91451840853030cc0c91040c228414c0448002002c20471431c51842c20c50c000024a0c20000470c20003cc0001430c50000533021080802c20c708008210518c08204d108
private theorem rows50_256 : rowCheckAll 50 3623 w50_256 gaps256_384 = true := by decide +kernel
private theorem primes50_256 : primeRows (psOf 50 3623 w50_256 gaps256_384) := by decide +kernel
private theorem wk50_256 : Work 50 3623 5779 :=
  block gapOK256_384 (by omega) (targetPrime target50) rows50_256 primes50_256
private def w50_384 : ℕ := 0x8c0c90ca1c21422451843070c21881890001480800440830000c20000cc0000830001430000851832431050c508220908008504e2052c208c08f0c50830001423c00000ce1040802402852c305d0001820830c40c50420000803421400000420441422431520001c830828208220c24510d4822402c81823000c74850c20002090c208230704d0420c20510801c80800440c00c50822490002d12c80831834821820440cc0002880000420c57430000c91083000532880000820802c2140000
private theorem rows50_384 : rowCheckAll 50 5779 w50_384 gaps384_512 = true := by decide +kernel
private theorem primes50_384 : primeRows (psOf 50 5779 w50_384 gaps384_512) := by decide +kernel
private theorem wk50_384 : Work 50 5779 8123 :=
  block gapOK384_512 (by omega) (targetPrime target50) rows50_384 primes50_384
private def w50_512 : ℕ := 0x18324a3140002821910000c02000c20001c51433021c20002430420800444431840471830c21820000c40c40c02000c208014000008c0480004021451873051c500010514000008f2480c51402000003c22452820c42c83000c50c50002405050c53022850002c80c22440821870442880c218300008014e1c22850c728d2c30002051831820c50000830000c01451480c26032402022430001453c45c000018818d2c300030204200020008c0820c20000821051431083c70c22c30001820c5
private theorem rows50_512 : rowCheckAll 50 8123 w50_512 gaps512_640 = true := by decide +kernel
private theorem primes50_512 : primeRows (psOf 50 8123 w50_512 gaps512_640) := by decide +kernel
private theorem wk50_512 : Work 50 8123 10343 :=
  block gapOK512_640 (by omega) (targetPrime target50) rows50_512 primes50_512
private def w50_640 : ℕ := 0xc208300004d0c21050c024418220504704250324a10508c0001432051480850420002452431c830008f08218310a0c02c920f2c33070920000c24852841432430001820820c90003c22820001430420002870441190c01c70c24420c704210d0910424c50000c90002433893c854218e0821420821050c71d40001431491422842480000880c51871833030c73032841cd0530c51422404c50852a00c41c50ca24524500008300004d2c81400005420880480c50422400ce000042305240200
private theorem rows50_640 : rowCheckAll 50 10343 w50_640 gaps640_768 = true := by decide +kernel
private theorem primes50_640 : primeRows (psOf 50 10343 w50_640 gaps640_768) := by decide +kernel
private theorem wk50_640 : Work 50 10343 12791 :=
  block gapOK640_768 (by omega) (targetPrime target50) rows50_640 primes50_640
private def w50_768 : ℕ := 0xc03020c20440831402c81880c40441430000800442820002093c31423002430000830002880000cc3c020e1c20c20c218c04208010a19d1821089020823033050420002450004400912000000802050c514020020218d14c0004822401453c40c200004e24500010e0001430882840801c200008049d28a1c20001880440c204d04428550908308c3891823c540e1422820000850c23002483050000c71c200018800024508f00004d24e1c20002000000850c01820000c5000300244182083
private theorem rows50_768 : rowCheckAll 50 12791 w50_768 gaps768_896 = true := by decide +kernel
private theorem primes50_768 : primeRows (psOf 50 12791 w50_768 gaps768_896) := by decide +kernel
private theorem wk50_768 : Work 50 12791 15259 :=
  block gapOK768_896 (by omega) (targetPrime target50) rows50_768 primes50_768
private def w50_896 : ℕ := 0x1493442051c81047403050002c24451041c500020208320c0822003470802000000822522530805c92020c018408004408818218d0c05430000c41430001c20825c20ce2856c024500008240e0001c50881820920420000851520c214c1400001c83c23053853831041880831820003000831821c224500028200030021130c2491400002931431822021c51050000c00c22400000c50001c500010500014508548230714005d18d0830443020002c20c70806c01820c50471c520c142182000
private theorem rows50_896 : rowCheckAll 50 15259 w50_896 gaps896_1024 = true := by decide +kernel
private theorem primes50_896 : primeRows (psOf 50 15259 w50_896 gaps896_1024) := by decide +kernel
private theorem wk50_896 : Work 50 15259 17599 :=
  block gapOK896_1024 (by omega) (targetPrime target50) rows50_896 primes50_896
private def w50_1024 : ℕ := 0xc20000c21825480421c20000c00c20913cc2480002022872432003442441820c22840473c414c0001c20423c02c20821420420cc2451040c20c408228a24004d1050000d12820000421430c40423440883890001820422400c40481820c53050422001482c91830471c52882021400c91c50c40c40c014c0000830850420910cf0001c70c21430001890000804820821482050cc1430e00000800837800003c938e0c51431840850803422481421040c73053472850c90c20820c43800001c7
private theorem rows50_1024 : rowCheckAll 50 17599 w50_1024 gaps1024_1152 = true := by decide +kernel
private theorem primes50_1024 : primeRows (psOf 50 17599 w50_1024 gaps1024_1152) := by decide +kernel
private theorem wk50_1024 : Work 50 17599 20347 :=
  block gapOK1024_1152 (by omega) (targetPrime target50) rows50_1024 primes50_1024
private def w50_1152 : ℕ := 0x14328418204210418c0000c01080001043070c210d04404e0832cc0c00001843020000c90c208008254e2480820852825c96050000440820c20000443c21872001450420003c82483c000018210528a1ca34a1d12005821431820800000440420003020002002490cf0c50c50000804820001420c42c30441c50002000851430000421882450c26000003030c54910000c408020000004444010524314324f0002872c204734508c0cc0c510410a1842432000800000c43851080002453020c5
private theorem rows50_1152 : rowCheckAll 50 20347 w50_1152 gaps1152_1280 = true := by decide +kernel
private theorem primes50_1152 : primeRows (psOf 50 20347 w50_1152 gaps1152_1280) := by decide +kernel
private theorem wk50_1152 : Work 50 20347 22739 :=
  block gapOK1152_1280 (by omega) (targetPrime target50) rows50_1152 primes50_1152
private def w50_1280 : ℕ := 0x1040820423c20800002c90003030000850854420c06821880820440c50c70c00004040c90004871420cf0000c50c500018d2c91831083471c51050440420005491040c20002483030ce0ca0c25033c00001080c40c048e18d1890001880c52450880830000c21887040c204708308000020084214300048724308508024e0000c20000830002481085423800c704e0911891820471054850c22050c41881490c21841053420560c50001831431870800440480c20c00c20830001490003c0200
private theorem rows50_1280 : rowCheckAll 50 22739 w50_1280 gaps1280_1408 = true := by decide +kernel
private theorem primes50_1280 : primeRows (psOf 50 22739 w50_1280 gaps1280_1408) := by decide +kernel
private theorem wk50_1280 : Work 50 22739 25439 :=
  block gapOK1280_1408 (by omega) (targetPrime target50) rows50_1280 primes50_1280
private def w50_1408 : ℕ := 0x440c200018e0482845420000885440ce0002c30002820000802c33030000850c00000d15515420c02841173451820c43020c00003020560830472c23c404210a0832881433850830000c50c51830441960c008304418900038318e1820831481880c90c50c414030310e08300008510814c0442845033850830c70c01c55473c20c00420000821045052c30c00c20c200004810454c0000ce2850000c004e1823440c51880830c20830003c52821886081830001420830003c84842820c4105
private theorem rows50_1408 : rowCheckAll 50 25439 w50_1408 gaps1408_1536 = true := by decide +kernel
private theorem primes50_1408 : primeRows (psOf 50 25439 w50_1408 gaps1408_1536) := by decide +kernel
private theorem wk50_1408 : Work 50 25439 28087 :=
  block gapOK1408_1536 (by omega) (targetPrime target50) rows50_1408 primes50_1408
private def w50_1536 : ℕ := 0x10830818408518c1053800830002c210a1421830c90002020883111c70882430441421881040851c80c20ce1912842c83021c20832880000440420850c02881880531403851ca1d92496000000c22443510c204830200030320208c0c50821050c524408314328830838520508318d0c23450000c50005481822451400000c52020c73c80823802c20c20c018204d1d72450000c23d10001040c71052431820421823442c31483800c230824518904e0000851050c2440080482308142044
private theorem rows50_1536 : rowCheckAll 50 28087 w50_1536 gaps1536_1664 = true := by decide +kernel
private theorem primes50_1536 : primeRows (psOf 50 28087 w50_1536 gaps1536_1664) := by decide +kernel
private theorem wk50_1536 : Work 50 28087 30707 :=
  block gapOK1536_1664 (by omega) (targetPrime target50) rows50_1536 primes50_1536
private def w50_1664 : ℕ := 0x54268208c0001400830c50424110c41c51080c01c20420000c40802c20441890001821040800000c00c56c52451822d12820820480c55911820000ca5d124438e3831403c21490005420002000003d10470442431499080852000c41820003000c21890c50443544821885031891d12441833050000820445820000800c424014320e3080000c22003000001400c22c92001c50000c50c21420800000c558a0800002c34871820c52020440820831082090d318348210a1401831400c41d60c0
private theorem rows50_1664 : rowCheckAll 50 30707 w50_1664 gaps1664_1792 = true := by decide +kernel
private theorem primes50_1664 : primeRows (psOf 50 30707 w50_1664 gaps1664_1792) := by decide +kernel
private theorem wk50_1664 : Work 50 30707 33247 :=
  block gapOK1664_1792 (by omega) (targetPrime target50) rows50_1664 primes50_1664
private def w50_1792 : ℕ := 0x830851421840c01cd1400cf3800883051402451d12490001c21821c220000025318c28524300008234204210e0c50446120830830003453c504724308f0000c41842452401d41820002450820c50001450c01820440cc1433470803c500060a1490c71845881c50c00002483080c00c51840820c54c40806cd2400560ce28d08538804418300004424504830708508c3420471051431c22053800830c21040853051432400000421403005421081452001420c5085080042000302083149148
private theorem rows50_1792 : rowCheckAll 50 33247 w50_1792 gaps1792_1920 = true := by decide +kernel
private theorem primes50_1792 : primeRows (psOf 50 33247 w50_1792 gaps1792_1920) := by decide +kernel
private theorem wk50_1792 : Work 50 33247 35899 :=
  block gapOK1792_1920 (by omega) (targetPrime target50) rows50_1792 primes50_1792
private def w50_1920 : ℕ := 0x20048524304814814c0802492002004822450830c01430000851ca1881c51082840470440c42402050d80000830002c80800440c91080c41c514c1ca3c224e1830880830806832840c70420002431c800038e0420910c50481420441c50912400c50470820832020470ca2401424484020000443050000831c80851ca3420000482450c204d2821400470c704215b0000881520001431c50002431880c22006c230214820008f0832000002455000c208c0850c000020028714055d1040c2104
private theorem rows50_1920 : rowCheckAll 50 35899 w50_1920 gaps1920_2048 = true := by decide +kernel
private theorem primes50_1920 : primeRows (psOf 50 35899 w50_1920 gaps1920_2048) := by decide +kernel
private theorem wk50_1920 : Work 50 35899 38707 :=
  block gapOK1920_2048 (by omega) (targetPrime target50) rows50_1920 primes50_1920
private def w50_2048 : ℕ := 0x2000000c210e00018718d1c20002430440440c214578a2400000dd14c1820002001c704200008f18334704728a6442430804423c47073c43d70c500018714529400010d0c438920028a44008f3890000820885082023d11c81830001c24890000c020e0420801420c02435423891040c404200024018858200004428214009118300004418e0001c21082430000511452c39c01433033441086880c718208c00010438000018c0000c20c50c51081430833851046d10c22000825030c220c000
private theorem rows50_2048 : rowCheckAll 50 38707 w50_2048 gaps2048_2176 = true := by decide +kernel
private theorem primes50_2048 : primeRows (psOf 50 38707 w50_2048 gaps2048_2176) := by decide +kernel
private theorem wk50_2048 : Work 50 38707 41243 :=
  block gapOK2048_2176 (by omega) (targetPrime target50) rows50_2048 primes50_2048
private def w50_2176 : ℕ := 0x1520002022441433470c51c50000c23443080821421402050884843000480800481483c200030548e0420c53456452430880910420422400000c204e2451480471543c214018c0003891040833850800c21401843c80c43c50d12022d73c50000cf0003110c02000000ca4822450c20483850c02020c20420000ca0481820c00421c804408c0003030c70822c808c1453c05020cf0c548a1430c91080c53c22871080002000443800429800001831834853c50821c71c21822002490c50c40c9
private theorem rows50_2176 : rowCheckAll 50 41243 w50_2176 gaps2176_2304 = true := by decide +kernel
private theorem primes50_2176 : primeRows (psOf 50 41243 w50_2176 gaps2176_2304) := by decide +kernel
private theorem wk50_2176 : Work 50 41243 44027 :=
  block gapOK2176_2304 (by omega) (targetPrime target50) rows50_2176 primes50_2176
private def w50_2304 : ℕ := 0x3020000482880003000c429100058208211c08010804200008c0c50c50002820475020d10c508324420c3ca14c64500070418409e00004234748e38808c2001cd0421086c00001d428200020204221410d0830443cf0c00441403003440880c22c21871454850001844852c93020c20000c23422c22430001040830001c50c20441c21820d91890000c03050c90c21140002000003050850c20822c33052821050823c54481880c50832430001050000ca5420c02020c00002403080c2188105
private theorem rows50_2304 : rowCheckAll 50 44027 w50_2304 gaps2304_2432 = true := by decide +kernel
private theorem primes50_2304 : primeRows (psOf 50 44027 w50_2304 gaps2304_2432) := by decide +kernel
private theorem wk50_2304 : Work 50 44027 46747 :=
  block gapOK2304_2432 (by omega) (targetPrime target50) rows50_2304 primes50_2304
private def w50_2432 : ℕ := 0x24504804e10438314c6c80000801871820c00000911054430c50830800002970c514334a18810e1910c01451040800852022480440822840ca1c71972000c20830c40c03800000c01930422400c00000420003001ca1c51c20db0c20422c23020c70831840c50852480c50d40c23020c22c90001c23c86c31432403c01843080441051402870830c71cd3450851830c21c80850420531482020c01c22480ce1972840c50c23830c00000c90007026c03851430838020441420c00002c2245000
private theorem rows50_2432 : rowCheckAll 50 46747 w50_2432 gaps2432_2560 = true := by decide +kernel
private theorem primes50_2432 : primeRows (psOf 50 46747 w50_2432 gaps2432_2560) := by decide +kernel
private theorem wk50_2432 : Work 50 46747 49627 :=
  block gapOK2432_2560 (by omega) (targetPrime target50) rows50_2432 primes50_2432
private def w50_2560 : ℕ := 0x10828224534218218e0c24852051042021c51d908014e3881053832883020420c01823020001c51081820ce24334e08318825320960a1882870c00003800830dd0c00000882c30003000422850002443022820801820002c20c51080473451405443025424c40851931c20001050c23800001420ce0000c50c71433451892520000c00002051830008471170002d85030480851080000cf3000800004851043002c30000852c324508044268e2451080002850001040c00c51421140000c20a3
private theorem rows50_2560 : rowCheckAll 50 49627 w50_2560 gaps2560_2688 = true := by decide +kernel
private theorem primes50_2560 : primeRows (psOf 50 49627 w50_2560 gaps2560_2688) := by decide +kernel
private theorem wk50_2560 : Work 50 49627 52267 :=
  block gapOK2560_2688 (by omega) (targetPrime target50) rows50_2560 primes50_2560
private def w50_2688 : ℕ := 0x8218208551405704425224330c1ca1880000420853051830880850d41051880820851451880c20421820830000823020c90002c30c90880c20003420c70420001401911821400002020820c454c3c00420c50c51053022430001cd10e0001403423050c01082020820c23c01040441c218204405100028a15728500004728800028415208020220f1821c50c208c0001430000c00000c210514514000010504408528740e3c83801c20c51140001520002820000c40c03420001880c7082745
private theorem rows50_2688 : rowCheckAll 50 52267 w50_2688 gaps2688_2816 = true := by decide +kernel
private theorem primes50_2688 : primeRows (psOf 50 52267 w50_2688 gaps2688_2816) := by decide +kernel
private theorem wk50_2688 : Work 50 52267 55259 :=
  block gapOK2688_2816 (by omega) (targetPrime target50) rows50_2688 primes50_2688
private def w50_2816 : ℕ := 0x34500028e1400c50827431881050001040830002004480440c030a1481890c005c0830821c22842000470830002021ca3001cd2520800800471c200008015b10818314014354e1c51431042051491c214e3c20c20005420830ce1830cc2020cc0000820d30c534204200008024a48524520210a1cd3c43020ca0cf0001820c218214000004d1894821882853c23c50801820004421830c210800010a44024080c0c708328500018216114018740414908008f0420c51040850920002004873c0
private theorem rows50_2816 : rowCheckAll 50 55259 w50_2816 gaps2816_2944 = true := by decide +kernel
private theorem primes50_2816 : primeRows (psOf 50 55259 w50_2816 gaps2816_2944) := by decide +kernel
private theorem wk50_2816 : Work 50 55259 57991 :=
  block gapOK2816_2944 (by omega) (targetPrime target50) rows50_2816 primes50_2816
private def w50_2944 : ℕ := 0x2483020c20c70c00850c43c80880c50831430851434400001401400832845c00822c80820c71400c43832440c54c80000880803001541432440800442871cd2452450000830c73805020c00001820c568808c1450420000c00000824450420421042000c40800003112402481423830c50003850471430d87821420570c00cc0002820800441c51453831883052481d608304808228411c1ca20008024034508508314c04208000018311344848c0002450c43c30000c20531830c50c20002c8
private theorem rows50_2944 : rowCheckAll 50 57991 w50_2944 gaps2944_3072 = true := by decide +kernel
private theorem primes50_2944 : primeRows (psOf 50 57991 w50_2944 gaps2944_3072) := by decide +kernel
private theorem wk50_2944 : Work 50 57991 60919 :=
  block gapOK2944_3072 (by omega) (targetPrime target50) rows50_2944 primes50_2944
private def w50_3072 : ℕ := 0xc50c920524014230508300004200030810404424e11314320054218210a0c010800024d1cd0881820821c20001041490c21c824a3053020c50c22052c32090000852004400c93420c26472406c51cd1882433440c20000d800014210500024318c0ce2000c50560c40c064704414029c3000830002820c50ca38524f2053021821421d41450c21841051080000822c35c00800000c20ce000291000587245a493802c214c0000421453800851c20c208f04408010a189243000083104482000
private theorem rows50_3072 : rowCheckAll 50 60919 w50_3072 gaps3072_3200 = true := by decide +kernel
private theorem primes50_3072 : primeRows (psOf 50 60919 w50_3072 gaps3072_3200) := by decide +kernel
private theorem wk50_3072 : Work 50 60919 63607 :=
  block gapOK3072_3200 (by omega) (targetPrime target50) rows50_3072 primes50_3072
private def w50_3200 : ℕ := 0x30030c00008025c24514f5520001452000830800d80004401400006423886001050c90470c06c76080004080000441422842820830c00006cd28a1821c71420600000831041824020002481450c50001480d42442441080002400001434c50001826420c20512431ca04e0442440804420c46093800880830851821c20000c41421822c21050c25c01403030002c21431881050002821480c018330214004414f3020000c50421481050c90c70c000054204419214e151282000480080042000
private theorem rows50_3200 : rowCheckAll 50 63607 w50_3200 gaps3200_3328 = true := by decide +kernel
private theorem primes50_3200 : primeRows (psOf 50 63607 w50_3200 gaps3200_3328) := by decide +kernel
private theorem wk50_3200 : Work 50 63607 66499 :=
  block gapOK3200_3328 (by omega) (targetPrime target50) rows50_3200 primes50_3200
private def w50_3328 : ℕ := 0x48024e0421c728a18318730004418720204e0830ce14020c0001831430c21401840c500014514304e0800000822430d130518900018214008208004800004210d0800c41c85c518408310814350079e2481080c20c41824420c22431c20002400000c72c30823050851452112850000c01840c20802456000c91492440882430c20821c21081430851400442022430420000c910508314e30814308010538018e0483c21820920002023000002930570c50834dc0880c43451841832e0745088
private theorem rows50_3328 : rowCheckAll 50 66499 w50_3328 gaps3328_3456 = true := by decide +kernel
private theorem primes50_3328 : primeRows (psOf 50 66499 w50_3328 gaps3328_3456) := by decide +kernel
private theorem wk50_3328 : Work 50 66499 69247 :=
  block gapOK3328_3456 (by omega) (targetPrime target50) rows50_3328 primes50_3328
private def w50_3456 : ℕ := 0x6821840c20000442842c30c500010a44f14208218d34214009214930538f0009c81871c22d11843c53024482c900008c1041451400830cc2c30000823800c03c80820c25490003540003443022490d30441040d11c80442431421422020823cc6440c204200010a1480c244c1c20420820831450803800885091880441081050c22000d94433c80c20c23470421c504424e6cc1881041c21c714024008218e0420c21400000850445852003533001430006c22c30001043c30000c90c50000c7
private theorem rows50_3456 : rowCheckAll 50 69247 w50_3456 gaps3456_3584 = true := by decide +kernel
private theorem primes50_3456 : primeRows (psOf 50 69247 w50_3456 gaps3456_3584) := by decide +kernel
private theorem wk50_3456 : Work 50 69247 72139 :=
  block gapOK3456_3584 (by omega) (targetPrime target50) rows50_3456 primes50_3456
private def w50_3584 : ℕ := 0x3070c41834400000920480000440c04020801842440850c90c52ce0470c70425470c200020f28e1931400823023854821ca14c3035430444852c92440530800941400000c00d414204200008c1084421402c32000001881453080483020c22451050831431081430c00ce30a0c20c21c53071841080000c21542003c40833c92821450c00000513c51040480420001821870c20c238000034a0c21050830880801400003030855490003c04021c208000028d0d12c330234e3c00001ca0e3182
private theorem rows50_3584 : rowCheckAll 50 72139 w50_3584 gaps3584_3712 = true := by decide +kernel
private theorem primes50_3584 : primeRows (psOf 50 72139 w50_3584 gaps3584_3712) := by decide +kernel
private theorem wk50_3584 : Work 50 72139 75011 :=
  block gapOK3584_3712 (by omega) (targetPrime target50) rows50_3584 primes50_3584
private def gaps3712_3828 : List ℕ := decode 64 0x1830842430861032460810842030c114130505e1850c71460c60c61033170c414604624608114408a14408318a14610318b0431850420ca0870c204324c60518318114114a0870c80c40863060431851844430432d5051 116
private theorem gapOK3712_3828 : gapScan 75011 77587 gaps3712_3828 = true := by decide +kernel
private def w50_3712 : ℕ := 0x1882054402050852c81141c204718218410d0c90001430c520010508c000440000c041880000c46470806081845420480c00c914014f0823851ca3450c21871055850000a010a1c72820001a04420800c55850440c00803420821882000883070470420001421840c20002402001480c52480c23050000442442450442481434c558500004200028e2451821820c520c3cf0c21c514c28819700018240424f10e104042051000184200200000042
private theorem rows50_3712 : rowCheckAll 50 75011 w50_3712 gaps3712_3828 = true := by decide +kernel
private theorem primes50_3712 : primeRows (psOf 50 75011 w50_3712 gaps3712_3828) := by decide +kernel
private theorem wk50_3712 : Work 50 75011 77587 :=
  block gapOK3712_3828 (by omega) (targetPrime target50) rows50_3712 primes50_3712
private theorem ans50 : (a 50).Prime ∧ (a 50+4).Prime :=
  answerOne target50 (primeRows_sound cousin50 (by simp)) (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin (workJoin wk50_0 wk50_128) wk50_256) wk50_384) wk50_512) wk50_640) wk50_768) wk50_896) wk50_1024) wk50_1152) wk50_1280) wk50_1408) wk50_1536) wk50_1664) wk50_1792) wk50_1920) wk50_2048) wk50_2176) wk50_2304) wk50_2432) wk50_2560) wk50_2688) wk50_2816) wk50_2944) wk50_3072) wk50_3200) wk50_3328) wk50_3456) wk50_3584) wk50_3712)
theorem result : OMA.R_oeis_a210476_R1.H1 := by
  intro n hn hu h7
  interval_cases n
  · exact ans2
  · exact ans3
  · exact ans4
  · exact ans5
  · exact ans6
  · omega
  · exact ans8
  · exact ans9
  · exact ans10
  · exact ans11
  · exact ans12
  · exact ans13
  · exact ans14
  · exact ans15
  · exact ans16
  · exact ans17
  · exact ans18
  · exact ans19
  · exact ans20
  · exact ans21
  · exact ans22
  · exact ans23
  · exact ans24
  · exact ans25
  · exact ans26
  · exact ans27
  · exact ans28
  · exact ans29
  · exact ans30
  · exact ans31
  · exact ans32
  · exact ans33
  · exact ans34
  · exact ans35
  · exact ans36
  · exact ans37
  · exact ans38
  · exact ans39
  · exact ans40
  · exact ans41
  · exact ans42
  · exact ans43
  · exact ans44
  · exact ans45
  · exact ans46
  · exact ans47
  · exact ans48
  · exact ans49
  · exact ans50
end Dec02A210476
theorem OMA.solution : OMA.R_oeis_a210476_R1.H1 := Dec02A210476.result

end
end

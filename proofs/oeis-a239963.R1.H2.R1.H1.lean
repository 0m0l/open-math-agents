import OMAReductions.R_oeis_a239963_R1_H2_R1
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

namespace A239963Certificate

open OMA.S_oeis_a239963

private def extendExp (e d : ℕ) : ℕ := 2*e+d
private def extendMod (a m r d : ℕ) : ℕ := (r*r*a^d)%m

private theorem from_mod_bit {a m e r : ℕ} (h : a^e%m = r) (d : ℕ) :
    a^(extendExp e d)%m = extendMod a m r d := by
  have hr : a^e ≡ r [MOD m] := by
    change a^e%m = r%m
    rw [← h, Nat.mod_mod]
  have he : a^(extendExp e d) = a^e*a^e*a^d := by
    rw [extendExp, two_mul, pow_add, pow_add]
  rw [he]
  exact (hr.mul hr).mul_right _

private def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e => extendMod a m (modPower a m fuel (e/2)) (e%2)

private theorem modPower_spec (a m fuel e : ℕ) (h : e < 2^fuel) :
    modPower a m fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hmod := from_mod_bit (ih _ hhalf).symm (e%2)
    rw [show extendExp (e/2) (e%2) = e by unfold extendExp; omega] at hmod
    exact hmod.symm

private def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem cast_pow_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change a^e % p = (1 : ℕ) % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

private def rootOK (p k : ℕ) : Bool :=
  let a := triangular k
  decide (0 < k ∧ 0 < a ∧ a < p) &&
    (p-1).primeFactorsList.all (fun q => decide (modPower a p 16 ((p-1)/q) ≠ 1))

private def HasRoot (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ triangular k < p ∧ IsPrimitiveRootMod (triangular k) p

private theorem rootOK_sound {p k : ℕ} (hprime : p.Prime) (hp : 3 < p) (hcap : p ≤ 50000)
    (h : rootOK p k = true) : HasRoot p := by
  obtain ⟨hmain, hfactors⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk, hpos, hlt⟩ := of_decide_eq_true hmain
  refine ⟨k, hk, hlt, ?_⟩
  have he : p-1 < 2^16 := by omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · let : Fact p.Prime := ⟨hprime⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro hzero
    have hz : triangular k % p = 0 % p :=
      (ZMod.natCast_eq_natCast_iff (triangular k) 0 p).mp (by simpa using hzero)
    rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hz
    omega
  · intro q hq hdvd
    have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := p-1) (by omega) hq).2 hdvd
    have hsmall : (p-1)/q < 2^16 := (Nat.div_le_self _ _).trans_lt he
    have hnot := of_decide_eq_true (List.all_eq_true.mp hfactors q hmem)
    rw [modPower_spec _ _ _ _ hsmall] at hnot
    exact fun h => hnot ((cast_pow_eq_one_iff (by omega)).1 h)

private def rowOK (p witness : ℕ) : Bool :=
  if witness < 128 then rootOK p witness else
    decide (1 < witness-128 ∧ witness-128 < p ∧ (witness-128) ∣ p)

private theorem rowOK_sound {p witness : ℕ} (h : rowOK p witness = true)
    (hp : p.Prime) (hlo : 3 < p) (hhi : p ≤ 50000) : HasRoot p := by
  unfold rowOK at h
  split at h
  · exact rootOK_sound hp hlo hhi h
  · obtain ⟨hl, hh, hd⟩ := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega

private def scanBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | p, k :: ks => rowOK p k && scanBlock (p+2) ks

private theorem block_index {start i : ℕ} {ks : List ℕ}
    (h : scanBlock start ks = true) (hi : i < ks.length)
    (hp : (start+2*i).Prime) (hlo : 3 < start+2*i) (hhi : start+2*i ≤ 50000) :
    HasRoot (start+2*i) := by
  induction ks generalizing start i with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hp hlo hhi ⊢
      exact rowOK_sound hfirst hp hlo hhi
    | succ i =>
      rw [show start+2*(i+1) = (start+2)+2*i by omega] at hp hlo hhi ⊢
      exact ih hrest (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi) hp hlo hhi

-- A positive index denotes a triangular witness. An entry at least 128
-- instead gives a proper divisor, with 128 added. Each digit handles one odd number.
private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits => bits % 512 :: unpack fuel (bits / 512)

private theorem unpack_length (count bits : ℕ) : (unpack count bits).length = count := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih => simp [unpack, ih]

private def Covered (start stop : ℕ) : Prop :=
  ∀ p : ℕ, start ≤ p → p < stop → p.Prime → HasRoot p

private theorem combine {start mid stop : ℕ} (a : Covered start mid) (b : Covered mid stop) :
    Covered start stop := by
  intro p hlo hhi hp
  exact (lt_or_ge p mid).elim (fun h => a p hlo h hp) (fun h => b p h hhi hp)

private theorem coverBlock {start count bits : ℕ}
    (hstart : 3 < start) (hodd : start % 2 = 1) (hcap : start + 2*count ≤ 50001)
    (h : scanBlock start (unpack count bits) = true) : Covered start (start + 2*count) := by
  intro p hlo hhi hp
  have hoddp := hp.eq_two_or_odd.resolve_left (by omega)
  let i := (p-start)/2
  have eq : start+2*i = p := by dsimp [i]; omega
  have hi : i < (unpack count bits).length := by rw [unpack_length]; omega
  simpa only [eq] using
    (block_index (i := i) h hi (by simpa only [eq] using hp) (by omega) (by omega))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered0 : Covered 3001 3301 :=
  coverBlock (start := 3001) (count := 150) (bits := 0x68342a95068b49a0d0e9141a750a830121d068546a0c04024180c068348a15068754a0d0ab54180d0e8345811060542a0d1a0241a14068343a5d069f0520c0e854181d168342a4d060e0220c049d41a1d0a834babd068543a0d560241a353e835aa15060b0320d0a8b4180d1a834ea1d069342a0d160241a14068301a45068752a0c0e854180d0e8342aad060b45a0d2202418190a8343a3506850220c088741a5c06834fa15060c)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered1 : Covered 3301 3601 :=
  coverBlock (start := 3301) (count := 150) (bits := 0x176834280906a548a0c040241a1d0a83012ad068543a0c040241a2d6a8301215060701a0d0a0241830088346a1d060342a0c1a8b41a153e8305235068701a0d168541aed0e8342a5d060301a0c0402418150a8343809068545a0d2687418115e834ba15068b46a0d0a0241a1c088354a4d06ab42a0c040241a1522834fa2d060501a0d0e8541828148342a1d069101a0c088d41abd0a8301009068501a0c069f418110e83012150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered2 : Covered 3601 3901 :=
  coverBlock (start := 3601) (count := 150) (bits := 0x10e8342a45060b46a0d16054181d0a8343ad506850220d22874180c0c8301a15069745a0d0a0241a1d568301009068b42a0d4a8d41a1406834e809060748a0d0e8541a4c068342a1d06070220d6a0241a350a8345a5d068549a0c0aa54180d0e830121506bd0320d0aaf4180d168343809060a42a0c1a8741a153a834680906040620d268541a1c068342a3506a943a0c048b418150a8302a4d06850220d0e02418152e8302215068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered3 : Covered 3901 4201 :=
  coverBlock (start := 3901) (count := 150) (bits := 0x11a8342a1d06bb5aa0d5ea5418110a8355a2d06854ba0c0402418110e8345a1506a901a0d0a0241818088343a35069742a0c0e8741a15168302245060301a0d7a8541a1c148342809068d43a0d229f418110a8302009068546a0d0e8b41a953a8301215060601a0d0a0241a4c088301009068742a0d1a0241a150e834baa5069d45a0c068541a454a8342aed068b01a0c048741a7d0a8301009068502a0c040241a1c1a8303a1506af)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered4 : Covered 4201 4501 :=
  coverBlock (start := 4201) (count := 150) (bits := 0x116834280906c343a0c120241a2d0a8348aa506850220d0e0241af406830121506064ba0d0a8b41aad268301009068742a0d160241a150e835a80906970320d528541a353a8342809069145a0c0487418150a8349809068555a0c080241a1d7a8301215069d43a0d0a9341a7d768346a2d060542a0d0e0241a14068345a1d060703a0d22854181006834280906874fa0c040241a4d0a8301009068554a0c040241a2c068343a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered5 : Covered 4501 4801 :=
  coverBlock (start := 4501) (count := 150) (bits := 0xc8342809060301a0c068741a450a8346a4d068545a0c04c341a1c188357a15068b43a0d0a06418293a830100d06b542a0d0e9141a14088352a1d068d01a0d568541a7c148342809068746a0c04bb418150a8301009068501a0c040241aa5168343a1506034fa0d0a8741a2d2283012ad060342a0c0a8d41a14088349a5d069143a0c0485418295e8342a75060301a0d0e9341a350a834ba1d068501a0c0402418191a83012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered6 : Covered 4801 5101 :=
  coverBlock (start := 4801) (count := 150) (bits := 0x68342a2d06870220d1a024180d0a8345a9506855ea0c088d41a7c068343a1506c70520d0a8741abd168301009069d42a0c0a0241a1406830124d060543a0c048541a451a834280906070220d0e8b4180d0a8301a1d06850220d16024180c068346a1506870620d0a914180d0e830123506bb42a0d860241a15268343809068b0520d3e8541819568342a5d068d52a0d3aaf41a1d0a830122d068543a0d7a024180d228345a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered7 : Covered 5101 5401 :=
  coverBlock (start := 5101) (count := 150) (bits := 0xc8342809069101a0d0e0241a4d0a8354a1d06854fa0d2e8b41ad4148301215068749a0d0a0241b250e8304a45068d42a0d5e0241a1408834380906c345a0d22854181c0c8342809068b4ba0d260241a1d0a835da75068543a0d1a02418100c8308215069748a0d0a8d4182d528345a1d060642a0d3a0241a158e830227d068701a0c068541a350e834280d069301a0d4ab541a2d0a8343a5d068557a0c048741829268303a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered8 : Covered 5401 5701 :=
  coverBlock (start := 5401) (count := 150) (bits := 0x1528342809060645a0c048d41a1d0a835a809068543a0c08024180c06830121506070320d0aab41a35228301a1d06a942a0d3ec741a151a8345a7506870920d4a854180d0e8342809060c49a0c04c34180d0a8343a7d06854ba0d3a8741a2c088301a1506070620d0aa541a1c068301011069742a0d228b41a14068301009068d0320d0e8541aad6a8342a1d060746a0c04024180d0a83012f5068545a0c04024180d0e8301215068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered9 : Covered 5701 6001 :=
  coverBlock (start := 5701) (count := 150) (bits := 0x10e8342a3506b501a0d3e0241aad0a8343abd068561a0d768741815168349a15068d01a0d0a9141a1c08830127d06bd42a0d2e9341a1408834880906c755a0d0e8541848148342a1d060401a0d1602418110a8302809068501a0c068d41a4d0e8301215060345a0d0a0241a94088343809068b42a0c068741a140883012d506974ea0d928541a1d1a8342a2d060443a0c0802418110a8345a4506855da0d0e0241a74248346a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered10 : Covered 6001 6301 :=
  coverBlock (start := 6001) (count := 150) (bits := 0x68342a1d06930220d7a8b4180d0a830500906850220d160241a350e8301a1506cf48a0d0a974180d1a8343809060442a0c088741a140a8301009068b54a0d2e8541a1d4a8342809069f43a0c04bd41abd0a830122d06850220d0e914180c068345a1506064ea0d0a0241aa53e8348815068742a0c180241a150e83032ed060446a0c0c8541a2d92834280906970220c0e874180d0a8352809068549a0d1a8b41a1c0683012150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered11 : Covered 6301 6601 :=
  coverBlock (start := 6301) (count := 150) (bits := 0x188342a4d068b43a0d3a06418150a8301009068502a0d0ecf41810208301215069f46a0d0aaf418297a834580d068742a0d229741a150e8361b2506ab01a0d1a8541819168342809060b4ea0d2e8741a2d0a8301009068548a0d5ea941a1d768301215060343a0d0a8b41a35568349a95060542a0d0e0241a151a830121d06034ba0c048541818148342809068745a0c0491418110a8346809068501a0d8e0241aec0c8343a150604)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered12 : Covered 6601 6901 :=
  coverBlock (start := 6601) (count := 150) (bits := 0x68342af506d363a0c0e8741a350a830100906850220d260241a1d1a8354a15060a43a0d0a024180c06830124d069142a0d0e8b41a14068346a1d06040320d168541818068342a35068761a0c040241a750a8355a45068545a0d2e02418156a8343a15068b0520d0a874180d26830181106a542a0c040241a15528302a2d060443a0d76854180c06834280906bd48a0d0e9d4180d0a8349a1d068552a0c048d41a451683012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered13 : Covered 6901 7201 :=
  coverBlock (start := 6901) (count := 150) (bits := 0x12e8342809068701a0d16ab418110a8363b0d068546a0c049141a5c0c8343a1506a545a0d0a87418380a8348809068b42a0d1a0241a1408834fabd06a943a0d268541b240c8342a2d060352a0d0e97418110a8345a1d068501a0c049f41a359e8304a15068701a0d0a0241aad0e8357809060542a0c069d41a14088343809069301a0c0885418180e8342a45060401a0d6a8b41a1d0a834ea35068543a0d160241a7c0c830121506c3)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered14 : Covered 7201 7501 :=
  coverBlock (start := 7201) (count := 150) (bits := 0x68342aed06070220d0e034180d0a834fa1d068548a0c040241a74068345a15068755a0d0a0241a450e8346aa5060942a0c049f41a15168343a35060449a0da68541a2d5e8342b2506065aa0d4a9141a1d0a8301809068543a0d528b4180c068348a15060a46a0d0ac74180c068361a1d060642a0d2ea541a1406834ea4d068745a0d1a8541ad50e8342809068b0220c048d418150a834380906854fa0c0887418140e83012150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered15 : Covered 7501 7801 :=
  coverBlock (start := 7501) (count := 150) (bits := 0x1168342809060646a0d569f41a1d0a8349a45068543a0c0406418112e835ea15060763a0d0a8b41aec08830121d060342a0d168d41a140883012ad06870220c0685418410e8342809060345a0d9eaf41a350a8343809068501a0c0a8741a451a834ea15060349a0d0a9741a1c08830122d06c742a0c060541a14088345809060361a0d0e8541834188342a1d060301a0d2602418150a8348809068501a0d920241a2d0e8303215068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered16 : Covered 7801 8101 :=
  coverBlock (start := 7801) (count := 150) (bits := 0x10e834280906100220d760241aa50a8343809068545a0c048741815a68346a15068b0520d0a9d41a1d2e8363a35060442a0c1c0241a156a8349a2d06075ea0d0e8541a5d9e8342a1d068d4fa0c0e9341b250a8301809068546a0d22024180d0e830121506d90320d0aa941a2c06834380906b542a0d1a8741a140a8301009060448a0c048541a1d3a834281d06af43a0d160541a450a835480906850220d0e0241a35928352a15069d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered17 : Covered 8101 8401 :=
  coverBlock (start := 8101) (count := 150) (bits := 0x14a8342a1d060301a0da691418110a8345809068502a0d1abd418110e8348a1506934fa0d0a8d4182d168343ad5060342a0c048741a15268355809060301a0c048541a1d228342809060443a0c048b41a5d0a8352b25068501a0d0e0241810148349a15060701a0d0aab418193a8346aed068742a0c169341a150e8301235068b0220c048541829528342a7d069d01a0d228741b3d0a8357a2d068501a0d2e0241a1c148345a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered18 : Covered 8401 8701 :=
  coverBlock (start := 8401) (count := 150) (bits := 0x68342809060b43a0d26054180d0a834680906850220d0e8b41a4552830121506065aa0d0ad94180c068301295068742a0d9e0241a150e8301009068d45a0d3e854180d2e8342809068b46a0c048741aad0a8348b4d06850220c040241a1d268301a15060a43a0d0a0341b0d5e8345811069d42a0d0e8d41a1522835ea1d06a555a0c04854180d168342b3d06870220c049741a2d0a830100906850220c049341abd1a8343a15069f)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered19 : Covered 8701 9001 :=
  coverBlock (start := 8701) (count := 150) (bits := 0xc8342a4506d945a0d1a8741abd0a8301009068501a0d228d41a1c1a834ba15060343a0d0a0a418299e830122d06a542a0d0ebb41a153a8345a1d060548a0c048541b4d1a8342a4d068702a0c040241a450a835a809068552a0c040241a2c0c8343a15060401a0d0a8741a5c088304a35069342a0d768b41a14088303b0d069f43a0d168541845268342809068d01a0d0e02418150a830121d068545a0c0497418113e83032150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered20 : Covered 9001 9301 :=
  coverBlock (start := 9001) (count := 150) (bits := 0x1228342809068752a0c0402418150a8364a3506855da0d5e0241a4d168343a15060c0920d0a8741a2c06834b811068d42a0d7a0241a14068301245069d43a0c04854180d86834280906b56ca0d0e024180d0a830121d068554a0d1a024180d2e8301215068745a0d0a8d418110e8301a4d068b42a0c04bd41a153e8343a7506ab57a0c048541a34068342a2d060669a0c040241a1d0a8345809068543a0d3ac74180c0883012150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered21 : Covered 9301 9601 :=
  coverBlock (start := 9301) (count := 150) (bits := 0x13a8342ad506ab01a0d0e8b41af50a8348a1d068564a0d169341aa4148301215068701a0d0a0241a350e836c809069f42a0c04a541a151a8343809068b01a0d6a8541a4c188342809069101a0c040241a1d0a8346a2d068543a0c1406418140c8345a1506030320d0a0241b852e830121d060542a0c04a941a15168369809068701a0d228541a2d0e8342abd060346a0c0604418190a8343a4d068501a0c048741b0c0c8354a1506c7)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered22 : Covered 9601 9901 :=
  coverBlock (start := 9601) (count := 150) (bits := 0x1268342a35068b0220c04a941a1d0a830131d068543a0c0a0341aec068355a15068d0320d0a02418113e8345a1d060442a0c049141a14068354b85068705a0c04854180d0e8342a75060d0220d1aab41a2d0a834380906850220c0487418254a8363a1506060620d0a8b41a1d22834fb65060442a0d160241a152e8301009069149a0d0e854180d1a8342a1d060645a0c049f41a5d0a830100906850220c0abb4180d0e8346a15060c)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered23 : Covered 9901 10201 :=
  coverBlock (start := 9901) (count := 150) (bits := 0x10e834280906975ea0d2202418110a8343809068501a0c048741a2c0c8364a15060301a0d0a0241a1d1a835aa7506c342a0c168b41a1408830125d060501a0d0e8541a44148342a1d060401a0d3a0241b650a8349a35068545a0c040741b3d0e8352a15068b55a0d0a9141818088343b25068d42a0dc28741a15868348a2d061146a0c048541a1d2e8342a95060343a0d7a0541a4d0a8302009068501a0d0eaf41a5d1683012150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered24 : Covered 10201 10501 :=
  coverBlock (start := 10201) (count := 150) (bits := 0x68342a1d06910220d16af4180d0a8352a4d06850220c0802418250e834fa1506b545a0d0a0241818068343a45068b42a0d3a8741a15ca8301a95069309a0d1a8541a1dc28342a2d060a43a0d568d4180d0a8345b3d06850220d0e024181406834ba15060648a0d0a0241a35168301009068742a0d520241a150e8349aad06040320c0c8541a7c08834280906a50220c0e8741a750a8346ad506850220d169141a1c06835da1506e5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered25 : Covered 10501 10801 :=
  coverBlock (start := 10501) (count := 150) (bits := 0x248342aad060343a0d520441a350a830122d068557a0d0e9f418151a8345a15069701a0d0a024181922830131d068742a0c040241a150e8346a4d06910220c068541a2d768342a3506af01a0c0487418110a830225d06854ea0c068b41a1c148307215068d43a0d0a0241b9c08834b809060542a0d0e0241a15268363a1d06e145a0c068541aec2c8342af506875aa0d1ad341aa50a8301009068548a0d868d418112e8343a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered26 : Covered 10801 11101 :=
  coverBlock (start := 10801) (count := 150) (bits := 0x1168342809068d02a0c0e8741a2d0a8301009068546a0c080241a1d56830121506bd43a0d0a8b41aa4068364b9d069742a0d0ee541a14068348a1d06044ea0c0e8541b3c068342809068745a0d26e1418150a835780906854fa0c040241a35228343a1506c35ea0d0a874180d1a830122d069142a0c0a0241a14068345b2506d343a0c12854180c06834280906930220d0ea54180d0a8303a1d068567a0d3e9d41a2d268372a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered27 : Covered 11101 11401 :=
  coverBlock (start := 11101) (count := 150) (bits := 0x14834280906875da0c069341a7d0a8369809068545a0d4aa9418100c8343a15068b48a0d0a87418195e8346809060542a0c04ab41a15b2830122d069743a0c048541a740c834280906bb49a0d0e02418110a8303a1d068502a0c049141abd168373a15068746a0d0a0241a2d0e8348a5d060342a0d26c341a156a834380906050220d1a85418180c8342a4d060463a0d168d41a1d0a830127d068543a0c04024182952834ea150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered28 : Covered 11401 11701 :=
  coverBlock (start := 11401) (count := 150) (bits := 0x68342a2d060746a0d0e02418150a8345a1d068575a0db20241aad7a8349a15068773a0d0a0241a750e835d811060442a0d228d41a15528343809060461a0c048541a94088342b1d069755a0d3e8b41a1d0a8303809068543a0d16d341a4d1a8301a1506a90320d0a9d41a454a830121d060442a0c040241a14068346a5d068705a0c0e8541b250e8342a3506eb0220c0491418190a8343a2d06850220d268741b940c8345a15068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered29 : Covered 11701 12001 :=
  coverBlock (start := 11701) (count := 150) (bits := 0x11a8342b0d069301a0d2e0241a1d0a8302009068543a0c048b41811228346a15060401a0d0a0741b3c088304a1d069142a0d560241a14088364809068745a0c048541bb50e8342a7d068b01a0c049d41b1d0a8343a45068546a0c0487418100c8304a1506035aa0d0a0241a1c08834580906af42a0d1a0241a1408830100906bd67a0d0e8541a4d168342a1d069f48a0c04bb41a2d0a8301295068549a0c060241a350e834ba150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered30 : Covered 12001 12301 :=
  coverBlock (start := 12001) (count := 150) (bits := 0x10e8342a4d060a45a0d8e024180d0a834380906850220d1a874180c088352a1506060620d0a8d41a1c068348a2d069342a0c049d41a1406834580906d964a0d0e8541a35268342a1d06ab4ba0c1202418150a834e80906850220d7ab541a2d0e8361a1506910320d0a024180c068343809060542a0dd68741a15568357a3506040520d168541a1d3e8342a45060c43a0c0c02418250a835aa5d068545a0d0ebd41aa4068305215068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered31 : Covered 12301 12601 :=
  coverBlock (start := 12301) (count := 150) (bits := 0x1568342a1d060454a0c0897418110a8346809068548a0d269d418110e8301215060b01a0d0ad341a2c088343a4d060342a0c048741a1408834e809068d01a0c048541a1c14834280906a543a0d1691418110a83012ed06854ba0d0e02418253e8348a15060445a0d0a0641819268367809068742a0c148d41a150e830100d06056ca0da68541abd228342a2d06b501a0c0e8741a350a8345809068501a0dc2ed41a1d1a834fa150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered32 : Covered 12601 12901 :=
  coverBlock (start := 12601) (count := 150) (bits := 0x68342809060a43a0d1a8b41b3d0a835ea45068549a0d0e8d418158e834ea15060652a0d0aa941819ca8301009068742a0d2e0241a150e830330d068b0320d2685418111a8342ad506f148a0c04874180d0a8354a2d06850220c0caf41a1d3a8345a15061043a0d0a0241b1dc28301235060442a0d0e0241a1516834fa1d06930320d6a8541a2c06834280906870220d5e024180d0a8348b25068546a0c0a8b4180c068343a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered33 : Covered 12901 13201 :=
  coverBlock (start := 12901) (count := 150) (bits := 0x1868342b3d068b01a0c0487418110a8302a35068501a0c04bb41a1c188301215069143a0d0a9741a4c088345815068d42a0d0e0241a1408830121d060346a0d2e8541b9d168342a45068764a0c08a541a2d0a834f809068501a0d1a024181da68343a15069d57a0d0a874181c08830380906a942a0d169f41a1408830224d060a43a0c048541a340c8342809069745a0d0e0241a450a8361a1d068501a0c060241a941a83012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered34 : Covered 13201 13501 :=
  coverBlock (start := 13201) (count := 150) (bits := 0x68342b9d06870220dc28d4180d0a834980906850220d560241a2c088343a15060a6ca0d0a8741a353a834f811060542a0c048b41a151a830100906bb43a0d168541811228342aad069d0220d0e9f41a4d0a8346a1d068545a0c080241b0c068301215068749a0d0a024180d0e835aabd060442a0c08e141a154a8343a2d068d4ba0c048541b64068342a75060746a0d220241a1d0a8372809068543a0c040241b25168357a1506ab)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered35 : Covered 13501 13801 :=
  coverBlock (start := 13501) (count := 150) (bits := 0xc8342a35060448a0d0e0441a5d0a8357a1d068501a0c060241a4414835da15068745a0d0a9f418590e8301009068b42a0c060241a158e834380906030220c04854181c0c8342a2d060367a0d1a9341a1d0a8345809068543a0d2e8d4181556830121506b501a0d0a0241a7d16835ea1d060342a0c04eb41a15228352809068754a0c048541b1d0e8342809069149a0d3a8b418110a8343b4d068501a0d168741815768346a150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered36 : Covered 13801 14101 :=
  coverBlock (start := 13801) (count := 150) (bits := 0x12e8342a4506c90220c040241a1d0a8302a2d068543a0d220241a34068345a15069372a0d0a024180d1a8352a1d06eb42a0c080241a15168301009068748a0d8e8541a2d0e8342b6506bd0220c049741a450a8343a35068564a0d6a874180c088349a1506064fa0d0a0241a1c068301009068d42a0d3a9141a14068301809060445a0d0e8541b4c068342a1d068b5ea0dda0341b950a830180906854ba0d1aa941a4d0e8301a1506a5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered37 : Covered 14101 14401 :=
  coverBlock (start := 14101) (count := 150) (bits := 0x10e8342a95060301a0d26c941a2d0a834380906855aa0da68741a7de28301215060346a0d0a8b41a1c08830380906e742a0d16a941a14088367a4506034fa0d0e8541831da8342a1d069345a0d228d41ad50a8301009068501a0d3a9741aad0e8354a1506035da0d0abd41a34088343a2d060e42a0d2e8741a151a8345809060352a0d3e8541a1c188342809060343a0c04cf41b0d0a8346b1d06854ea0d0e9341a2dce8303a1506bb)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered38 : Covered 14401 14701 :=
  coverBlock (start := 14401) (count := 150) (bits := 0x68342a1d06a549a0c04b541a350a8348809068545a0dd602418150e8370a15068b03a0d0a024180c06834380906af42a0d268741a15228346a2d06040520d3a8541a1d7a8342a35069143a0c04034180d0a830100906850220d0e0241831168364a15068d0320d0a9741a2db28301245068742a0d560241a150e830127d06a94ea0d228541829268342b85060a0220d16874180d0a83012bd06850220c048d41a1c068305a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered39 : Covered 14701 15001 :=
  coverBlock (start := 14701) (count := 150) (bits := 0x16a8342a2d068d43a0c04c741a450a8345809068546a0d0e0241a4c26830121506c30220d0aed418191683012ad068742a0d1a9141a150e835780906b501a0c048541a5c0c8342bad060c01a0db28741b4d0a830127d068501a0d16a541a1c148303a15060343a0d0a0641aed1a8378a4d060342a0d0e9741a1408830121d068b01a0c048541a74208342809068701a0d2e02418110a830222d068501a0d5202418115e8343a1506bd)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered40 : Covered 15001 15301 :=
  coverBlock (start := 15001) (count := 150) (bits := 0x68342aa5060a0220d22874180d0a830280906850220c048b41a1dca8367a15060a43a0d0a0241b84068346a7d060442a0d0ec341a152e8301a1d060445a0c0e8541a4556834280906874ea0d760241a5d0a8376809068549a0c040241a94068343a15060d46a0d0a8741a74068345809069f42a0c0ccf41a14068348809060443a0d1a854180d16834280906e554a0d0e8d41a2d0a830121d068569a0d2e024180d228355a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered41 : Covered 15301 15601 :=
  coverBlock (start := 15301) (count := 150) (bits := 0x1268342a7d068745a0c080241a950a834b809068567a0c04af41b9c0e8343a15060354a0d0a8741ad4088349a2d06bb42a0c048d41a154a8345809060343a0d228541bc52e8342809069f01a0d0e0241a350a830121d068501a0c04ab41a2d1a8303215068748a0d0a0241a4d0e836480d06d942a0c0c8b41a14088343809060349a0d1685418180c8342a35060373a0d869741a1d0a8303809068543a0c0491418157a8301215068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered42 : Covered 15601 15901 :=
  coverBlock (start := 15601) (count := 150) (bits := 0x11a8342a5d06060220d0e024180d0a835da1d06854ea0c08e541b4d168346a15068757a0d0ac741a2d0e8301235060542a0dc20241a1406834380906910b20c048541aad3e8342809068d0220d160241a1d0a8349809068543a0c08024180c06830121506cf45a0d0a9341a5de28354a1d068b42a0d1a9d41a140683052f5068706a0c04854183d0e8342a2d060a0220c0c0241a4d0a8343809068548a0c088741a35868301215060e)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered43 : Covered 15901 16201 :=
  coverBlock (start := 15901) (count := 150) (bits := 0x1c2834280d060a01a0c048b41a1d0a8373a4d068543a0d16eb41a753e8361a15060301a0d0a8d41bfc08834ba1d06c742a0c0ed941a14088348809068701a0c068541a350e8342809060301a0c0605418150a8343a2d06855ea0d568741811228345a1506a569a0d0ac341a1c088346809069142a0c0abb41a15168349a35060601a0d0e8541a2c168342a1d06a952a0dd693418150a836ca45068501a0c068b418110e83032150604)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered44 : Covered 16201 16501 :=
  coverBlock (start := 16201) (count := 150) (bits := 0x10e8342819068b0220d6a034180d0a8343aad068572a0dda874181408830121506a948a0d0a0241a1c068345809060442a0c04bd41a155e834ba4d068d52a0d0e854186d168342a1d060646a0c040241a2d0a836980906855da0c04914180d0e834ea1506930320d0a8b41abd2e834381506ab42a0d168741a15268364aa506045aa0c048541a1d8e8342809060a43a0d4aed41a350a830100906850220d0e0241a7d1a8349a150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered45 : Covered 16501 16801 :=
  coverBlock (start := 16501) (count := 150) (bits := 0x1d68342a1d06e701a0d1ae141a4d0a834faa5068501a0c048d41a2d0e8304a15060349a0d0a9d41819568343a5d06c942a0d228741a140883012ed060301a0d168541a1d1a834280906cf43a0d2604418110a8301009068545a0d0eff41814228346a15068b01a0d0aa541a44088301235068742a0d5eb541a150e835da2d060364a0c04854181d3a8342809068d01a0d8e8741a5d0a835e809068546a0c04d341a1d168348a15069d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered46 : Covered 16801 17101 :=
  coverBlock (start := 16801) (count := 150) (bits := 0x68342809069743a0d1693418150a8355a35068578a0d0ea54180d228301215060745a0d0a024181006834e815068742a0c04c941a150e836ca5d060446a0c04854180c068342a2d06c749a0c048741a7d0a8345a4506850220d1a0241a1c068301a15061043a0d0a8d41a9516830101506bd42a0d0e0241a1406830121d06af0320dca8541a352e8342a4d068748a0c048b41bc50a830180906850220d16c341a440e8343a1506b5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered47 : Covered 17101 17401 :=
  coverBlock (start := 17101) (count := 150) (bits := 0x1fe8342809060401a0c0887418110a834ea2d068570a0c049141a1c148345a15060343a0d0a0241a34088348809060542a0d0e9341a1516830121d060501a0d768541a2d4a8342a5d06874fa0d7aa9418110a8346abd068555a0c068b41a4c0c8343a15069161a0d0a874181c08830139d069d42a0c040241a14088354b65068d43a0c048541c0c0c8342a45068b46a0d0ebd418390a8352a1d068501a0d220241bb58e83012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered48 : Covered 17401 17701 :=
  coverBlock (start := 17401) (count := 150) (bits := 0x1168342a3506874ba0c120241a2d0a8354809068548a0c040241bfd268343a15068d4fa0d0a8741a4406830130d06cf42a0d160241a153a830180906c943a0d568541810068342809060745a0d0e9141b850a830121d06855aa0c048d41b655e8348a1506870620d0ad34180d0e834ba2d060442a0c040241a1406834380906e50520c048541a4d1a8342a7d060664a0c04eb41a1d0a8301275068543a0c040241a2d2e8346a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered49 : Covered 17701 18001 :=
  coverBlock (start := 17701) (count := 150) (bits := 0x1528342a4d060b01a0d0e02418150a830121d068545a0c060241a353a8381a15068701a0d0acf4182d0e8305809069342a0c040241a14088343a2d069d0220d3e8541829268342af506eb48a0c06b541a1d0a8305a35068543a0c060241a4516830121506c773a0d0aaf41a2c088349a1d068d42a0c040241a1408834ba75068746a0dda85418290e8342aa5060301a0d16f1418110a8343809068552a0d1a8741811b28301215069f)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered50 : Covered 18001 18301 :=
  coverBlock (start := 18001) (count := 150) (bits := 0x13a8342a2d06070220d5ee541a1d0a8345809068543a0d26034180c068363a15069146a0d0a024181116830121d060442a0c090341a15da8302a7d06870e20d1a854183d0e8342a45060a52a0d528b41b0d0a834380906850220d1687418140c8301215060d0820d0abb41a1d268355a5d060942a0d9e0241a151a8372809068b48a0d0e854180c068342a1d060c02a0c040241a450a8346a2d068561a0d4aab418150e8345a1506af)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered51 : Covered 18301 18601 :=
  coverBlock (start := 18301) (count := 150) (bits := 0x10e8342809069d01a0c049141a350a8343a7d068549a0d8687418151a8348a15060301a0d0aab41a1dc28301009060342a0dd6d341a14088346ad5060545a0d0e8541849228342a1d068b5da0d4a04418110a830124d068501a0c04e7418150e8303215068d78a0d0a0241aa59e8343809060342a0d6a8741a153e830124506930520c048541a1d16834280906bb43a0d1a0241a2d0a834b809068564a0d0e8d41810188305a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered52 : Covered 18601 18901 :=
  coverBlock (start := 18601) (count := 150) (bits := 0x88342a1d068d45a0d2ecf41aad0a8378809068546a0c04ed41a450e8357a1506d30320d0aa541a4d868343a2d069f42a0d1a8741a14068345809060449a0c048541a1db28342809070943a0d3ac94180d0a834880906850220d0ea941a2c14835ea1506e10320d0a0241ad51a835d809068742a0c048b41a150e8301a4d06c70320d1685418115e8342a5d06914ea0dce874180d0a834fa35068545a0d560241a1d4a834ba15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered53 : Covered 18901 19201 :=
  coverBlock (start := 18901) (count := 150) (bits := 0x1928342a45069f43a0c040241bfd0a8349a75068501a0d0e0241bad168354a15060301a0d0a9341a2d3e834680d068742a0d3ae141a150e8363a3506bd48a0c0c85418180c8342809060f4ba0d168741a450a83012ad068584a0d9e0241a1c14835aa15069743a0d0a0241859a6834f809068b42a0d0e9141a1552830221d06065ea0d1a8541b0c188342a2d068701a0d268d41a750a8345a5d06857fa0c0402418100c8343a1506a9)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered54 : Covered 19201 19501 :=
  coverBlock (start := 19201) (count := 150) (bits := 0x1228342b95060a46a0c04874180d0a830280906850220d160241a1d6a8301215060d43a0d0a024180c068301009060442a0d0e8d41a14068349a1d068b0320c128541818068342809068775a0d229341a350a8352a2d06854ba0da6bd418191a8343a15070b0520d0a874180d568370809069742a0dca0241a15168346a95060443a0c048541a2c068342a35060b49a0d0ec7418250a8301a1d068557a0c088b4180c0683022150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered55 : Covered 19501 19801 :=
  coverBlock (start := 19501) (count := 150) (bits := 0x11a8342809068757a0d93034182d0a8348ad5068501a0c0497418100c8343a15069301a0d0a8741bb4088345a35060542a0d2e0241a1522830200906af43a0c08854182d168342b9d068d63a0d0e0441a2d0a8355a1d068546a0d52c941a75868349a1506874ba0d0a8b4182d0e8301245060342a0d169341a14088343809069701a0d228541a7c0e834280906f145a0c040441a1d0a83062ed068543a0e069d41a35da83012150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered56 : Covered 19801 20101 :=
  coverBlock (start := 19801) (count := 150) (bits := 0x1ca8342b1d06065aa0d0eab41a450a830121d06850220d1a9f41a2c06830121506874ea0d0a8d4180d0e830100906a542a0c0a8b41a15a6834380906040520d168541a34068342809069354a0c040341a1d0a8363809068543a0dfe0241a7d268301a15068b0320d0a0241aad228346a1d06e542a0c040241a15768373a2d06874fa0c0485418290e834280906976ca0c140241b4d0a8343b3d068555a0c04874180d16834ea150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered57 : Covered 20101 20401 :=
  coverBlock (start := 20101) (count := 150) (bits := 0xc8342809060349a0d16d941a1d0a8346809068543a0c0c06418155e8301215060345a0d0a0241a7408830121d068b42a0d269741a159e835a809068773a0c068541a450e8342a2d060346a0d2e0241abd0a834380906854fa0d4a8741810288378a1506c901a0d0a9141a1d16836c80d069342a0d7a8d41a1408834880906034ba0d0e8541835268342a1d060301a0c088b41a350a8354809068501a0d1602418110e83032150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered58 : Covered 20401 20701 :=
  coverBlock (start := 20401) (count := 150) (bits := 0x10e8342819069184a0d1a0241a5d0a8343a2d06850220d928741a4dd68345a1506060520d0aaf41a1c068354a4506b542a0c04a541a151683012ad06065da0d0e8541a2d1a8342a1d06c381a0c049d41af50a830100906850220d268b4180d0e8346a15060a48a0d0ac941810068343a3506e742a0d3e8741a1406830100906bb45a0dc28541a1d528342bc5068b43a0c040241bad0a830127d068546a0d0e9141c240683022150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered59 : Covered 20701 21001 :=
  coverBlock (start := 20701) (count := 150) (bits := 0x1168342a1d070b4fa0c040241a2d0a8361a35068501a0c0e9341a5d0e830121506ab01a0d0a8b41819228343809068d42a0d168741a140a8301009069146a0c048541a1c20834280906a943a0d3e97418110a834e809068549a0d0ec341b4d4a835da1506af76a0d0a8d41818088363a2d068742a0d220241a150e8345b3d06030320d268541a340c8342809060301a0c088741b650a830124d068548a0c040241a1e168304a1506ff)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered60 : Covered 21001 21301 :=
  coverBlock (start := 21001) (count := 150) (bits := 0x1268342bad06bd43a0c0c8d4180d0a836c809068545a0d0e9d41ad59e8301215068b61a0d0a9141a34068349809068742a0c04ff41a150e8348a2d060503a0c0c8541aec068342a7d060d5ea0c04874180d0a834680906850220c0a9741a1d168352a15061143a0d0aab41a2c068357809069142a0d0e0241a153a8375a1d068d49a0c0e8541818068342a95068746a0d16b541bb50a830324506850220c040241818088343a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered61 : Covered 21301 21601 :=
  coverBlock (start := 21301) (count := 150) (bits := 0xc8342a2d060301a0de287418110a8345809068501a0c0a0241a1d2e834ea15068d43a0d0abd41829168303009060542a0d0f0941a1408830121d060501a0c0485418315e8342bb5068701a0d1a8b41aad0a8349b65068554a0d168d418153a8343a15069f01a0d0a8741b3c088348809060342a0c06c941a14088302809068b43a0d2e8541aa51a8342c0d06a501a0d0e0241a4d0a8369a1d068501a0c0e024181dca8345a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered62 : Covered 21601 21901 :=
  coverBlock (start := 21601) (count := 150) (bits := 0x17a8342809068755a0d9e0241c0d0a8301a4d06850220c088b41a34068343a15060a0520d0a8741b4d1a8385811060442a0d22f141a14068302b1d069343a0c2c8541a5d3a8342809068b0220d0eaf4180d0a830121d068548a0c040341b9d3e8301215068752a0d0a0241a450e8345811068d42a0dda9741a14068343ad5060446a0d5e854180d168342aed06060220d2e9141a1d0a8370aad068543a0d1a0241814068348a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered63 : Covered 21901 22201 :=
  coverBlock (start := 21901) (count := 150) (bits := 0x19e8342809060445a0d0ea941b0d0a8302a1d068552a0c060241811228303215068746a0d0a02418290e830122d069142a0c060241a152e8343a4d060301a0d1a8541b1c0c8342809069d01a0c068d41a1d0a8301245068543a0c060241a2c0c8301215069370a0d0a0241a35768303a1d060642a0c048b41a151a834f80906877fa0d1685418410e8342a7506af48a0c06a5418110a8343809068545a0d2e8741a440c8349a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered64 : Covered 22201 22501 :=
  coverBlock (start := 22201) (count := 150) (bits := 0x22a8342b4d06ab78a0c0c0241a1d0a834b809068543a0d4a914180d168301215060649a0d0a0241a2d528348a1d069d42a0d920241a1556834680906870620d7a85418110e8342a35060a0220d16bb41b3d0a834380906850220db28741a5e128369a15068d45a0d0ab541a1c068301a75068b42a0c049f41a1406830100906040320d0e8541bc4068342a1d06930220d1a9741a950a8345809068563a0d228d41b850e835aa150715)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered65 : Covered 22501 22801 :=
  coverBlock (start := 22501) (count := 150) (bits := 0x10e8342a5d068d01a0c048b418190a8343809068546a0d168741af40c834ba15060401a0d0aff41a1c08834f809060342a0d1a0441a15928302809068b01a0d0e8541a94188342a1d060349a0e069141c2d0a830122d068501a0c060241a350e8345a15060301a0d0a0241a5d1a8343b8506bb42a0d268741a15168361bad060301a0c048541a1d228342a4d060443a0c040241a7d0a8302a35068572a0d0e8b41abc148363a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered66 : Covered 22801 23101 :=
  coverBlock (start := 22801) (count := 150) (bits := 0x68342a1d068b0220d520241abd0a830124506850220c04034180d0e8349a15060d0320d0a9f4180c068343811060442a0c088741a14068376a35060469a0dfe8541a1d16834280906e743a0c040341a2d0a835dad506850220d0e0241a452e8372a15060646a0d0a8b41a7c068352809068742a0d16af41a150e838480906d90320d1a854180c06834280906c945a0d6a8741aa50a8348a9506854ea0d260241a1c0683012150717)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered67 : Covered 23101 23401 :=
  coverBlock (start := 23101) (count := 150) (bits := 0x208342c55069343a0d86e741b850a830200906855ea0d0e0241a2d268352a15069101a0d0a0241aa4088369809068742a0c048b41a150e834b809060301a0d168541a7c0c8342a4506035aa0d568741a350a830130d068545a0d229341a1d1a8301215068b43a0d0b0b418292e8301009060342a0d0e0241a15c28346a1d060548a0c048541a4c148342a35068767a0c08c941a450a8301395068549a0d7a0241a75168343a15068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered68 : Covered 23401 23701 :=
  coverBlock (start := 23401) (count := 150) (bits := 0x11a8342a4d060a0220d16874180d0a830100906850220d76a941a1d868346a1506af43a0d0a034183c068301a35068b42a0d0e0341a1406830121d06044fa0dce854180d228342a2d06870220c1602418250a8345809068546a0c040241b94088343a1506ab4ea0d0a874180d168349b1d060442a0d1ad341a152e835aa45060443a0d3e8541a74068342abd070302a0d0e8b41a5d0a830121d06855da0d160241a3552836ca150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered69 : Covered 23701 24001 :=
  coverBlock (start := 23701) (count := 150) (bits := 0x1ce8342809068748a0d3a02418110a830222d06854fa0d1a0241a45568343a1506d952a0d0a874181d8e8357a4d060342a0c060241a1516830125d060943a0c048541a2c0c834280906034ea0d0eeb418150a8348a1d068578a0d3e8b41810148303215068701a0d0a0241a750e834680906b542a0d4a0241a15228343a35060545a0c0485418192e8342809068b01a0c040441a1d0a8349af5068543a0c06a541a5e06838ba150709)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered70 : Covered 24001 24301 :=
  coverBlock (start := 24001) (count := 150) (bits := 0x1168342a4506eb8aa0d0e0241a2d0a8346a1d068549a0d22ff41b3c06830121506870620d0a8b4180d0e83012d506bd42a0d16ab41a14068343809068d48a0d268541830068342a5d060745a0d92a541a1d0a8301a4d068543a0dca024180d76834ba1506076ca0d0a024180c068304a1d060542a0c0e8d41a1406834580906870520d5285418110e8342b0d061185a0c049d41a350a834380906850220c048741a2d1a83062150607)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered71 : Covered 24301 24601 :=
  coverBlock (start := 24301) (count := 150) (bits := 0x122834280906c34ba0d1aaf41a1d0a8303b3d068543a0d528d41aac0c8303215068b5aa0d0a0241a4c088384a1d060342a0dfe0241a15d6830122d068749a0d5e85418350e8342809060b55a0d22bd41a950a8343a5d068501a0c068741ad5168346a15060601a0d0a0241a1c08834ba35069f42a0c049d41a154a830124d060601a0d0e8541a44148342a1d068d70a0d16e5418110a834e809068546a0da60241aa50e8376a150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered72 : Covered 24601 24901 :=
  coverBlock (start := 24601) (count := 150) (bits := 0x10e8342a2d060a54a0e2b0b418150a8343a3506854ba0c048741a7406830121506065da0d0a9341a1d168373809068d42a0d560341a15228301c25060546a0d0e854180d8e8342a1d06910220c048b41a4d0a835a809068576a0d169d4180d0e8367a1506bb49a0d0a8d4180d3e8343a45060442a0c048741a1406834b809068b0520d228541a1c068342b65071d43a0d26a941b1d0a830122d06850220d0ee741c5c148345a1506c9)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered73 : Covered 24901 25201 :=
  coverBlock (start := 24901) (count := 150) (bits := 0x1e28342a1d06036ca0c068d41a450a8301009068501a0e168b418110e8306215069f4ba0d0aa941a340a8343809060b42a0c048741a151a8349809069745a0c048541a1d3e8342809068b43a0d8e93418110a8346a95068567a0d0e024182418834ea1507037fa0d0a0241b65228345a5d068742a0d860241a150e8301009068d0220c048541bb516834280906bd46a0c068741a2d0a8375b85068501a0c040241a1d3a8305a1506a5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered74 : Covered 25201 25501 :=
  coverBlock (start := 25201) (count := 150) (bits := 0x1568342a3506c743a0d22d341b250a830180906850220d0e02418153e8301215068d0320d0a9d41aed5e830122d068742a0c080241a150e8345bb506c30320d6a8541a4552834280906970220d1a874180d0a837280906850220c048d41a1d928349a15060a43a0d0a914183406830100906a942a0d0e8b41a16068348a1d06ff52a0d16854182d1a834280906870220c04ab4180d0a834b809068545a0c051741a4d228343a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered75 : Covered 25501 25801 :=
  coverBlock (start := 25501) (count := 150) (bits := 0xc8342809069175a0d268741c550a8301325068501a0c04ab41a1d168304a15060343a0d0a0241a2d1a834ea45060542a0d0eaf41a1408834fa1d06054ba0d228541af4148342809068701a0d16c3418110a8378a35068501a0c049f41811268343a15060445a0d0a87418413a8301009068b42a0e3a0241a1408830500906eb43a0d4a85418297a8342a2d069d5da0d0e02418110a8345a1d068503a0d1a9141a7dc2834ba150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered76 : Covered 25801 26101 :=
  coverBlock (start := 25801) (count := 150) (bits := 0x68342b85068749a0c0e8b41b650a834ec0d068561a0d16c741815da8343a15060c46a0d0a874180d22835a809060542a0d269f41a14068306009068b43a0d1a8541829a68342a4d060c4ba0d0e8d41b950a830121d06850220c04a54180c068345a1506870520d0a0241a350e83022ed069342a0d220241a15168343bc5060454a0c048541a2d268342b9d06060220d560241a1d0a8346a5d068543a0c048b41b4d6a8381a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered77 : Covered 26101 26401 :=
  coverBlock (start := 26101) (count := 150) (bits := 0xc8342809068b01a0d0e9741a350a830121d068554a0d560241a4d1a8301215068701a0d0a9141bc50e8345809060342a0da60241a153a834380906035ea0dc28541aa5168342a3506ed01a0c040441a1d0a8302009068543a0d260241a95228301215068d8ea0d0a8b4184592830121d069142a0d160241a140a835780906870220e1285418310e834280906cf45a0d1a0241aed0a8343a4506858ba0c0487418100c830121506ab)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered78 : Covered 26401 26701 :=
  coverBlock (start := 26401) (count := 150) (bits := 0x68342809068d0220c040341a1d0a838a809068543a0d6a9341a2d3a8301215060648a0d0a0241a7c068367a1d06ab42a0d1a8b41a154a836180906870520d168541a4d0e834281907234fa0dca024180d0a8343c2d068545a0c088741a35568354a15068b4ba0d0a0241a1d1a8348809060442a0d760241a158e830122d069773a0d0e8541abc068342a1d060c5aa0d3f09418150a830123506850220d3a0241af50e83022150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered79 : Covered 26701 27001 :=
  coverBlock (start := 26701) (count := 150) (bits := 0x10e8342809070901a0d160241ad50a8343c5506855da0c0687418100c8303a15069d45a0d0a9741a1c088346815068b42a0d22c741a14088352a35060501a0d0e854184c188342a1d06e161a0c060241bad0a8345809068548a0c04af418150e8385a15060346a0d0a0241a4516834380906ff42a0d928741a1408835e80906a949a0d1a8541a1c188342a7d069743a0d5e8b418110a8301009068501a0d0e0241810148348a15060b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered80 : Covered 27001 27301 :=
  coverBlock (start := 27001) (count := 150) (bits := 0x68342a1d069d46a0c12034180d0a8301a2d068584a0c0ae14180d0e8345a15060d0320d0af141b25268343c8d069142a0c088741a1516835d81906c70620d3e8541a1c068342a7506e543a0d2f1d41a350a8349a4506850220d0e8b41aad1a830121506a557a0d0a93418180683012a5068742a0c0ee741a150e8346809060445a0c048541810068342a35068b48a0c128741a4d0a8301c5d06855ea0d520341a1c068378a15068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered81 : Covered 27301 27601 :=
  coverBlock (start := 27301) (count := 150) (bits := 0x1168342aa506af43a0c040641a2d0a8367a4d068555a0d0e9141aec208346a15060601a0d0a8b4181c088348a35068742a0d160441a150e8375a7d069352a0c0485418500c8342b4d068d45a0d3a87418150a8370809068546a0d2e0241a1c228303a15069143a0d0acf41828088361a2d060342a0d0ebd41a16168345a1d069f72a0c04854181dda8342a4506874ba0d4a93418110a838b80906856ca0d22bb41a2d3e8343a150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered82 : Covered 27601 27901 :=
  coverBlock (start := 27601) (count := 150) (bits := 0x12e8342809072767a0c048741af50a8357a75068545a0d1ad941a1c088301a15068b43a0d0a8d41a44068301aad060742a0d0e0241a14068302a1d06040320d4a8541a3408834280906870220c049141aa50a830100906850220c040241815168343a1506935aa0d0a8741a2dce8346809060442a0c040241a1526836ca35060543a0d928541c2d22834280906ab0220d0f0341a750a8301a1d06854ba0d8e0241ad4068349a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered83 : Covered 27901 28201 :=
  coverBlock (start := 27901) (count := 150) (bits := 0x2468342a2d068763a0c040241a4d0a8345a45068501a0d3aa541abc0c8343a1506eb49a0d0a8741a5d168303af5069f42a0c040241a163a8302809068d43a0c048541841568342b0d060446a0d0e8b418110a8302a1d06854ea0d169741a44148301215068701a0d0aed41a950e8354809060342a0d2e8d41a14088343b95068b69a0c048541829928342809069301a0c060241a1d0a8348a2d068543a0c040241b9d1a8345a150604)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered84 : Covered 28201 28501 :=
  coverBlock (start := 28201) (count := 150) (bits := 0x68342809069f5ea0d0e934180d0a8363a1d068503a0e2a8b41a952e830121506870520d0a024180d0e8355b85071d42a0c080241a14068343b25060545a0c048541b951a8342a45068b49a0de2cf41a1d0a8301809068543a0d22ab41a75528346a1506ff0320d0a974180c068345a1d060442a0d260341a14068301009068748a0d2e8541aed0e8342a4d068d57a0d7a9f41a2d0a8343809068546a0c048741b64068361a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered85 : Covered 28501 28801 :=
  coverBlock (start := 28501) (count := 150) (bits := 0x13e8342809060645a0dd69141a1d0a8302a35068543a0c0515418100e8348a1506a94ea0d0abb418592e830121d068d42a0c049341a14088345809068746a0c068541a5d0e8342ad5060376a0c0404418110a8343809068501a0d1a8741a2c0c8303a15060601a0d0a8d41a1c088305a95060342a0c048b41a15ca8302245060301a0d0e8541a34148342a1d060301a0d2202418110a8373abd068545a0d2602418110e834ea15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered86 : Covered 28801 29101 :=
  coverBlock (start := 28801) (count := 150) (bits := 0x10e8342abd069348a0dfe8d4180d0a8343aa506850220c0a8741a4516834fa1506f163a0d0a0241a1c128301009060442a0d860241a151a8357bad06cf5aa0d0e8541b24068342a1d06bb69a0d160241a5d0a8346809068573a0d5693418150e8301215060a45a0d0a9d4180e128343809068b42a0e4e8741a1522830130d068d0620c048541a1c068342a2d069143a0c13174180d0a8345bfd068549a0d0e02418155e8309a1506d3)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered87 : Covered 29101 29401 :=
  coverBlock (start := 29101) (count := 150) (bits := 0x188342a1d060301a0c068b41a750a834baad068501a0d169f41c550e8301215068d01a0d0a0241c2c088343bb5069342a0c048741a140a8369809068b48a0c088541a1d268342b25060343a0d1a9d41a450a8308a2d068501a0d0e8d41a5c148345a1506045ea0d0b0341818088349809068742a0c0a9141a150e830348d06034fa0c048541a2d1a834280906e701a0e2e87418190a8302009068501a0d4a8b41a1d568346a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered88 : Covered 29401 29701 :=
  coverBlock (start := 29401) (count := 150) (bits := 0x1228342a5d068b43a0c0cc341aed0a830180906850220d0eaf41a362a834ba15060775a0d0a02418191a8345a4d068742a0c049d41a150e8302a4506e57fa0c148541811168342809060c0220d228741a2d0a834ea3506854fa0dda0241a1c06830121506b543a0d0a8b41a5d268391809068d42a0d0ea541a14068354a1d060446a0d9e8541a45b28342809068745a0c12bb418150a834980906850220d1a9741b0c068343a15060c)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered89 : Covered 29701 30001 :=
  coverBlock (start := 29701) (count := 150) (bits := 0x2068342b6506038ea0c068741a7d0a8348a5d068549a0c069d41a1d7a830121506cf43a0d0aa541cb408834b809060342a0d0e8b41a1522834ea1d072763a0d168541818148342809068701a0c088d41b250a8302a4d068545a0d6a02418152e8343a15068b01a0d0a8741a35528303a4506d342a0d3e0241a151a8370a2d069343a0d2285418280c834280906c78ba0d0e0241c0d0a8346a1d068501a0de20241aad16835ea150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered90 : Covered 30001 30301 :=
  coverBlock (start := 30001) (count := 150) (bits := 0x152834280906874fa0d16eb41a350a830100906855aa0c04cf4180d1a8343a15060a45a0d0a8741a4e4e83012bd068b42a0c049141a1406834680906ed43a0c12854180dce8342a2d060770a0d0e0241ad50a8345a1d068555a0c04024180d3a8357a1506870520d0a02418110e830127d060442a0c0c0241a15868343a4d06910620dd68541a5c088342aa507170220d1a8b41a1d0a835d809068543a0d168d4180c068352a150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered91 : Covered 30301 30601 :=
  coverBlock (start := 30301) (count := 150) (bits := 0x14a8342809068d64a0d0eb5418110a8349a1d068546a0c0a024181a128345a15068701a0d0a93418310e8381a5d060342a0d1a0241a15168343809060301a0d568541a2d3a8342a7d060401a0d52d341a1d0a8352809068543a0d7a8b41a340c8303215069d49a0d0a9141abd1a8304a1d06f142a0c040241a152e8348a95068745a0c0e8541b850e8342bfd068b01a0d260241a5d0a8343a35068501a0c048741811228301215071d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered92 : Covered 30601 30901 :=
  coverBlock (start := 30601) (count := 150) (bits := 0x1168342809069161a0db20241a1d0a8301009068543a0c08bb4180c068376a1506060320d0a8b4180d3a8346a1d060642a0d160241a14068349a35068754a0d22854180d0e8342809069d45a0c04934180d0a8343b85068563a0d768741b259e8301215069f46a0d0a0241a1c06830122d060442a0d5e0241a157a834580906a50320d0e854182d2e8342a1d060649a0c048d418150a83013b5068578a0d869141a2d0e837fa1506c7)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered93 : Covered 30901 31201 :=
  coverBlock (start := 30901) (count := 150) (bits := 0x10e834280d060b46a0c0402418190a8343b1d068545a0c0487418100c8303a15068b01a0d0b2341a1d228301009069d42a0d6a8d41a15268384a2d069101a0d0e8541828148342a1d060457a0c04d941a350a8302af5068552a0c0ea9418110e8349a1506c301a0d0a0241a2dca8343a75070b42a0d228741a1408834680906af01a0e5a8541a1da68342a35060443a0d1602418150a8302475068548a0d0eab41a4c14834fa15068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered94 : Covered 31201 31501 :=
  coverBlock (start := 31201) (count := 150) (bits := 0x11a8342a1d06064ba0d26034180d0a8345809068564a0e46d341b1d0e8346a1506978aa0d0a9141ad5168343a3506d942a0dca8741a153e834880906050fa0c048541a1c068342c25068d43a0d9e8b418150a8375a5d068546a0d0e024180d228301a15060d0320d0b2d41c0c06834bbc5068742a0d1ac341a150e834f809068b0320c048541aac06834280906110220e3a874180d0a8301a2d06850220c089341a1d2e8345a1506a9)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered95 : Covered 31501 31801 :=
  coverBlock (start := 31501) (count := 150) (bits := 0x14834280906d343a0d4abd41aad0a830200d06854ba0d0e8b41bc416835aa15060348a0d0a8d41818088301015068742a0d26a541a150e8302a7506a945a0c048541a359e8342a4d068b01a0c0487418110a834f809068501a0d3a9141a1d5e830121506e743a0d0ae541b24088345809069342a0d0e9f41a1408834ba1d060381a0c068541a95168342c2d068701a0c040241a2d0a83022a506854ea0d5602418100c8343a150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered96 : Covered 31801 32101 :=
  coverBlock (start := 31801) (count := 150) (bits := 0x68342b0d060c45a0c04874180d0a834680906850220c040241a1c088364a15073343a0d0ae74180c06834fa2d06e542a0d0e0241a14068345a1d068d0320d3a854180de28342809068746a0c049f418250a836caad068548a0d26ed41a2d4a8343a1507095da0d0a8741a4406835ea4d072742a0c048b41a14068363bfd060543a0d168541c5c068342ad506060220d0e9141a350a8385a1d068545a0d5e0241a751a8348a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered97 : Covered 32101 32401 :=
  coverBlock (start := 32101) (count := 150) (bits := 0x2668342a75068785a0d1a02418110a830300d068501a0c048d41815168343a15060364a0d0a8741a2c08830100d069142a0d9e0241a1408830280906ab43a0da68541a4d1a8342aed069754a0d0e02418150a830121d068549a0dce02418124e8346a15068745a0d0a0241a7d0e8301235068b42a0c060241a14088343a5d06035aa0d268541a740c8342a2d068d48a0c060241a1d0a8345a4d068543a0c040241a46468370a1506af)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered98 : Covered 32401 32701 :=
  coverBlock (start := 32401) (count := 150) (bits := 0x126834280906e10220d0e8b41aa50a8352a1d06856ca0d16914180dce830121506877fa0d0a0241b0d0e8348809068d42a0c040241a14068343a95068b46a0c048541a7c06834280906074ea0c160341a1d0a8355a2d068543a0d1a0241824068345a1506914fa0d0a8d41a4c06830121d060442a0c0ab541a15168301abd068749a0c048541a2d0e8342a4506a563a0c180241c8d0a834380906850220d22874180c0c834ba150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered99 : Covered 32701 33001 :=
  coverBlock (start := 32701) (count := 150) (bits := 0xc8342809068b01a0c048d41a1d0a8303809068543a0d2e0641a7da68357a15060301a0d0a0241a35268345a1d060342a0c040241a151a8393b0d06874fa0c048541c0d0e8342b1d06034ba0d769141a2d0a8343bad068501a0c0687418100c8348a15069752a0d0a8b41a1d6a8304809060342a0d160241a14088301325068d01a0d0e8541cd5228342a1d060345a0e129d41a4d0a8363a5d068555a0c0402418110e830121506b5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered100 : Covered 33001 33301 :=
  coverBlock (start := 33001) (count := 150) (bits := 0x10e8342a3506100220da69741bad0a8343a4506854ea0d9e8741a2d528302215068d55a0d0b2741a1e2a830242d06bb42a0c048b41a1406830136506930320d0e854180c068342a1d06a948a0d1a0241b1d0a8301009068545a0d3e8d41a450e838ea15068b0320d0a0241bc4068343b3d069742a0c048741a140c8349a2d060605a0d568541a1d1a8342809061243a0e5a93418150a834881106850220d0f0941815168346a1506bd)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered101 : Covered 33301 33601 :=
  coverBlock (start := 33301) (count := 150) (bits := 0x148342a1d060401a0d1602418110a835d809068501a0d4a9741a350e8301215069145a0d0a024181d1a834380d068b42a0d2e8741a14088385a4d060675a0c068541a1c208342a2d060343a0dda02418110a8345a3506855aa0d0e9d41b0dca8303a1506934ba0d0a02418191683013fd068742a0c072d41a150e834e80d069746a0d7a8541b240c8342809060401a0c048741a450a8301009068557a0d160241a1c148349a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered102 : Covered 33601 33901 :=
  coverBlock (start := 33601) (count := 150) (bits := 0x1da8342809060c43a0d3e9141a4d0a8302a2d06850220d0e0241b84068345a1506ab46a0d0a974180c06838aa7d068742a0c0a0241a150e836480906af0320d1a8541a2d228342809060a0220d26874180d0a8301809068554a0c088b41a1db2834ea15060b43a0d0a0241a354a8301b0d069f42a0d0ebb41a151a830121d071745a0e068541aa5c28342b2506870220d2202418150a834680906850220c08024180d268343a15060b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered103 : Covered 33901 34201 :=
  coverBlock (start := 33901) (count := 150) (bits := 0x1168342a7d073348a0c048741a2d0a83012bd06857fa0c040241a1d1a8301215060343a0d0a8b4182808830145506ed42a0d0e9741a15868346a1d06e764a0db28541cb56a8342a35068745a0d2e02418110a8348b3d06855da0c04e5418100e8343a15068d01a0d0a8741b1d3e8352a2d060342a0d26a941a15228345af506b543a0c0485418413a8342a4d069169a0d0e04418110a8302a1d068501a0dd68d41a2c148354a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered104 : Covered 34201 34501 :=
  coverBlock (start := 34201) (count := 150) (bits := 0x68342a4506870220c0e9d41a5d0a8301811068545a0d220241c0d5e8343a15068b0520d0a87418125a834e80906ff42a0d1a9341a14068354a2d072343a0e12854180d3e8342a9506060220d0e0241a450a830121d06855ea0d2e0241a35168301a1506870920d0a0241a2d0e8306009060442a0d6a9141a14068343c5d060555a0c04854180c088342809069d4ba0d16e141a1d0a8301a35068543a0d260241824068367a150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered105 : Covered 34501 34801 :=
  coverBlock (start := 34501) (count := 150) (bits := 0x1228342a2d069355a0d0e0241b4d0a8345a1d068502a0c060241a5d268301215068701a0d0aaf418290e8346809071542a0dcebd41a14088343a35060378a0c068541b3c0c834280906a501a0d228b41a1d0a8308809068543a0d169341aec0c834fa1506d946a0d0a0241ad408830121d069d42a0c040241a1408838bb1d06879aa0d1a8541a450e8342bb5060399a0c068d418110a8343a2d068549a0c04874182c0c8345a150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered106 : Covered 34801 35101 :=
  coverBlock (start := 34801) (count := 150) (bits := 0x68342a4d060646a0c040241a1d0a8348809068543a0c088b41814068372a1506c352a0d0ab541a5c068301a1d069342a0e3a8d41a1522834fb3d068745a0d76854180d0e8342aa5068b64a0c040241a350a8343809068569a0c048741cd51a835aa1506af05a0d0a0241a1d868345a45060542a0d2f0b41a1406834680906ab0320d0e8541b1d168342a1d060602a0c120241a2d0a835ea75068570a0c04a541a7d0e8301215068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered107 : Covered 35101 35401 :=
  coverBlock (start := 35101) (count := 150) (bits := 0x10e834280906ab45a0d520241a450a8343bc5068501a0d2687418112e8346a1506bb01a0d0ad941a1c08830122d060542a0c0a9141a15568345abd069d01a0d0e854187c388342a1d068d01a0e66a5418110a8301395068546a0e072741a2d0e8301215060354a0d0a9741c2522834380906bd42a0d1a8741a162e837fa75069101a0d168541a1c148342809060343a0de20241aa50a8349809068545a0d0e0241a34188303a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered108 : Covered 35401 35701 :=
  coverBlock (start := 35401) (count := 150) (bits := 0x13a8342a1d06d97fa0d229f4180d0a83012d5068549a0d1b3541b950e8355a15069d8ea0d0a8d41a2d2e8343ccd060b42a0e2a8741a1406837080906040820d268541a1d5e8342809061043a0d16ab41a7d0a8364a4d06850220d0e024180c068301215060645a0d0a914180c068346c0d068742a0c0a9741a150e8348a35069367a0d3a854180d768342a2d060b0220d2e874180d0a8345b1d06850220c04eb41a1d228301a15061a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered109 : Covered 35701 36001 :=
  coverBlock (start := 35701) (count := 150) (bits := 0x188342809069143a0c048b418110a8346809068501a0d0ea941c74148373a1506ff69a0d0a0241a4d4a8301245068742a0c1f1541a150e8301009068b49a0d228541ad40c8342a75060446a0c048741a5d0a830122d068564a0c060241a1c208345a1506f143a0d0abb418317a8303009060342a0d0e8d41a15168352a1d06d301a0d5e8541a2c148342809068701a0d3ee741a350a8301009068585a0d2e8b41b1d1a8343a150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered110 : Covered 36001 36301 :=
  coverBlock (start := 36001) (count := 150) (bits := 0x68342809068b81a0d1a87418150a834980906850220dca8d41a1c068361a15061143a0d0a934180d228345a75060a42a0d0e0241a1552835aa1d06910320c048541b85168342af506875da0d3a0241a2d0a8301295068557a0d8e0241a5c068343a1506a949a0d0a8741810068367a35060442a0d171741a14068376aad060443a0c0c854180dd68342a7d068d45a0d0e974180d0a8384a1d068546a0e6a02418240683012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered111 : Covered 36301 36601 :=
  coverBlock (start := 36301) (count := 150) (bits := 0x248342a5d068701a0c0f1d41b3d0a8301235068501a0c070b41a2c0e8343a1506045ea0d0a874181c0883012ed068d42a0d3a8b41a165a8348809060343a0d168541cfc0c8342809060601a0d0e93418150a830221d068545a0d1ad341819228364a15068767a0d0a8d41a5d0e835db65069142a0e2e0241a14088343a2d060352a0d528541a35ce8342809072349a0c0c0241a1d0a8357a45068543a0c069741815168301215069f)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered112 : Covered 36601 36901 :=
  coverBlock (start := 36601) (count := 150) (bits := 0x68342b3d06a50220d0e8d4180d0a8302a1d06859fa0d3a0241c25568301215068745a0d0a0241a350e834b815068b42a0e060241a151a8343a7d06050820c04854181c068342a2d06d30220dc20341a1d0a8345809068543a0c089141bb52e8349a15060d64a0d0a024180d168348a1d060442a0c0e9341a1406835580906870620d4a8541af50e834280906c346a0c048b418150a834380906855aa0d168741a4d3e83012150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered113 : Covered 36901 37201 :=
  coverBlock (start := 36901) (count := 150) (bits := 0xc8342a35060454a0d260241a1d0a830122d068543a0c04c941ad5c28345a15068d01a0d0ac741bae12830121d060342a0d22ab41a1516834b80906874ea0c048541a2d0e8342c0d069372a0d1a04418110a834380d068548a0c048741a7526835ea15060301a0d0a0241a1d2e830148d060942a0d8eaf41a153e830139d060345a0d0e8541a5d1a8342a1d068b02a0c049141aad0a8301009068501a0c0493418110e8346a15060a)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered114 : Covered 37201 37501 :=
  coverBlock (start := 37201) (count := 150) (bits := 0x10e8342819061249a0c04a541a2d0a8343b6506850220d5e8741a35228301215060a4ea0d0a8b41a1d1a8301a5d069142a0d160241a15e2838a80906bd85a0d0e8541a74068342a1d060745a0c04024180d0a8354a35068575a0c040241a950e8391a15060c61a0d0a0241810068343a2d068d42a0db28741a152e8345809060446a0da68541a1d268342809074143a0c052741a5d0a834faed06850220d0e0241a2dfe834ea150607)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered115 : Covered 37501 37801 :=
  coverBlock (start := 37501) (count := 150) (bits := 0x148342a1d06974ea0c040241a950a8375ccd068545a0d7a9141a4d0e8301215068b46a0d0ae141a753e8343b0d060342a0d568741a154a830122d060501a0d1a8541a1d528342b95070b43a0c048d418150a834b809068501a0d0ebd4181116839fa1506910220d0a9d41a2c08834fa4d068742a0c060241a150e83022d506030320c0485418192e8342a45060301a0d1687418150a834680906858ea0d220241a1c1483052150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered116 : Covered 37801 38101 :=
  coverBlock (start := 37801) (count := 150) (bits := 0x13e8342a2d06a943a0c04f141a350a8345809068548a0d0e934180d1a830121506ed0320d0ac941a45168357d05068742a0c093f41a150e8346809060403a0c0c8541a4e468342a3506ab0220c0487418150a8301425068549a0d16bb41a1da68348a15068d43a0d0a9f41c9c06834ec5d060742a0d0e0241a15568302a1d068b03a0d26854181122834280906870220d1acf41c750a830122d068576a0d768d41814068343a1506e7)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered117 : Covered 38101 38401 :=
  coverBlock (start := 38101) (count := 150) (bits := 0x1268342809068d4ba0e0687418110a8302245068546a0db28b41a1c14834fa15069743a0d0a0241830088349809060642a0d0e9d41a1408830221d071545a0c0e8541851ca8342809068748a0da60241b0d0a834ea5d068593a0c0a0741a340c8343a1506a501a0d0a8741a4d1a8345809060542a0e6a0241a1408836480906bb43a0c048541a7d168342809060352a0d0eab41a2d0a8348a1d068561a0c04af418192e835aa150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered118 : Covered 38401 38701 :=
  coverBlock (start := 38401) (count := 150) (bits := 0x68342809068745a0dcaaf418250a830180906854ba0d869d4180c068343a1506910e20d0a8741819268346a2d069742a0c040241a14068345a35060443a0d5e8541aa65a8342a4506070320d0e02418150a8349a1d06850220d22d941a2d6a835da15068746a0d0a9341b850e8385811070942a0d7a8b41a153a8343bb506cf48a0d16854182c06834280906060220d4a8d41a1d0a8301b4d068543a0dcea941bad8e83a0a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered119 : Covered 38701 39001 :=
  coverBlock (start := 38701) (count := 150) (bits := 0x176834280906ff46a0d0e91418110a830121d068557a0c052341811168348a1506874ba0d0a0241a2d0e830100d060342a0e4e8d41a14088343b85069301a0d4a8541aed22834280906af01a0d160641a1d0a83012d5068543a0c06c7418111a8354a15060345a0d0aa541d162e8304a1d068b42a0c06cf41a14088346a45068784a0c088541b4d0e8342a2d060301a0d2293418150a8343809068501a0d3e87418100c8301215068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered120 : Covered 39001 39301 :=
  coverBlock (start := 39001) (count := 150) (bits := 0x11a834280906e548a0e468b41a1d0a8396bad068543a0d16a541a44068346a1506060320d0a024180c06835ea1d060642a0de20241a168a830824d06870520e2a854180d0e8342aad068d5aa0c04024180d0a8343a2d068546a0c08874180dda8345a1506930520d0a0241a1c068301af5060442a0d1a0241a1516830125d06a96ca0d0e8541a2e168342a1d06910220c040241b9d0a834ba7d06850220c0a8b41a350e8349a1506ab)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered121 : Covered 39301 39601 :=
  coverBlock (start := 39301) (count := 150) (bits := 0x10e8342a45068b4fa0d2e0241a4d0a8343809068501a0d1a8741a940e8363a15060649a0d0a8d41a1d3a834580906ab42a0c040241a140883013fd06c948a0d0e8541a35168342a1d069d5ea0d260241a2d0a830239d068501a0c04f141abd0e836ca1506cf01a0d0a8b4181a3a8343a7d060942a0d168741a1408835aa35060a01a0c048541a1c148342a5d069343a0c040241c2d0a8352b0d068501a0d0e024181126834ba150604)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered122 : Covered 39601 39901 :=
  coverBlock (start := 39601) (count := 150) (bits := 0x1228342a1d06f10220c04934180d0a834680906850220d2e0241a2d0e8302215060a0320d0abd4180c068343809069d42a0d528741a156a8301245068d0520d168541a1c068342a7d060d43a0d220241b4d0a837f809068545a0d0ecf4180d868301215068b03a0d0b174180d768301a75068742a0d268d41a150e8301a2d06e10320c048541a44068342a4d069f54a0d3a8741a350a830125d06850220c0b2d41a1d1683012150747)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered123 : Covered 39901 40201 :=
  coverBlock (start := 39901) (count := 150) (bits := 0x17a8342809060443a0d1697418110a8348809068501a0d0e8d41810188349a15070945a0d0ac34181c0883012d5068742a0c049341a150e8301395060957a0c048541c551a8342a2d069173a0c048741aa50a8345a7506854ba0c060241a1c248346a15069f43a0d0a0241831168376a35069742a0d0e0241a1408830121d06c70220d228541b653e8342809068755a0d768b418250a8364809068546a0d173341c9dd68343a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered124 : Covered 40201 40501 :=
  coverBlock (start := 40201) (count := 150) (bits := 0x6834280906930220c048741a450a830122d068555a0c049741a1d268345a1506a543a0d0a034182c06830134d068d42a0d0e9141a15168363a1d069f46a0c048541a2e2a8342abd068752a0e6a02418250a830147506850220d1a8b41ad53e8343a1506bd4ba0d0a8741cb5228354cfd06bb42a0d560241a14068357809069143a0d868541a35fe8342809068b93a0d0e024180d0a830121d068549a0d4b034180d9e834fa150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered125 : Covered 40501 40801 :=
  coverBlock (start := 40501) (count := 150) (bits := 0x1168342a4d068701a0d228d41a2d0a83022ed068501a0c04b541b4c0c8343a15070301a0d0a8741a361683a0aad069342a0d160241a151a8301009060343a0d2e8541a45268342b6506c345a0d0ec941bb50a8346a1d068570a0c0a0241ccd52830121506878ba0d0a91418290e8349a2d060342a0c0aa541a14088343809068d4ea0de28541abc0c8342bad069746a0c04c741a1d0a8301009068543a0c069f41a2d22830121506e5)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered126 : Covered 40801 41101 :=
  coverBlock (start := 40801) (count := 150) (bits := 0x1928342a3506919aa0d0e02418150a8361a1d068545a0d260241af408830221506870520d0aa541b650e8301a45060942a0c049741a16068343a2d060599a0d228541bad56834280906b563a0d1a0241a1d0a834f809068543a0c088d41815168301215071748a0d0b2341a2d26830121d060442a0dce9f41a14068301aa506874ba0c048541a750e8342809060a0220d160241b850a834380906850220c04874180d4a8346a150607)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered127 : Covered 41101 41401 :=
  coverBlock (start := 41101) (count := 150) (bits := 0xc8342a2d060301a0d3a0241a1d0a8345aa5068543a0d760241a340c8396a15060361a0d0a0241a9516834fa1d06cf42a0ddae541a15ce83012f506878ea0d2685418310e8342c5506114ea0c128b418110a8343a35068501a0d168741810148301215060e57a0d0a0241a1db28301009068d42a0d220241a14088301009068b46a0d0e85418559e8342a1d06034ba0c040241a7d0a830222d068548a0d1a02418110e8345a150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered128 : Covered 41401 41701 :=
  coverBlock (start := 41401) (count := 150) (bits := 0x10e8342cb506af0220d920241b1d0a834380906855ea0c048741a5c148301215060646a0d0a9141a1c068375809060442a0c1a0241a14068348809060545a0d0e8541aac068342a1d068ba2a0db28d41a750a835280906850220c04c941aa50e8381a15060a0320d0a0241a34068343abd069142a0c0a8741a151a830124d06c378a0c0c8541a1d16834281d073543a0c049d41a2d0a8346a4506854ba0d0ed34180c068357a150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered129 : Covered 41701 42001 :=
  coverBlock (start := 41701) (count := 150) (bits := 0x148342a1d074745a0c060241a350a834980906854ea0c0602418110e8304a15060348a0d0a9341a5c088343a2d072742a0c048741a14088345809060691a0c048541a1c188342a35071543a0c04a941a4d0a8302809068501a0d0e9141a2d76838ba15068d49a0d0a0241819c28348809068742a0d2e8b41a150e835480906a501a0d16854181c0c8342aad06d376a0d1a87418110a834e809068545a0c068d41a1d6a8399a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered130 : Covered 42001 42301 :=
  coverBlock (start := 42001) (count := 150) (bits := 0x68342809068d43a0c040541b0d0a8354aad068546a0d0e0241a75168369a1506b50620d0b1d41a2c068302009068742a0d1a0241a150e834980906054fa0c0c8541810068342cd5060a8aa0d16874180d0a835ebc5068548a0c049d41a1c088373a1506c943a0d0a9741a451a8363809068b42a0d0e0241a1406834ea1d06060320d2e854180e128342a2d068749a0c0e9141bfd0a8345a3506850220c04024180d568343a1506e1)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered131 : Covered 42301 42601 :=
  coverBlock (start := 42301) (count := 150) (bits := 0x1528342cfd061052a0dc287418110a830200906854fa0d160241a1d22838ea15069343a0d0a0241b1d2e8346b95069142a0d0e0241a1526830121d068b01a0c068541a5dd68342809068701a0c0402418150a830122d068501a0d3e02418122e8343a1506bb46a0d0a87418340a83013b5060542a0c069341a15168302a7d060343a0d1a8541a2c0c8342aa5060348a0d0e8d418150a830121d068501a0dca8b41a453a83012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered132 : Covered 42601 42901 :=
  coverBlock (start := 42601) (count := 150) (bits := 0x68342aed068746a0d270941ad50a8355c8d06850220c089141815928343a15060b0520d0a8741811e2834580906af42a0d3e8d41a152e837f809060543a0c0c8541ccd16834280906930220d0ebd41a2d0a8301a1d06850220d9e0241c5d1a830121506870920d0a8b4180d0e8301809060442a0d160241a14068343809070b63a0c0e8541a953a8342a35060645a0c0c0241a1d0a836cabd068543a0d229341aac068384a15068d)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered133 : Covered 42901 43201 :=
  coverBlock (start := 42901) (count := 150) (bits := 0x11a8342abd060349a0d0e9d418110a834ba1d068548a0c04e741a2c148346a15068799a0d0a0241a450e834ea35060342a0d268b41a14088343b1d060354a0d168541b0d2e8342a4d068d01a0c049141a1d0a8301009068543a0e820241a5d4a8348a15068b01a0d0a0241aa53a8303a1d069342a0d1a0241a156a830122d068770a0c04854182d0e8342809069d61a0c0497418110a8343809068501a0e4e8741a35168375a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered134 : Covered 43201 43501 :=
  coverBlock (start := 43201) (count := 150) (bits := 0x68342a5d071d0220d160341a1d0a834ea45068543a0d1a0241a4c08834ba15060645a0d0a8d41c24068396a1d068b42a0c04d341a14068302809068708a0d568541a350e8342a2d069f48a0dcf0341cfd0a8343b0d06856ca0d268741a44068352a1506070520d0a0241a1d168346a4d069d42a0c04c941a14068378a3506ed03a0d0e854182e6a8342a1d06bd5da0da68b4180d0a8348c2d06850220d169741b3d0e8301215060c)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered135 : Covered 43501 43801 :=
  coverBlock (start := 43501) (count := 150) (bits := 0x10e8342809060301a0c0404418110a8343a2d068575a0c048741815868345a1506919fa0d0ae541a1d92834b809060542a0c16ed41a1516836ca95068d01a0d0e8541a2d3e8342a1d060346a0d5e0241c550a8301009068549a0d228b418150e830121507355aa0d0a0241818088343aed060342a0c0a8741a15528302809060345a0d268541a1d568342b85068b43a0c040241a350a8372a4d068563a0d0e0241ad51a8385a1506a9)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered136 : Covered 43801 44101 :=
  coverBlock (start := 43801) (count := 150) (bits := 0x1168342a1d06060220d1a9141a2d0a83013fd068585a0c088d418150e8348a15060a57a0d0a8b4180c068343809060b42a0d168741a159e834b809069d0920c048541a1d1a8342809061043a0c0c0341bc50a8301b1d06850220d0eb54180e8a8346a15072752a0d0a0241a4d2e8355a2d068742a0c040241a150e8345a4506c949a0c048541a5d7a8342809068d91a0d228741aed0a835aaa5068546a0d3aab41a1e828363a150615)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered137 : Covered 44101 44401 :=
  coverBlock (start := 44101) (count := 150) (bits := 0x13a8342b9d060343a0c040541d1d0a8302235068545a0d0e0241a4418835ea15068b72a0d0aab41b8526837fa5d068742a0d92bb41a150e834fa2d060346a0d8685418280c8342809060301a0c04874181d0a834880906858ba0d1a9f41a1d168357a15061043a0d0a8d41a2c08830480d074142a0d0e0241a1522830121d072301a0d3a8541a34148342b0d068781a0d16a541a4d0a8302009068502a0c071d41a7c0c8343a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered138 : Covered 44401 44701 :=
  coverBlock (start := 44401) (count := 150) (bits := 0x68342a2d06970220c048741aad0a8345a4d06855da0d220241a1c088302215061243a0d0a0241a35168302009060442a0d0e9f41a151a8373a1d069348a0c048541bb4068342a75068754a0c048b41a450a834680906850220d160241814068343a1507530620d0a8741abc06839f809060542a0c1a9141a14068349b3d068b43a0d6a8541cb52e8342809060746a0d0e9341a950a838ea1d06854fa0d560241a5db28345a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered139 : Covered 44701 45001 :=
  coverBlock (start := 44701) (count := 150) (bits := 0x1228342a35068701a0c049f41aa50a8301505068501a0c048b418119e8343a15068d01a0d0a8741ccc088393a75060542a0dc20241a15a6835da45060343a0c068541a940c8342a5d068b01a0d0ef141a7d0a830221d068501a0c068d41badfe834ba15068701a0d0aa94182d0e8345b1d060342a0d5e0241a15268343809060301a0db28541a4516834280906c94ea0dca0241a1d0a8354809068543a0e8ae141af40e8346a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered140 : Covered 45001 45301 :=
  coverBlock (start := 45001) (count := 150) (bits := 0x1c28342809060645a0d0e0241a4d0a8348a1d06850220c052741a354a8301a15068749a0d0a0241a7d0e8354a2d06e742a0d3ab541a1522834380906ab0520d92854180c068342d1d06914fa0d260241a1d0a8391a35068543a0c040241a2c06830321506060320d0b4541b3d56834ba1d068d42a0d868b41a1406835e809068746a0d1685418110e8342809069375a0d3ec941a750a8343a95068545a0d1a8741819268301215068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered141 : Covered 45301 45601 :=
  coverBlock (start := 45301) (count := 150) (bits := 0xc8342bfd060301a0d9e9341a1d0a83a3809068543a0d3a0241811168352a15060446a0d0a0241a2d6a8303a1d069742a0d8e9141a1408839680906870220d1a85418290e8342a9506a949a0d168d41c0d0a8343abd06854ea0c0487418126a830121506b545a0d0a0241a1d22830134d068b42a0d260241a151a834b80906915da0d0e854182d868342a1d06e584a0c0602418110a834580906855ea0c040241bc50e830121506d9)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered142 : Covered 45601 45901 :=
  coverBlock (start := 45601) (count := 150) (bits := 0x10e834281906ed0220d228b41a350a834380906850220d16874180d1a8349a1506074ba0d0a0341a1c068301009060442a0d7a9341a16468346aa5068b4ea0d0e8541a44068342a1d06a502a0c12c34180d0a830122d06858aa0d6a0241a4d0e8345a15068d81a0d0a9141aac068343a5d060442a0c088741a15168348809060776a0c048541a1c068342b1d073f43a0d1a0541abd0a8302b9d068555a0d0e8b4183122835da15069f)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered143 : Covered 45901 46201 :=
  coverBlock (start := 45901) (count := 150) (bits := 0x208342a1d068b01a0c040241af50a8301425068546a0d3ee5418150e830121506044ea0d0a0241c8e828343a4506eb42a0d1a8741a1408830127d060301a0d228541a1d16834280d069743a0d920441a2d0a8301009068554a0d0e9341a367e8301215060448a0d0a8b41c2d1a8399c75068742a0d160241a150e830225d069f01a0d568541a4c0c8342809060345a0c068741b1d0a834ba35068549a0d5e9141a1d3e834ea150745)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered144 : Covered 46201 46501 :=
  coverBlock (start := 46201) (count := 150) (bits := 0x68342a4d061143a0d2eb5418150a830127d068570a0d0e0241a2c06830121506070320d0abb41a75228346af5068742a0c048b41a150e830123506914ba0d16854181d268342b3d06d9a3a0d8e8741c5d0a8301009068545a0e2a0241a1dd68301215068b43a0d0a9d4182806834980906c342a0d0ea941a153e830121d06050320d1a85418124e8342a5d068773a0e068d4180d0a8369809068548a0c04f141a95168343a1506af)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered145 : Covered 46501 46801 :=
  coverBlock (start := 46501) (count := 150) (bits := 0x16a8342b2506c746a0d168741a750a8301009068572a0d260241a1c14830121506ab43a0d0a9141b4c08830124d068b42a0d0e8d41a14088348a1d06b501a0c048541818208342a2d06874ba0c089d41a350a8345815068501a0c0715418111a8343a15069701a0d0a8741bfd16834e809069142a0c060241a154a8346abd060343a0c048541b940c8342a3506036ca0d0e8b41cb50a8349a1d068501a0d173541d041483012150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered146 : Covered 46801 47101 :=
  coverBlock (start := 46801) (count := 150) (bits := 0x11a834280906870220e8a9741ccd0a8373a2d068549a0c040241d4c068343a15060c48a0d0a8741c0d3e835da35060442a0d6a9d41a15168355809060943a0d268541a2dda8342bad068d61a0d0f17418250a834ea1d068546a0d928b4180d8e8393a1506870520d0aab41af50e8348815069742a0d1a0241a165a8343809069345a0c0e854180d5e8342809068b67a0e169f41a1d0a8301009068543a0c040241a340683012150691)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered147 : Covered 47101 47401 :=
  coverBlock (start := 47101) (count := 150) (bits := 0x1168342b4d060301a0d0e0441a2d0a837fa1d068501a0d1a9741818188378a15068701a0d0a8b41a4d0e8352b3d060342a0d160241a14088343809060349a0c068541a340e8342aa5060345a0e2f2741a1d0a8302295068543a0dc20241c55928369a1506034ba0d0a9f41a44088346a1d06ed42a0d520241a153a8345a35068755a0dca85418450e8342af5060301a0c0691418110a8343809068501a0c048741a2c0e8348a150693)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered148 : Covered 47401 47701 :=
  coverBlock (start := 47401) (count := 150) (bits := 0x68342a9506e755a0d520241a1d0a8346b25068543a0c0a024182922834ea15068b0320d0a9341811c2830121d069142a0d5e0341a166a830122d06870520d2e85418110e8342bc5060d46a0c134741a4d0a8343a4506850220e128741815168301215060649a0d0a0241a1c068361809060442a0c048d41a15ce8367d15069d52a0d0e8541a7c068342a1d069748a0d160241a350a83032ad068557a0c0a0241a450e830121506eb)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered149 : Covered 47701 48001 :=
  coverBlock (start := 47701) (count := 150) (bits := 0x10e8342a2d06a557a0d1a02418110a8343809068501a0e8e8741b3c0c8304a15073f01a0d0a0241a1d168348cb5060942a0c049741a14088349d4d06af69a0d0e85418351a8342a1d06038ba0d2e8b418110a8376aed068501a0d160241a7d0e8346a15069101a0d0b0941818088343a35060542a0c168741a158e8301009068b4ba0d4a8541a1e468342a45068d43a0c0402418110a835da2d068546a0d0e0241810148345a150603)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered150 : Covered 48001 48301 :=
  coverBlock (start := 48001) (count := 150) (bits := 0x88342a1d06ab76a0d6a0241a5d0a8301a35068548a0c048b41b250e830121506930320d0b0b41a453a8343811068d42a0d4a8741a1526838e809060445a0c048541a1c068342b0d068b43a0c0491418150a8399b6506854fa0d0ea541bfc068348a15060c0320d0a8d41811928345b9d068742a0c089341a150e8301c0d06055aa0d8e8541a35168342a7506104ba0dd68741a2d0a835580906850220d3e0241a1d52835ea150697)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered151 : Covered 48301 48601 :=
  coverBlock (start := 48301) (count := 150) (bits := 0x12e8342809060443a0d268d41a7d0a8301245068501a0d0ebb41a5d5e8355a15060b0220d0a0241a3408830122d068742a0e173341a150e834580906c701a0c0685418380c8342809069348a0c088741abd0a83468090685a0a0d760241a1d268367a1506a943a0d0a0241840088370a75060342a0d0e8b41a14088372a1d068d0220d168541c254a8342809068746a0d3a02418110a8348a7d068545a0ea693418100c8343a15068b)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered152 : Covered 48601 48901 :=
  coverBlock (start := 48601) (count := 150) (bits := 0x1d68342a35061349a0c048741a950a8301009068581a0c040241a1d168301215068d43a0d0aaf41a2e3a8301811060442a0d0e0241a154a830121d06bb70a0c04854180c068342a4506870220d1602418150a8301275068567a0d228d41814068343a1506d345a0d0a8741b0d6a8378a7d068b42a0d2f3541a15b28301009060543a0d5285418351a8342a2d06060220d0eff41a450a8345a1d06850220c04bd41cb4068346a150687)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered153 : Covered 48901 49201 :=
  coverBlock (start := 48901) (count := 150) (bits := 0x188342809068772a0e128b418150a83028090685a9a0d160241a352e8343a15071d01a0d0a8741b251a8303809060342a0d860241a14088352a75068b43a0e7e8541835228342a7d060685a0d0ec7418250a839aa1d068501a0d260241810148345a15068701a0d0a97418490e830624d068d42a0c060241a15168343a45060346a0d2e8541a2e5a8342809069f01a0d22ed41a1d0a8393bc5068543a0d1a8b41aa5768304a1506cf)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered154 : Covered 49201 49501 :=
  coverBlock (start := 49201) (count := 150) (bits := 0x68342aad068b48a0d0e02418150a835ea1d06850220c049341a440883a2a15068746a0d0a024180d0e8345b25060542a0c040241a15fe8343abd06090520d1a8541a4d168342b8506060220c0c8d41a1d0a8348af5068543a0c0ce74180c068375a15069f8aa0d0a8b41a34068357a1d060542a0d169741a151a830100906874ea0d2685418110e8342809069145a0d2ea941ad50a8343a4d06850220da68741a740683012150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered155 : Covered 49501 49801 :=
  coverBlock (start := 49501) (count := 150) (bits := 0x1268342a45060301a0c04c341a1d0a8363c75068543a0d220241a2d1a8301215060301a0d0aa941d7c088349a1d06d342a0c0e8b41a152e8346809068748a0d1685418410e8342a35060301a0c04b541a450a8343c0d068545a0c0487418113e8301215068b4ea0d0a0241a1de28301505060342a0dca9141a16668355a2d06d949a0d0e8541a74148342a1d060301a0d1aeb418110a8302009068501a0d2e8d41b0d0e834fa1506bb)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem covered156 : Covered 49801 50001 :=
  coverBlock (start := 49801) (count := 100) (bits := 0x124506040320d0e8541c5d2e8342a1d06eb4ea0d22af418150a8345d1d06850220c280241a350e8301215061203a0d0a9341a75168343c2d06a942a0c048741a15a6834f80906b508a0d5e8541a1d92834281d06cf43a0c048b41a4d0a8302a3506850220d0e9f41bb40683012150606)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem certified : Covered 3001 50001 :=
  (combine (combine (combine (combine (combine (combine (combine covered0 covered1) (combine covered2 covered3)) (combine (combine covered4 covered5) (combine covered6 (combine covered7 covered8)))) (combine (combine (combine covered9 covered10) (combine covered11 (combine covered12 covered13))) (combine (combine covered14 covered15) (combine covered16 (combine covered17 covered18))))) (combine (combine (combine (combine covered19 covered20) (combine covered21 (combine covered22 covered23))) (combine (combine covered24 covered25) (combine covered26 (combine covered27 covered28)))) (combine (combine (combine covered29 covered30) (combine covered31 (combine covered32 covered33))) (combine (combine covered34 covered35) (combine covered36 (combine covered37 covered38)))))) (combine (combine (combine (combine (combine covered39 covered40) (combine covered41 covered42)) (combine (combine covered43 covered44) (combine covered45 (combine covered46 covered47)))) (combine (combine (combine covered48 covered49) (combine covered50 (combine covered51 covered52))) (combine (combine covered53 covered54) (combine covered55 (combine covered56 covered57))))) (combine (combine (combine (combine covered58 covered59) (combine covered60 (combine covered61 covered62))) (combine (combine covered63 covered64) (combine covered65 (combine covered66 covered67)))) (combine (combine (combine covered68 covered69) (combine covered70 (combine covered71 covered72))) (combine (combine covered73 covered74) (combine covered75 (combine covered76 covered77))))))) (combine (combine (combine (combine (combine (combine covered78 covered79) (combine covered80 covered81)) (combine (combine covered82 covered83) (combine covered84 (combine covered85 covered86)))) (combine (combine (combine covered87 covered88) (combine covered89 (combine covered90 covered91))) (combine (combine covered92 covered93) (combine covered94 (combine covered95 covered96))))) (combine (combine (combine (combine covered97 covered98) (combine covered99 (combine covered100 covered101))) (combine (combine covered102 covered103) (combine covered104 (combine covered105 covered106)))) (combine (combine (combine covered107 covered108) (combine covered109 (combine covered110 covered111))) (combine (combine covered112 covered113) (combine covered114 (combine covered115 covered116)))))) (combine (combine (combine (combine (combine covered117 covered118) (combine covered119 (combine covered120 covered121))) (combine (combine covered122 covered123) (combine covered124 (combine covered125 covered126)))) (combine (combine (combine covered127 covered128) (combine covered129 (combine covered130 covered131))) (combine (combine covered132 covered133) (combine covered134 (combine covered135 covered136))))) (combine (combine (combine (combine covered137 covered138) (combine covered139 (combine covered140 covered141))) (combine (combine covered142 covered143) (combine covered144 (combine covered145 covered146)))) (combine (combine (combine covered147 covered148) (combine covered149 (combine covered150 covered151))) (combine (combine covered152 covered153) (combine covered154 (combine covered155 covered156))))))))

end A239963Certificate

theorem OMA.solution : OMA.R_oeis_a239963_R1_H2_R1.H1 := by
  intro p hlo hhi hp
  exact A239963Certificate.certified p (by omega) (by omega) hp

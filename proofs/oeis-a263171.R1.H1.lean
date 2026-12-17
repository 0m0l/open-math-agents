import OMAReductions.R_oeis_a263171_R1

/-!
OEIS A263171. Following @goldjoshua81-dev's reduction, certify only the
four primes and the three intervening gaps. The index of the first
prime is its count of smaller primes. Strict increase then identifies
the next three indices without computing any of those counts.
-/

namespace SymmetricGaps

-- The three-digit groups give proper divisors of the odd interior
-- points, starting with the least significant group. Use 2 at even points.
def gap (p q code : ℕ) : Prop :=
  ∀ j ∈ List.range (q-p-1),
    let x := p+1+j
    let d := if x%2 = 0 then 2 else code / 1000^(j/2) % 1000
    1 < d ∧ d < x ∧ x % d = 0

private theorem next (i p q code : ℕ) (hi : Nat.nth Nat.Prime i = p)
    (hpq : p < q) (hq : q.Prime) (h : gap p q code) :
    Nat.nth Nat.Prime (i+1) = q := by
  have mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have he := Nat.nth_count hq
  have hle : i+1 ≤ Nat.count Nat.Prime q := by
    by_contra! hn
    have := mono.monotone (show Nat.count Nat.Prime q ≤ i by omega)
    omega
  let x := Nat.nth Nat.Prime (i+1)
  have hx : p < x := hi ▸ mono (show i < i+1 by omega)
  have hx' : x ≤ q := (mono.monotone hle).trans_eq he
  by_contra! hn
  have hlt : x < q := lt_of_le_of_ne hx' hn
  let j := x-p-1
  have hj := h j (List.mem_range.mpr (by omega))
  rw [show p+1+j=x by omega] at hj
  let d := if x%2 = 0 then 2 else code / 1000^(j/2) % 1000
  change 1 < d ∧ d < x ∧ x % d = 0 at hj
  have hxpr : Nat.Prime x := Nat.prime_nth_prime _
  have := hxpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hj.2.2)
  omega

private theorem quad (n p q r s a b c : ℕ)
    (h : 2 < p ∧ p < q ∧ q < r ∧ r < s ∧ r-q=2*n ∧ q-p=s-r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ha : gap p q a) (hb : gap q r b) (hc : gap r s c) :
    ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) = 2*n ∧
       Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i =
       Nat.nth Nat.Prime (i+3) - Nat.nth Nat.Prime (i+2) := by
  let i := Nat.count Nat.Prime p
  have h0 : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hi : 1 ≤ i := by
    by_contra! hn
    rw [show i = 0 by omega,Nat.nth_prime_zero_eq_two] at h0
    omega
  have h1 := next i p q a h0 h.2.1 hq ha
  have h2 : Nat.nth Nat.Prime (i+2) = r := next (i+1) q r b h1 h.2.2.1 hr hb
  have h3 : Nat.nth Nat.Prime (i+3) = s := next (i+2) r s c h2 h.2.2.2.1 hs hc
  refine ⟨i,hi,?_⟩
  rw [h0,h1,h2,h3]
  exact h.2.2.2.2

end SymmetricGaps
open SymmetricGaps


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a263171_R1.H1 := by
  intro n hn hN
  interval_cases n
  · apply quad 1 7 11 13 17 3 0 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 2 5 7 11 13 0 3 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 3 251 257 263 269 3011 3007 3005 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 4 353 359 367 373 3005 5003019 7003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 5 137 139 149 151 0 3005011003 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 6 2393 2399 2411 2417 3005 3029005003007 3019 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 7 109 113 127 131 3 5003011007003005 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 8 1931 1933 1949 1951 0 3005029003007013003 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 9 1753 1759 1777 1783 7003 5003007029003005041003 13003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 10 883 887 907 911 3 5003017029003005019003007 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 11 3733 3739 3761 3767 37003 3013005003011023003005019003 3053 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 12 7351 7369 7393 7411 53003037017003007005003 19003083005003011047003005073003 31003005011003007013003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 13 12007 12011 12037 12041 3 5003053023003005011003007061003041 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 14 2969 2971 2999 3001 0 3005041003007029003019011003013005003 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 15 8887 8893 8923 8929 17003 11003037005003007059003005029003011007003 79003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 16 27697 27701 27733 27737 3 11003007005003019053003005007003011103003013 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 17 1321 1327 1361 1367 5003 3023005003007019003005017003013007003031011003 3029 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 18 22811 22817 22853 22859 3007 3073011003053007003041005003017037003005029003019 3005 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 19 38377 38393 38431 38447 3013023003131007003 83003005007003103041003107071003193005003011019003005 3037013003007005003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 20 62987 62989 63029 63031 0 3005019003011029003061013003007005003251073003005007003 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 21 183823 183829 183871 183877 7003 7003005019003013053003037113003157005003007023003005013003 5003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 22 15679 15683 15727 15731 3 5003079011003005019003023113003041007003011005003013029003005 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 23 124001 124021 124067 124087 7003005019003269013003011 3097007003131005003019017003005163003023071003007031003073005003 5003167127003005053003011 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 24 180563 180569 180617 180623 3005 3109179003007005003313059003005007003419011003013089003359005003053 3023 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 25 45887 45893 45943 45949 3109 7003071005003023013003005019003047017003007031003029005003197007003005 11003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 26 48677 48679 48731 48733 0 3007005003083011003005007003067053003113031003011005003023181003005089003 0 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 27 100847 100853 100907 100913 3007 3011023003163005003007233003005079003281007003149019003013005003017011003005 3019 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 28 178693 178697 178753 178757 3 43003037005003047011003005019003367029003313017003007005003013173003005007003083 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 29 152993 153001 153059 153067 7003005 3005041003013031003011007003043005003199137003005013003023017003007053003019005003 5003269 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 30 557087 557093 557153 557159 3013 3041191003131013003007005003467023003005007003029011003061149003017005003031019003005 3005 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 31 34057 34061 34123 34127 3 149003109005003007023003005067003013007003103073003089005003173053003005013003007011003023 3 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 32 367949 367957 368021 368029 5003043 3013005003007379003005229003017007003071013003151005003029053003005019003007227003047011003 11003023 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 33 294551 294563 294629 294641 3017019003007 3005007003013101003011029003023005003151067003005013003097059003223007003271005003107011003005 3007005003037 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 34 134507 134513 134581 134587 3031 59003005023003037053003011007003239005003197157003005083003019013003007029003023005003017007003005 5003 <;> first | (unfold gap; decide +kernel) | norm_num
  · apply quad 35 173357 173359 173429 173431 0 3005061003037017003019007003013005003059317003005011003041083003007013003281005003011007003005053003 0 <;> first | (unfold gap; decide +kernel) | norm_num

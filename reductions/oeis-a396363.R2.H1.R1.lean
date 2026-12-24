import OMAReductions.R_oeis_a396363_R2

/-!
# Binary and ternary suffixes via omitted residues

Charles L. Hohn, OEIS A396363. We seek k matching digits before 4^k.
Write the desired number as W(3) + 3^k h for a binary word W. Each extra
digit adds either zero or 3^i - 2^i to its discrepancy modulo 2^k.
This is the quotient formulation discussed by @PythonProgrammer77 and
@wzwzwz9394. The bounds below concern all residue classes simultaneously.

The first estimate asks for density at a single intermediate length. The
second bounds how much of the exceptional set can intersect its next
translate, only while the exceptional set is neither very large nor small.
No bounds on the last k/5 positions are required. Their contributions
are provably distinct, which suffices to find an actual lift.

The finite interval uses the published 101–120 table of @strantalis and
newly computed 121–160 examples. Prior checks through 135 and 140 were
reported by @sunidhiashtekar and @PythonProgrammer77. The search splits
positions 1 through k-1 into eight lists and matches partial sums of
(2^i - 3^i)/3^k modulo 2^k. Only the resulting integers are needed here.
-/

namespace OMA.R_oeis_a396363_R2_H1_R1
open Finset OMA.S_oeis_a396363
open scoped Classical

/-- At the starting length, at most one residue in 256 is missing. -/
def H1 : Prop := ∀ k : ℕ, 160 < k →
  let C := fun i : ℕ => (univ : Finset (ZMod (2^k))).filter fun z =>
    ¬ ∃ w : List ℕ, w.length = i ∧ (∀ d ∈ w, d < 2) ∧
      ∃ h : ℕ, 1 ≤ h ∧ 3^k * (h+1) ≤ 4^k ∧
        ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) + 3^k * h - (Nat.ofDigits (2 : ℕ) w : ℕ) = z
  256 * (C (k-k/5-k/8)).card ≤ 2^k

/-- Small correlation of the missing set at the next digit shift. -/
def H2 : Prop := ∀ k : ℕ, 160 < k →
  let C := fun i : ℕ => (univ : Finset (ZMod (2^k))).filter fun z =>
    ¬ ∃ w : List ℕ, w.length = i ∧ (∀ d ∈ w, d < 2) ∧
      ∃ h : ℕ, 1 ≤ h ∧ 3^k * (h+1) ≤ 4^k ∧
        ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) + 3^k * h - (Nat.ofDigits (2 : ℕ) w : ℕ) = z
  let s := k-k/5-k/8
  ∀ i, s ≤ i → i < s + k/8 → 2^(k/5) ≤ (C i).card → 256 * (C i).card ≤ 2^k →
    128 * ((C i).filter fun z => z - (3^i - 2^i) ∈ C i).card ≤ (C i).card

/-- After d extra binary digits either the exceptional set is already small,
or it has decreased by a factor of at least 128 at every stage. -/
lemma shrink (k : ℕ) (s : ℕ) (C : ℕ → Finset (ZMod (2^k)))
    (start : 256 * (C s).card ≤ 2^k)
    (step : ∀ i, s ≤ i → i < s + k/8 →
      C (i+1) ⊆ (C i).filter fun z => z - (3^i - 2^i) ∈ C i)
    (overlap : ∀ i, s ≤ i → i < s + k/8 → 2^(k/5) ≤ (C i).card →
      256 * (C i).card ≤ 2^k →
      128 * ((C i).filter fun z => z - (3^i - 2^i) ∈ C i).card ≤ (C i).card) :
    (C (s + k/8)).card < 2^(k/5) := by
  have bound (d : ℕ) (hd : d ≤ k/8) : (C (s+d)).card < 2^(k/5) ∨
      2^(8+7*d) * (C (s+d)).card ≤ 2^k := by
    induction d with
    | zero => exact Or.inr start
    | succ d ih =>
      have hi : s + d < s + k/8 := by omega
      have sub := step (s+d) (by omega) hi
      rcases ih (by omega) with done | b
      · exact Or.inl (lt_of_le_of_lt (card_le_card (sub.trans (filter_subset _ _))) done)
      by_cases few : (C (s+d)).card < 2^(k/5)
      · exact Or.inl (lt_of_le_of_lt (card_le_card (sub.trans (filter_subset _ _))) few)
      have sm : 256 * (C (s+d)).card ≤ 2^k := by
        refine le_trans (Nat.mul_le_mul_right _ ?_) b
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 8+7*d by omega)
      have small := overlap (s+d) (by omega) hi (le_of_not_gt few) sm
      right
      rw [show 8 + 7*(d+1) = 8+7*d+7 by omega, pow_add, mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 128 (card_le_card sub)).trans small)) b
  rcases bound (k/8) le_rfl with h | h
  · exact h
  by_contra! many
  have cmp := (Nat.mul_le_mul_left _ many).trans h
  rw [← pow_add] at cmp
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < 8+7*(k/8)+k/5 by omega)).not_ge cmp

/-- Each word on the last j positions specifies a different required residue.
Reduction modulo 2^s removes the binary contribution. Since 3 is odd, we can
cancel the ternary multiplier, leaving the actual ternary word. -/
lemma suffix_injection (k s j : ℕ) (sk : s ≤ k) (span : 2*j ≤ s) :
    Function.Injective (fun f : Fin j → Fin 2 =>
      let v := List.ofFn fun i => (f i).val
      ((2^s * Nat.ofDigits 2 v - 3^s * Nat.ofDigits 3 v) : ZMod (2^k))) := by
  let word := fun f : Fin j → Fin 2 => List.ofFn fun i => (f i).val
  have len (f) : (word f).length = j := List.length_ofFn
  have valid (f) : ∀ d ∈ word f, d < 3 := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact (f i).isLt.trans (by decide)
  have lt (f) : Nat.ofDigits 3 (word f) < 2^s := by
    have lo := Nat.ofDigits_lt_base_pow_length (by decide) (valid f)
    rw [len] at lo
    refine lo.trans_le ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) span
  intro f g h
  have he : (((2^s * Nat.ofDigits 2 (word f) + 3^s * Nat.ofDigits 3 (word g) : ℕ)) : ZMod (2^k)) =
      ((2^s * Nat.ofDigits 2 (word g) + 3^s * Nat.ofDigits 3 (word f) : ℕ) : ZMod (2^k)) := by
    push_cast
    change ((2^s * Nat.ofDigits 2 (word f) - 3^s * Nat.ofDigits 3 (word f)) : ZMod (2^k)) =
      2^s * Nat.ofDigits 2 (word g) - 3^s * Nat.ofDigits 3 (word g) at h
    linear_combination h
  have hs := Nat.ModEq.of_dvd (pow_dvd_pow 2 sk) ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs
  have zero : (2 : ZMod (2^s))^s = 0 := by exact_mod_cast ZMod.natCast_self (2^s)
  push_cast at hc
  simp only [zero, zero_mul, zero_add] at hc
  have he' : 3^s * Nat.ofDigits 3 (word g) ≡ 3^s * Nat.ofDigits 3 (word f) [MOD 2^s] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hc
  have dec := he'.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow s s)
  have eq := Nat.injOn_ofDigits (by decide : 1 < 3) j
    (show word f ∈ {v : List ℕ | v.length = j ∧ ∀ x ∈ v, x < 3} from ⟨len f,valid f⟩)
    (show word g ∈ {v : List ℕ | v.length = j ∧ ∀ x ∈ v, x < 3} from ⟨len g,valid g⟩)
    (dec.symm.eq_of_lt_of_lt (lt f) (lt g))
  exact funext fun i => Fin.ext (congrFun (List.ofFn_injective eq) i)

/-- A low word whose ternary lift has the right binary remainder gives the
actual matching digits, including any leading zeroes in the word. -/
lemma matching {k h : ℕ} {w : List ℕ} (hw : w.length = k)
    (valid : ∀ x ∈ w, x < 2) (pos : 1 ≤ h) (small : 3^k * (h+1) ≤ 4^k)
    (eq : ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) + 3^k * h = (Nat.ofDigits (2 : ℕ) w : ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m 2 3 k := by
  let m := Nat.ofDigits 3 w + 3^k * h
  have v3 : ∀ x ∈ w, x < 3 := fun x hx => (valid x hx).trans (by decide)
  have bd3 := Nat.ofDigits_lt_base_pow_length (by decide) v3
  have bd2 := Nat.ofDigits_lt_base_pow_length (by decide) valid
  rw [hw] at bd3 bd2
  have big : 3^k ≤ m := by
    exact le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_add_left _ _)
  have get (b : ℕ) (hb : 1 < b) (le : b ≤ 3) (v : ∀ x ∈ w, x < b)
      (rem : m % b^k = Nat.ofDigits b w) :
      k ≤ (Nat.digits b m).length ∧ (Nat.digits b m).take k = w := by
    have len : k ≤ (Nat.digits b m).length := by
      have t := (Nat.lt_digits_length_iff hb m).mpr
        (((Nat.pow_le_pow_left le k).trans big) : b^k ≤ m)
      omega
    refine ⟨len,Nat.injOn_ofDigits hb k ?_ ⟨hw,v⟩ ?_⟩
    · exact ⟨by simp [List.length_take,Nat.min_eq_left len],
        fun x hx => Nat.digits_lt_base hb (List.mem_of_mem_take hx)⟩
    · exact (Nat.self_mod_pow_eq_ofDigits_take _ _ hb).symm.trans rem
  have eq2 : m ≡ Nat.ofDigits 2 w [MOD 2^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp [m]
    push_cast at eq ⊢
    exact eq
  obtain ⟨l2,h2⟩ := get 2 (by decide) (by decide) valid (Eq.trans eq2 (Nat.mod_eq_of_lt bd2))
  obtain ⟨l3,h3⟩ := get 3 (by decide) le_rfl v3 (by
    dsimp [m]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bd3])
  refine ⟨m,lt_of_lt_of_le (by positivity) big,?_,by decide,by decide,l2,l3,h2.trans h3.symm⟩
  dsimp [m]
  rw [Nat.mul_add, Nat.mul_one] at small
  omega

set_option maxHeartbeats 1400000 in
lemma long_words (dense : H1) (overlap : H2) (k : ℕ) (hk : 160 < k) :
    ∃ m : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m 2 3 k := by
  let j := k/5
  let s := k-j-k/8
  let C := fun i : ℕ => (univ : Finset (ZMod (2^k))).filter fun z =>
    ¬ ∃ w : List ℕ, w.length = i ∧ (∀ d ∈ w, d < 2) ∧
      ∃ h : ℕ, 1 ≤ h ∧ 3^k * (h+1) ≤ 4^k ∧
        ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) + 3^k * h - (Nat.ofDigits (2 : ℕ) w : ℕ) = z
  have insert (i : ℕ) : C (i+1) ⊆ (C i).filter fun z => z - (3^i - 2^i) ∈ C i := by
    intro z hz
    have no := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · rintro ⟨w,hw,v,h,hp,hs,e⟩
      apply no
      refine ⟨w++[0],by simp [hw],?_,h,hp,hs,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact v x hx
        · simp at hx
          omega
      · simpa only [Nat.ofDigits_append_zero] using e
    · rintro ⟨w,hw,v,h,hp,hs,e⟩
      apply no
      refine ⟨w++[1],by simp [hw],?_,h,hp,hs,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact v x hx
        · simp at hx
          omega
      · simp only [Nat.ofDigits_append, Nat.ofDigits_singleton, hw, mul_one, Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat]
        linear_combination e
  have stop : s + k/8 = k-j := by unfold s j; omega
  have small := shrink k s C (dense k hk) (fun i _ _ => insert i) (overlap k hk)
  rw [stop] at small
  let word := fun f : Fin j → Fin 2 => List.ofFn fun i => (f i).val
  let req := fun f : Fin j → Fin 2 =>
    (2 : ZMod (2^k))^(k-j) * Nat.ofDigits 2 (word f) - 3^(k-j) * Nat.ofDigits 3 (word f)
  have ex : ∃ f, req f ∉ C (k-j) := by
    by_contra! every
    have inj : Function.Injective req := suffix_injection k (k-j) j (by omega) (by unfold j; omega)
    have count := card_le_card_of_injOn (s := univ) (t := C (k-j)) req (fun f _ => every f) inj.injOn
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at count
    exact small.not_ge count
  obtain ⟨f,hf⟩ := ex
  have yes := mt (fun h => mem_filter.mpr ⟨mem_univ _,h⟩) hf
  obtain ⟨w,len,v,h,hp,hs,e⟩ := not_not.mp yes
  refine matching (k := k) (w := w ++ word f) ?_ ?_ hp hs ?_
  · simp only [List.length_append, len, word, List.length_ofFn]
    unfold j
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact v x hx
    · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
      exact (f a).isLt
  · dsimp [req] at e
    rw [Nat.ofDigits_append, Nat.ofDigits_append, len]
    push_cast at e ⊢
    linear_combination e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/053af2e671fbf6ba7d6d06e7d1954e33c1755ea3/reductions/oeis-a396363.R1.H2.R1.lean (via LTS Wiki)
-- The first 20 entries below are from that table. The others were found independently.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma interval (k : ℕ) (lo : 101 ≤ k) (hi : k ≤ 160) :
    ∃ m : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m 2 3 k := by
  let ws : List ℕ := [
    1010078240586282490330588436295262786633583793351614062109580,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    70928499310835240287897294516599550963963837659676984654007976,
    4760630751685478219521109054639976080930321759693223193222661604,
    4760630751685478219521109054639976080930321759693223193222661604,
    17317414048205786077110970235915986985836669190722287010817794464,
    17317414048205786077110970235915986985836669190722287010817794464,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    3251538455230094409007352026990917932532531975937440668625817081018418724,
    24760539365585135639531885303381348199893624998766236425508783505146581426,
    88332675355000927604702732488267155014405406697550829224816969807383201632,
    210309106363993592959637131829333644061375647434775880281757001832563362652,
    137413074392443610015607805492981205058827263857628221917483378783657221224,
    6118909877092106382450314800476436846239591750839211693931874945133887850780,
    5406482040686404149479967666562190041065241580336877359185927336378679882724,
    8503895830396629839053759450871348049637698601154676918542949005468782669134,
    342001387876147652970615672308887101368145419539109850351352951796602977561318,
    342004965310181397557930696931306706311333748207240734821501745690200073344178,
    2950732782570119225342328422734817333372647014422882819152195537504657210179096,
    28882036644815411577293402375791020942753928688468819394144446674085997233901198,
    50514783838737739093394529944954997979112914388081575988925120821932443289194840,
    350865399485443524013040873425297500388911295434329857677024357997603259517947190,
    1312311695770498794927342233373171292234760932910328532787980433305318649003456208,
    505972750628740097417001783021092413690284685959557530184441429767946463162300144,
    18355345716308959471538424397432414717378301282229009363677046633776287655925475812,
    103688440101504680701598880942597814947764040785642321235302060268590371432676378424,
    66299354553180253779022250544316107180466902361611281010340081594480747910196797076,
    1286657699768455167349008109508132887146275277983203644351612475869698856999556879488,
    3375858155934840283775540090722335429951217386548338337090132751656071092179173881360,
    26843162542519188085724918795678759506249288061023668845427460607381692466612085342750,
    52903551959166799925102791880486499614099785646864974483145207995684111306142372086008,
    284467386899999098422662828981973288904581561628529416515807683491145724821548218242130,
    1396452760536714700032946047621263743181042525493529955659350604580751027583738075950978,
    4783739699316134039947997295534408118788130896009990126334374889414797892950362234006196,
    30630812555168152095471006204194596475846202587277607061250604326367603956957393787167564,
    857721077430255308131354229046573590173493701545815346975074521587868997134386280510668,
    2088943572411544938189587246085131340716291690857433085668033527498614907732672224482358,
    1687461875431875114501739502574316382903264297568596511974166356375102890956436201351220850,
    2370394416291467749009744152107403691379308958437406772331331642185570272487616162635523802,
    31641317427412441535846055779583322264237310568717520683995073648166351921844262347837706294,
    79226347122208673783713825931078108664917268690091333043278805711009475084287007678855890082,
    307964049750008262264059743618936940281908211774732429199997939880745038199064242310527163234,
    939515289346199329186681572864132427095656871304692845122887553362272487490131880607197534476,
    444028369952539451562715683633868614812967527663864079075924540168687225663173186229381041682,
    25189170862217703718013908987701915799417270376660434392911512490726934294904875417081978291840,
    57225748873579154541947053342491416304848586232706370794112281683887773381484061999516271020008,
    255415607915891454514637054551969062540495374913827526169138380969120382887522188431348009248306,
    1363459050534685351192948466843676581694488956184603563814083907140806129452418505494532688883282]
  let test := fun i : ℕ =>
    let n := ws[i]?.getD 0
    let j := 101+i
    decide (0 < n ∧ n < 4^j ∧ j ≤ (Nat.digits 2 n).length ∧
      j ≤ (Nat.digits 3 n).length ∧ (Nat.digits 2 n).take j = (Nat.digits 3 n).take j)
  have all : (List.range 60).all test = true := by
    unfold test ws
    decide +kernel
  have passed := List.all_eq_true.mp all (k-101) (List.mem_range.mpr (by omega))
  dsimp only [test] at passed
  rw [show 101+(k-101) = k by omega] at passed
  obtain ⟨p,b,l,u,h⟩ := of_decide_eq_true passed
  exact ⟨_,p,b,by decide,by decide,l,u,h⟩

theorem main : H1 → H2 → OMA.R_oeis_a396363_R2.H1 := by
  intro dense overlap k lo
  obtain ⟨m,p,b,h⟩ : ∃ m : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m 2 3 k := by
    rcases le_or_gt k 160 with hk | hk
    · exact interval k lo hk
    · exact long_words dense overlap k hk
  exact ⟨m,2,3,p,b,h⟩

end OMA.R_oeis_a396363_R2_H1_R1

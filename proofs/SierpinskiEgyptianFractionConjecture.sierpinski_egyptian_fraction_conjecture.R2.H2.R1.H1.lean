import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1
import Mathlib.Tactic.Tauto

/-! Weighted divisors for every surviving integer between 10^15 and 10^17.
The bit-sieve and prefix soundness adapt the accepted finite R2.H1 proof,
Git blob 1c112edc1f5d3a5e5fbb61d2c9ce14f8a6f30292. The kernel checks each
residue bitmap and the divisibility tests for 859 explicit Type I families. -/

namespace SierpinskiOriginalResidueFamilies

abbrev Family := Nat × Nat × Nat

def certifiedAt (period residue : Nat) (t : Family) : Bool :=
  let a := t.1
  let d := t.2.1
  let f := t.2.2
  decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    5*a*d ∣ 278460*period ∧ 5*a*d ∣ 278460*residue+1+f)

def valid (period mask : Nat) (families : List Family) : Bool :=
  (List.range period).all (fun residue =>
    mask.testBit residue || families.any (certifiedAt period residue))

theorem lift {k period mask : Nat} {families : List Family} (positive : 0<period)
    (certificate : valid period mask families = true)
    (occupied : mask.testBit (k%period) = false) :
    ∃ t ∈ families, 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
      5*t.1*t.2.1 ∣ 278460*k+1+t.2.2 := by
  change (List.range period).all (fun r => mask.testBit r || families.any (certifiedAt period r)) = true at certificate
  have hit := List.all_eq_true.mp certificate (k%period) (List.mem_range.mpr (Nat.mod_lt _ positive))
  change (mask.testBit (k%period) || families.any (certifiedAt period (k%period))) = true at hit
  rw [occupied, Bool.false_or] at hit
  obtain ⟨⟨a,d,f⟩,hm,pass⟩ := List.any_eq_true.mp hit
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    5*a*d ∣ 278460*period ∧ 5*a*d ∣ 278460*(k%period)+1+f) = true at pass
  obtain ⟨ha,hd,hf,hdiv,⟨u,hu⟩,⟨v,hv⟩⟩ := of_decide_eq_true pass
  refine ⟨(a,d,f),hm,ha,hd,hf,hdiv,⟨v+u*(k/period),?_⟩⟩
  change 278460*k+1+f = (5*a*d)*(v+u*(k/period))
  calc
    278460*k+1+f = 278460*(k%period+period*(k/period))+1+f := by rw [Nat.mod_add_div]
    _ = (278460*(k%period)+1+f)+(278460*period)*(k/period) := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    _ = (5*a*d)*(v+u*(k/period)) := by
      rw [hv,hu]
      simp only [Nat.mul_add,Nat.mul_assoc]

def families3850 : List Family := [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(15,5,29),(15,5,194),(25,2,19),(25,2,329),(44,2,19),(49,11,34),(1,110,19),(44,2,1019),(1,110,29),(110,1,129),(325,1,4094),(110,1,469),(325,1,129),(50,6,419),(50,6,179),(49,11,3884)]

def mask3850 : Nat := 0x2850108409080a14802102421204200942808481080050a00108101004210042048424084010050101001080a14042102420284000840108481080210a021004210142800400484010a40108121090010048140424084202840008409000a14002100421204200942808401084050a021081210142800420404240040128501080210802100401024002052008409084810802502021204210142808420084050a4010810100021004a140424084200050100409080a14802102021204000940008481084050a021080210142900420484200840128101090010808140421004202842008409004810000108021204210142808400484050a4010812109021004a140424004002850108409080210800102401204200842808480084050202100121014210042008424084010850108021080a14042002420005200040908481080250a021204010140000420484050a4010802101021004a140420084202850108409080814002102421204200942800401004010802108121010290040048404084012850109021080a14042100420285200840908001080050a00120421004280842048405024010010109021004a100424084002850108401080a14802102421004200140808481084050a02108001014010042048424084000840101021

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3850 : valid 3850 mask3850 families3850 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3850 : ((List.range 3850).filter (fun r => !mask3850.testBit r)).length = 3198 := by decide +kernel

def families1936 : List Family := [(44,2,19),(32,2,539),(32,2,19),(44,2,1019),(11,33,134),(11,33,149),(88,2,299),(88,2,259),(121,1,294),(121,1,249),(11,22,29),(11,22,459),(121,6,299),(121,6,1469)]

def mask1936 : Nat := 0xd55f3f57fb5d1f57f55fff55ff5fd75ffd1ff75d7e4fd55b7f57ff5d5f47fd5fcf55fe5f475ffd5ff75d7f5fd55f7f47ff5d5f13fd5eff55ff5fd75bfd5ff35d7f1fd15f7f57ff5d5f57fd5fff51ff5fd74cfd5fb75d7f5fd55e7f57fc5d5f47f45fff55ff5fd75ffd5ff75c7f5fd55b3f57ef5d5f57fd5fbf55ff1fd75bfd1ff7557f5fd55f7f57ff5d1f57fd5ecf55fb5fd75ffd5fe75d7f4fd55e7f47ff5d5f57fd5fff55ff5fc75ffd5fb35d7e5fd55f7f57fb5d5f53fd5fbf51ff5f575ffd5ff75d7f5fd15f7f57ec5d5f17fd5fff55fe5fd75cfd5fe7547f5fd55f7f57ff5d5f57fc5fff55fb1fd74ffd5ff75d7f1f

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked1936 : valid 1936 mask1936 families1936 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count1936 : ((List.range 1936).filter (fun r => !mask1936.testBit r)).length = 516 := by decide +kernel

def families3875 : List Family := [(5,1,14),(5,1,9),(15,5,29),(15,5,194),(25,2,19),(25,2,329),(31,15,974),(31,15,74),(325,1,4094),(125,1,449),(325,1,129),(125,1,174),(50,6,419),(50,6,179),(310,1,29),(310,1,16569),(75,15,854)]

def mask3875 : Nat := 0x425024010852109429004a1480250a4212812108429080a1484250a400285210940908421484250a421205200942908480084210a4212852109429004a048425024210812109429084a1480250a4212810108429084a1404250a401285210940908421480250a4212852009429084a0484210a4212852101429004a148405024210852109429084a1480240a4212812108021084a1484250a40128521094090842148425024212852009429084a0484210a0210852109428004a148425024210852109429004a1480250a4012812108429084a1484250a400285210940908021484250a421285200942908480484210a4212042109429004a148425024210812109429084a0480250a4212812108429084a1404210a401285010940908421484250a4212852009429084a0480210a4212852109429004a148405024210852101429084a1480250a4212812108029084a1484240840128521094090842148425024212852009409084a0484210a42128521094280042148425020210852109429084a1480250a4012812108429004a1484250a401285210940908021484250a4202852009429084a0484210a42120521094290048108425024210852109429084a0480250a4212812108429084a1484250a401285010840908421404250a4212852009429

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem checked3875 : valid 3875 mask3875 families3875 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
theorem count3875 : ((List.range 3875).filter (fun r => !mask3875.testBit r)).length = 2938 := by decide +kernel

def survives (k : Nat) : Bool :=
  mask3850.testBit (k%3850) && mask1936.testBit (k%1936) && mask3875.testBit (k%3875)

theorem covered_or_survives (k : Nat) :
    (∃ a d f : Nat, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ 278460*k+1+f) ∨
    survives k = true := by
  by_cases h0 : mask3850.testBit (k%3850) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<3850) checked3850 h0
    exact Or.inl ⟨a,d,f,properties⟩
  by_cases h1 : mask1936.testBit (k%1936) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<1936) checked1936 h1
    exact Or.inl ⟨a,d,f,properties⟩
  by_cases h2 : mask3875.testBit (k%3875) = false
  · obtain ⟨⟨a,d,f⟩,_,properties⟩ := lift (by decide : 0<3875) checked3875 h2
    exact Or.inl ⟨a,d,f,properties⟩
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  exact Or.inr (by simp [survives, yes h0, yes h1, yes h2])

end SierpinskiOriginalResidueFamilies

namespace SierpinskiBitmapRange17

def fastBit (m i : ℕ) : Bool := decide (m / 2^i % 2 = 1)

lemma fastBit_eq (m i : ℕ) : fastBit m i = m.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm


lemma periodic_bit {q mask stride K r B : ℕ} (hq : 0 < q) (hqK : q ≤ K)
    (hperiod : B >>> q = B % 2^(K-q))
    (hlow : ∀ i : ℕ, i < q → B.testBit i = mask.testBit ((r+(stride%q)*i)%q)) :
    ∀ i : ℕ, i < K → B.testBit i = mask.testBit ((r+stride*i)%q) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall : i < q
    · rw [hlow i hsmall]
      congr 1
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    · have hqi : q ≤ i := by omega
      have hdec : i-q < i := by omega
      have hb : B.testBit i = B.testBit (i-q) := by
        have h := congrArg (fun v : ℕ => v.testBit (i-q)) hperiod
        simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le hqi,
          Nat.testBit_mod_two_pow, show decide (i-q < K-q) = true by simp [show i-q < K-q by omega],
          Bool.true_and] using h
      rw [hb, ih (i-q) hdec (by omega)]
      congr 1
      have he : r+stride*i = r+stride*(i-q)+q*stride := by
        calc
          r+stride*i = r+stride*((i-q)+q) := by rw [Nat.sub_add_cancel hqi]
          _ = r+stride*(i-q)+q*stride := by ring
      rw [he, Nat.add_mul_mod_self_left]

lemma periodic_for_residue {q mask stride K r B t : ℕ}
    (hq : 0 < q) (hqK : q ≤ K) (ht : t < K)
    (hperiod : B >>> q = B % 2^(K-q))
    (hlow : ∀ i : ℕ, i < q → B.testBit i = mask.testBit ((r%q+(stride%q)*i)%q)) :
    B.testBit t = mask.testBit ((r+stride*t)%q) := by
  rw [periodic_bit hq hqK hperiod hlow t ht]
  congr 1
  simp only [Nat.add_mod, Nat.mod_mod]

def bitMask : List ℕ → ℕ
  | [] => 0
  | i::is => (1 <<< i) ||| bitMask is

lemma bitMask_spec (xs : List ℕ) (i : ℕ) : (bitMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitMask]
  | cons a xs ih =>
    rw [bitMask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def intersection : List ℕ → ℕ → ℕ
  | [], cap => cap
  | b::bs, cap => if cap = 0 then 0 else intersection bs (b &&& cap)

lemma intersection_bit {bs : List ℕ} {cap i : ℕ} (hc : cap.testBit i = true)
    (hb : ∀ b ∈ bs, b.testBit i = true) :
    (intersection bs cap).testBit i = true := by
  induction bs generalizing cap with
  | nil => exact hc
  | cons b bs ih =>
    have hnonzero : cap ≠ 0 := by
      intro h
      simp [h] at hc
    rw [intersection, if_neg hnonzero]
    apply ih
    · simp only [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hb b (by simp), hc⟩
    · intro a ha
      exact hb a (by simp [ha])

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

structure BasisPattern where
  q : ℕ
  mask : ℕ
  inv : ℕ
  basis : ℕ

def basisRow (_M W : ℕ) (e : BasisPattern) (r : ℕ) : ℕ :=
  (e.basis / 2^((e.inv*r)%e.q)) % 2^W

def basisValid (M W : ℕ) (e : BasisPattern) : Bool :=
  decide (0<e.q ∧ e.q≤W ∧ (M*e.inv)%e.q=1 ∧
    e.basis >>> e.q = e.basis % (1 <<< W)) &&
  (List.range e.q).all (fun i =>
    decide (e.basis.testBit i = e.mask.testBit (((M%e.q)*i)%e.q)))

lemma basisRow_sound {M W : ℕ} {e : BasisPattern}
    (hv : basisValid M W e = true) {r t : ℕ} (ht : t<W) :
    (basisRow M W e r).testBit t = e.mask.testBit ((r+M*t)%e.q) := by
  have h := Bool.and_eq_true_iff.mp hv
  have hp : 0<e.q ∧ e.q≤W ∧ (M*e.inv)%e.q=1 ∧
      e.basis >>> e.q = e.basis % (1 <<< W) := of_decide_eq_true h.1
  let d := (e.inv*r)%e.q
  have hd : d<e.q := Nat.mod_lt _ hp.1
  have hperiod : e.basis >>> e.q = e.basis % 2^((W+e.q)-e.q) := by
    simpa only [Nat.add_sub_cancel,Nat.shiftLeft_eq,one_mul] using hp.2.2.2
  have hlow : ∀ i : ℕ, i<e.q →
      e.basis.testBit i = e.mask.testBit ((0+(M%e.q)*i)%e.q) := by
    intro i hi
    simpa only [Nat.zero_add] using
      (of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)))
  have hb := periodic_bit hp.1 (show e.q≤W+e.q by omega) hperiod hlow
    (d+t) (show d+t<W+e.q by omega)
  have hinv : (M*d)%e.q = r%e.q := by
    dsimp [d]
    calc
      (M*((e.inv*r)%e.q))%e.q = ((M*e.inv)*r)%e.q := by
        simp only [Nat.mul_mod,Nat.mod_mod,Nat.mul_assoc]
      _ = r%e.q := by rw [Nat.mul_mod,hp.2.2.1]; simp
  have hr : (basisRow M W e r).testBit t = e.basis.testBit (d+t) := by
    simp only [basisRow,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,ht,decide_true,Bool.true_and,d]
  rw [hr,hb]
  congr 1
  calc
    (0+M*(d+t))%e.q = ((M*d)%e.q+(M*t)%e.q)%e.q := by
      rw [Nat.zero_add,Nat.mul_add,Nat.add_mod]
    _ = (r%e.q+(M*t)%e.q)%e.q := by rw [hinv]
    _ = (r+M*t)%e.q := (Nat.add_mod r (M*t) e.q).symm

end SierpinskiBitmapRange17



namespace SierpinskiFiniteRange17

private def families : List (ℕ × ℕ × ℕ) :=
  [(5,1,14),(5,1,9),(49,1,174),(49,1,69),(15,5,29),(15,5,194),(25,2,19),(35,19,104),(25,2,329),(44,2,19),(31,15,974),(32,2,539),(31,15,74),(49,11,34),(95,1,69),(95,1,654),(8,73,39),(32,2,19),(5,74,29),(1,110,19),(44,2,1019),(11,33,134),(1,110,29),(110,1,129),(11,33,149),(59,10,699),(35,43,944),(88,2,299),(8,73,599),(325,1,4094),(125,1,449),(10,82,79),(110,1,469),(5,74,319),(325,1,129),(10,82,519),(125,1,174),(11,94,639),(67,30,749),(50,6,419),(67,90,4499),(50,6,179),(27,67,89),(1,262,69),(1,139,29),(88,2,259),(5,97,129),(19,94,2459),(32,58,79),(1,191,239),(44,47,5759),(44,59,30059),(1,239,299),(1,211,24),(131,1,9),(11,55,354),(73,5,4594),(10,73,529),(131,1,54),(131,1,6129),(1,137,49),(40,67,479),(131,1,14),(131,1,454),(1,131,164),(370,1,2749),(131,1,9534),(1,139,174),(131,1,189),(53,5,74),(121,1,294),(5,97,94),(131,1,1589),(121,1,249),(53,5,949),(139,1,9),(81,59,314),(1,131,4),(149,1,14),(139,1,1789),(124,2,179),(1,137,14),(1,151,84),(149,1,12334),(184,2,17819),(1,139,24),(370,1,249),(1,379,4),(1,151,54),(139,1,10734),(124,2,859),(157,1,13694),(1,163,24),(139,1,54),(157,1,334),(149,1,9),(163,1,9489),(163,1,14),(1,139,4),(1,151,4),(55,41,2074),(157,1,9),(149,1,7929),(157,1,369),(1,359,449),(1,151,9),(1,167,4),(1,163,34),(1,163,204),(1,151,14),(1,167,19),(167,1,549),(167,1,15494),(1,151,189),(167,1,254),(173,1,294),(167,1,9),(173,1,49),(341,1,5334),(184,2,19),(173,1,3054),(55,67,624),(1,167,44),(181,1,69),(1,163,4),(1,179,4),(191,1,129),(1,262,19),(19,71,199),(1,167,209),(173,1,509),(37,94,4629),(61,19,1339),(341,1,109),(1,223,9),(298,1,89),(193,1,54),(1,193,69),(173,1,10689),(11,22,29),(1,223,4),(193,1,20694),(1,179,14),(1,179,64),(173,1,14),(1,191,4),(11,22,459),(83,58,549),(139,2,19),(1,211,44),(1,199,4),(310,1,29),(1,223,279),(191,1,14),(1,211,264),(1,193,14),(139,2,10169),(1,197,29),(193,1,3449),(211,1,1494),(415,1,174),(191,1,1414),(211,1,894),(341,1,254),(223,1,29),(191,1,13029),(1,197,34),(31,67,114),(310,1,16569),(211,1,24734),(1,683,244),(193,1,9),(1,211,4),(223,1,174),(229,1,14),(241,1,10014),(239,1,31734),(37,37,7449),(211,1,149),(1,179,224),(1,661,174),(257,1,9),(2,151,159),(341,1,2289),(233,1,19389),(319,1,414),(1,227,284),(211,1,249),(227,1,3734),(239,1,9),(229,1,29134),(229,1,18729),(1,227,4),(239,1,2214),(1,271,4),(181,1,2374),(1,263,329),(233,1,14),(239,1,5289),(274,1,41709),(1,223,124),(257,1,36694),(302,1,6609),(257,1,23589),(319,1,1229),(223,1,8574),(241,1,29),(227,1,69),(233,1,3934),(8,541,4439),(274,1,9),(1,199,249),(233,1,69),(1,263,94),(239,1,369),(239,1,54),(239,1,774),(229,1,9),(269,1,3849),(223,1,1429),(253,2,33689),(49,11,3884),(1,277,154),(302,1,69),(1,241,9),(271,1,49),(241,1,174),(1,239,4),(1,283,59),(298,1,4989),(415,1,4949),(271,1,14),(211,1,9),(313,1,749),(1,277,99),(2,151,19),(1,263,4),(1,263,14),(283,1,44494),(271,1,294),(1,271,339),(1,283,4),(1,277,9),(415,1,49),(257,1,14),(3,131,44),(293,1,47694),(239,1,129),(271,1,7494),(277,1,129),(1,251,4),(1,307,64),(1,251,314),(281,1,174),(271,1,26229),(1,307,384),(95,5,3049),(97,5,349),(241,1,1669),(1,277,14),(95,5,74),(269,1,94),(331,1,14),(1,281,19),(311,1,53734),(193,2,419),(382,1,1329),(1,313,9),(1,281,74),(1,283,354),(1,382,39),(317,1,35889),(293,1,54),(293,1,9),(317,1,10254),(1,451,24),(386,1,29),(317,1,14),(199,2,2849),(293,1,7949),(1,313,174),(1,358,199),(281,1,29),(382,1,549),(283,1,9),(277,1,2974),(411,1,854),(179,2,49),(59,10,249),(313,1,214),(485,1,574),(253,2,19),(415,1,17574),(317,1,49),(1,311,4),(1,307,4),(41,11,364),(281,1,2269),(1,241,134),(337,1,9),(1,358,9),(2,193,39),(386,1,25689),(485,1,2049),(191,2,4099),(394,1,11249),(313,1,14),(193,2,889),(1,283,24),(281,1,13614),(346,1,66509),(199,2,139),(382,1,81069),(411,1,989),(1,313,54),(3,131,134),(179,2,6539),(346,1,9),(1,417,14),(313,1,109),(335,2,499),(317,1,294),(311,1,9),(1,501,179),(313,1,2289),(359,1,4809),(317,1,1709),(1,394,9),(1,347,4),(97,5,674),(335,2,2249),(313,1,34989),(271,1,1249),(471,1,14),(211,2,299),(311,1,134),(1,367,9),(1,307,24),(11,41,79),(313,1,4494),(23,23,454),(1,382,49),(517,1,24749),(401,1,14889),(1,347,124),(517,1,54),(1,313,29),(1,331,9),(431,1,1094),(409,1,92934),(422,1,8169),(41,11,254),(373,1,9),(191,2,89),(23,23,134),(1,347,14),(319,2,259),(1,394,219),(409,1,15489),(1,359,4),(359,1,14),(365,1,69),(1,331,4),(199,2,1529),(1,331,24),(1,458,79),(1,331,69),(347,1,66894),(5,73,169),(1,367,54),(1,347,434),(1,311,389),(1,331,184),(401,1,709),(454,1,129),(382,1,9),(373,1,14),(1,417,149),(355,1,54),(313,1,654),(2,227,19),(373,1,77294),(471,1,79229),(311,1,3609),(199,2,259),(359,1,134),(389,1,94),(1,367,4),(526,1,9),(1,331,414),(397,1,174),(319,2,3929),(457,1,3174),(467,1,22254),(337,1,63094),(331,1,39129),(1,479,4),(457,1,94),(422,1,389),(394,1,69),(347,1,11149),(526,1,369),(454,1,9),(1,401,59),(359,1,46029),(359,1,469),(1,421,234),(502,1,2069),(1,501,14),(502,1,609),(422,1,109),(551,1,94),(401,1,1134),(211,2,1489),(347,1,54),(383,1,52389),(409,1,54),(502,1,29),(1,367,459),(409,1,9),(1,383,4),(1,367,34),(2,193,99),(359,1,1374),(298,2,46739),(1,431,49),(422,1,2289),(463,1,19849),(1,419,4),(1,519,59),(2,233,59),(121,6,299),(1,379,474),(401,1,14),(1,349,194),(1,349,9),(383,1,81494),(593,1,14),(526,1,20049),(1,431,44),(449,1,7814),(1,383,479),(457,1,329),(1,443,554),(814,1,17529),(397,1,27174),(53,11,4544),(454,1,114509),(1,421,54),(1,379,24),(383,1,14),(509,1,9),(537,1,2534),(439,1,14),(1,466,9),(397,1,14),(373,1,49689),(5,73,54),(11,41,314),(526,1,489),(278,2,13099),(5,107,44),(431,1,849),(1,543,194),(779,1,189),(4,157,79),(1,538,69),(579,1,134),(457,1,1974),(950,1,369),(1,466,259),(419,1,9),(542,1,29),(1,519,44),(401,1,4254),(563,1,2174),(443,1,854),(502,1,43449),(278,2,59),(1,431,539),(1,467,584),(19,43,1584),(359,1,2814),(745,1,15949),(463,1,9),(397,1,1294),(509,1,69),(565,1,32574),(1,439,244),(1,367,204),(241,2,209),(457,1,15134),(1,543,14),(347,1,9),(499,1,88929),(397,1,609),(1,487,84),(397,1,56289),(1,431,14),(5,127,49),(2,227,239),(257,2,299),(401,1,54),(421,1,3489),(1,587,4),(397,1,29),(597,1,14),(241,2,19),(706,1,9),(562,1,49),(415,1,294),(1185,1,9374),(579,1,12509),(1,502,279),(713,1,18969),(4,157,159),(2,307,69),(523,1,97689),(849,1,14189),(562,1,9),(786,1,9389),(73,5,29),(1,457,254),(1,538,39),(463,1,119094),(597,1,127289),(849,1,257429),(479,1,1454),(241,2,30569),(626,1,15189),(491,1,133934),(463,1,15534),(509,1,23989),(1,538,9),(1,389,14),(401,1,89334),(457,1,14),(127,5,74),(41,19,144),(1,419,524),(1,458,29),(583,1,13174),(526,1,3749),(19,43,144),(526,1,153709),(457,1,69),(421,1,254),(565,1,49),(467,1,14),(337,2,59),(463,1,69),(542,1,50649),(1,577,74),(713,1,134),(293,2,409),(1,643,804),(35,19,1119),(1,499,104),(571,1,694),(1,491,4),(449,1,129),(293,2,2099),(1,566,149),(491,1,9),(526,2,19),(2,271,139),(761,1,6174),(19,43,924),(95,10,729),(1,487,29),(5,127,324),(121,6,1469),(2,271,39),(503,1,14214),(673,1,1929),(779,1,349),(509,1,14),(571,1,54),(634,1,223309),(191,7,34),(563,1,54),(157,5,2249),(1,545,94),(499,1,9),(137,6,3779),(797,1,909),(761,1,9),(1,809,289),(1,499,24),(1,566,19),(607,1,204694),(1,907,189),(149,7,34),(1,898,499),(499,1,14),(706,1,2169),(643,1,229694),(19,43,539),(710,1,69),(454,1,7989),(541,1,104529),(1,431,4),(845,1,3054),(509,1,1449),(681,1,89),(131,5,29),(241,2,2779),(499,1,138334),(127,5,5449),(779,1,43974),(757,1,214),(535,1,129),(457,1,529),(950,1,12229),(995,1,174),(1,1047,374),(4,271,219),(526,1,2829),(1,421,39),(503,1,2369),(509,1,143934),(503,1,309),(562,1,32229),(3,274,59),(409,2,34139),(535,1,11094),(491,1,334),(1,545,29),(1,487,174),(283,2,4739),(739,1,94),(647,1,12029),(779,1,69),(269,2,1169),(509,1,149),(311,2,49),(687,1,1769),(1,691,864),(1,563,44),(41,19,1109),(1,691,384),(859,1,1869),(643,1,9),(569,1,115629),(641,1,69),(845,1,1169),(571,1,30189),(681,1,26054),(1,669,239),(1,641,14),(5,107,19),(758,1,49),(503,1,4094),(807,1,21854),(7,131,944),(467,1,3709),(569,1,14),(967,1,654),(257,2,2209),(1,571,204),(1,719,4),(821,1,5534),(1,719,899),(137,6,149),(1,563,64),(1,538,299),(1,571,34),(1,487,14),(1,613,219),(725,2,8099),(277,2,49),(807,1,149),(1,379,79),(1,737,194),(786,1,329),(2,349,179),(761,1,469),(2,233,79),(1,955,24),(709,1,14),(1126,1,89),(1875,1,117974),(1,467,4),(821,1,609),(2,466,39),(1,739,44),(577,1,17709),(1,934,519),(1,463,579),(538,2,2299),(773,1,2694),(1,727,9),(779,1,16054),(1169,1,174),(1,883,64),(1,879,14),(1153,1,69),(1439,1,7454),(1,751,939),(458,2,259),(6,173,149),(1069,1,14),(933,1,310889),(31,37,34),(514,2,59),(859,1,329),(601,1,3174),(1,647,4),(1,694,89),(2,778,39),(1,571,14),(53,11,34),(75,15,854),(922,1,472269),(489,2,59),(1,753,269),(1,739,24),(1,599,14),(201,5,74),(1335,1,974),(1,661,19),(1,911,34),(626,1,7869),(1561,1,69),(633,2,12179),(1,463,4),(671,1,41689),(1367,1,5789),(482,2,179),(191,6,37739),(1,1151,4),(941,1,491934),(2237,1,2469),(113,10,6449),(1,661,29),(1,571,84),(557,1,6774),(83,11,34),(41,29,134),(895,1,369),(878,1,4149),(671,1,54),(1,1231,9),(859,1,49),(1153,1,2949),(4,271,99),(1121,1,1854),(61,19,3399),(1,811,24),(1,613,14),(61,22,4599),(671,1,23949),(881,1,2049),(1,947,1184),(431,2,97769),(1,1897,34),(687,1,1334),(733,1,1134),(617,1,35249),(877,1,414),(1,879,314),(1,727,4),(467,1,294),(761,1,59094),(113,10,99),(967,1,7149),(1,971,1214),(59,23,34),(4,394,399),(43,31,419),(1,607,44),(971,1,214),(1,907,54),(1,887,4),(613,1,1929),(489,2,40529),(1646,1,669),(6,157,479),(11,139,384),(733,1,8694),(1111,1,32654),(661,1,242734),(1447,1,10174),(617,1,211494),(1,571,24),(11,73,34),(647,1,29),(3,394,119),(601,1,569),(886,1,109),(723,1,186689),(157,6,25499),(1,619,774),(193,5,449),(785,1,12374),(571,1,181134),(617,1,5454),(1294,1,76809),(814,1,189),(1,1117,294),(386,2,78419),(1130,1,42849),(1283,1,14),(367,2,1729),(758,1,58629),(277,2,15659),(1096,2,46379),(626,1,249),(79,10,129),(61,22,219),(1059,2,6449),(1202,1,49),(1,727,404),(7,163,384),(563,1,729),(929,1,308229),(614,1,38469),(1006,1,49),(1,862,479),(773,1,6654),(2,379,19),(131,5,14794),(107,10,249),(1,787,4),(95,10,619),(1,1123,624),(719,1,184629),(743,1,306694),(4,223,19),(725,2,649),(556,2,299),(1346,1,4509),(958,1,249),(452,2,1859),(1297,1,62769),(677,1,163689),(4,223,939),(1,669,14),(1059,1,400529),(785,1,249),(1,934,9),(1006,1,609),(562,2,1859),(31,37,5229),(958,1,18429),(157,5,274),(538,2,1259),(2369,1,209409),(1,431,154),(1129,1,14),(557,1,1374),(61,19,429),(691,1,170529),(1,1523,34),(4,191,259),(1427,1,9),(1,1502,259),(778,1,6189),(1,1061,14)]

private def validFamily (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1)

private def fits (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (5*t.1*t.2.1 ∣ n+t.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem all_valid : families.all validFamily = true := by decide +kernel

def good (n : ℕ) : Bool := decide (n = 1) || families.any (fits n)

private def familyBank : Array (ℕ × ℕ × ℕ) := families.toArray

def ownerHit (n id : ℕ) : Bool :=
  if n=1 then true else
    if h : id < familyBank.size then fits n familyBank[id] else false

theorem ownerHit_sound {n id : ℕ} (ok : ownerHit n id = true) : good n = true := by
  by_cases unit : n=1
  · simp [good,unit]
  · by_cases range : id < familyBank.size
    · have fit : fits n familyBank[id] = true := by simpa [ownerHit,unit,range] using ok
      have member : familyBank[id] ∈ families := by
        simp [familyBank]
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (List.any_eq_true.mpr ⟨_,member,fit⟩)
    · simp [ownerHit,unit,range] at ok

def masks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366),(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def passes (tests : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  tests.all (fun v => v.2.testBit (n % v.1))


lemma good_prime {n : ℕ} (hp : n.Prime) (hg : good n = true) :
    ∃ a d f : ℕ, 0 < a ∧ 0 < d ∧ 0 < f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ n+f := by
  have h : n = 1 ∨ families.any (fits n) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  rcases h with h | h
  · exact (hp.ne_one h).elim
  · obtain ⟨⟨a,d,f⟩, mem, hm⟩ := List.any_eq_true.mp h
    have hv := List.all_eq_true.mp all_valid (a,d,f) mem
    change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1) = true at hv
    change decide (5*a*d ∣ n+f) = true at hm
    obtain ⟨ha,hd,hf,hfac⟩ := of_decide_eq_true hv
    exact ⟨a,d,f,ha,hd,hf,hfac,of_decide_eq_true hm⟩

private theorem sub3850 : SierpinskiOriginalResidueFamilies.families3850.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub1936 : SierpinskiOriginalResidueFamilies.families1936.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem sub3875 : SierpinskiOriginalResidueFamilies.families3875.all (fun t => decide (t ∈ families)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem true_of_mask_zero {k Q M : ℕ} {ts : List SierpinskiOriginalResidueFamilies.Family} (hq : 0<Q)
    (valid : SierpinskiOriginalResidueFamilies.valid Q M ts = true)
    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :
    good (278460*k+1) = true := by
  obtain ⟨t,hm,_,_,_,_,hf⟩ := SierpinskiOriginalResidueFamilies.lift hq valid zero
  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)
  change (decide (278460*k+1 = 1) || families.any (fits (278460*k+1))) = true
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩

theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : SierpinskiOriginalResidueFamilies.survives k = true := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
  have h0 : SierpinskiOriginalResidueFamilies.mask3850.testBit (k%3850) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3850) SierpinskiOriginalResidueFamilies.checked3850 sub3850 z))
  have h1 : SierpinskiOriginalResidueFamilies.mask1936.testBit (k%1936) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<1936) SierpinskiOriginalResidueFamilies.checked1936 sub1936 z))
  have h2 : SierpinskiOriginalResidueFamilies.mask3875.testBit (k%3875) = true :=
    yes (fun z => bad (true_of_mask_zero (by decide : 0<3875) SierpinskiOriginalResidueFamilies.checked3875 sub3875 z))
  simp [SierpinskiOriginalResidueFamilies.survives,h0,h1,h2]
end SierpinskiFiniteRange17
namespace SierpinskiBitmapRange17

def stride : ℕ := 8952879122460
def bound : ℕ := 100000000000000000
def width : ℕ := 11264

def pat47 : BasisPattern := ⟨47,18835637523434,7,0x2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4c9785e4a55a992f0bc94ab5325e1792956a64bc2f252ad4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid47 : basisValid stride width pat47 = true := by decide +kernel

def pat11 : BasisPattern := ⟨11,1594,5,0x27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a4f49e93d27a⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid11 : basisValid stride width pat11 = true := by decide +kernel

def pat89 : BasisPattern := ⟨89,46407209737292398989844478,27,0x17b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a8325b3cfe57b33b44d77454192d9e7f2bd99da26bba2a0c96cf3f95ecced135dd15064b679fcaf667689aee8a⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid89 : basisValid stride width pat89 = true := by decide +kernel

def pat37 : BasisPattern := ⟨37,12048781294,7,0xa575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852bafc7b4295d7e3da14aebf1ed0a575f8f6852ba⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid37 : basisValid stride width pat37 = true := by decide +kernel

def pat31 : BasisPattern := ⟨31,1916651182,12,0xf0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0dfd171e1bfa2e3c37f45c786fe8b8f0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid31 : basisValid stride width pat31 = true := by decide +kernel

def pat67 : BasisPattern := ⟨67,3660145826484698782,4,0x3f156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e2ac2ebb60fc17eefc5585d76c1f82fddf8ab0baed83f05fbbf156175db07e0bf77e⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid67 : basisValid stride width pat67 = true := by decide +kernel

def pat41 : BasisPattern := ⟨41,1867241186814,34,0x1f897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0afdf897c6857efc4be342bf7e25f1a15fbf12f8d0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid41 : basisValid stride width pat41 = true := by decide +kernel

def pat83 : BasisPattern := ⟨83,1257535800131598351022014,70,0x72af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656daf71e2de55edf7b44cadb5ee3c5bcabdbef68995b6bdc78b7957b7ded132b6d7b8f16f2af6fbda2656da⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid83 : basisValid stride width pat83 = true := by decide +kernel

def pat53 : BasisPattern := ⟨53,1235138021096878,12,0xacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffdab16aceab3ffed58b567559fff6ac5ab3aacfffb562d59d567ffda⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid53 : basisValid stride width pat53 = true := by decide +kernel

def pat73 : BasisPattern := ⟨73,801827491959699061758,62,0x16eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8fabfbdd9a6f716eb547d5fdeecd37b8b75aa3eafef7669bdc5bad51f57f7bb34dee2dd6a8⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid73 : basisValid stride width pat73 = true := by decide +kernel

def pat97 : BasisPattern := ⟨97,13273208295288282532824480766,24,0x1fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfdef4e370fbde86d93db4ffdfef7a71b87def436c9eda7feff7bd38dc3ef7a1b64f6d3ff7fbde9c6e1f7bd0db27b69ffbfde⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid97 : basisValid stride width pat97 = true := by decide +kernel

def pat107 : BasisPattern := ⟨107,1534246092520493449164376367102,8,0x7ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f804fe3ebef6fef57cfe33fff6bf009fc7d7dedfdeaf9fc67ffed7e013f8fafbdbfbd5f3f8cfffdafc027f1f5f7b7f7abe7f19fffb5f8⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid107 : basisValid stride width pat107 = true := by decide +kernel

def pat127 : BasisPattern := ⟨127,4624538610445492180189527913733283838,36,0x275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7efd2f3feeac9d77af7e73e4fed8eff6fdfa5e7fdd593aef5efce7c9fdb1dfedfbf4bcffbab275debdf9cf93fb63bfdbf7e979ff7564ebbd7bf39f27f6c77fb7e⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid127 : basisValid stride width pat127 = true := by decide +kernel

def pat103 : BasisPattern := ⟨103,216860567636961622674791858174,61,0x3fbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06f5fd9ffbaa7efdd6dfdeb55e0debfb3ff754fdfbadbfbd6abc1bd7f67feea9fbf75b7f7ad57837afecffdd53f7eeb6fef5aaf06⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid103 : basisValid stride width pat103 = true := by decide +kernel

def pat109 : BasisPattern := ⟨109,131160268505048864256579317530622,95,0x1e6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f5837feb95e9dfcfff3fdf37ad9fac1bff5caf4efe7ff9fef9bd6cfd60dffae57a77f3ffcff7cdeb67eb06ffd72bd3bf9ffe7fbe6f5b3f58⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid109 : basisValid stride width pat109 = true := by decide +kernel

def pat101 : BasisPattern := ⟨101,2182831581441917915888233737982,46,0x67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fbaffb7d7f5a3bd33e73bffe2fdd7fdbebfad1de99f39dfff17eebfedf5fd68ef4cf9cefff8bf75ff6fafeb477a67ce77ffc5fba⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid101 : basisValid stride width pat101 = true := by decide +kernel

def pat61 : BasisPattern := ⟨61,2273613226524528638,42,0x1df5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fadb66ff7d7df78fd6db37fbebefbc7eb6d9bfdf5f7de3f5b6cdfefafbef1fa⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid61 : basisValid stride width pat61 = true := by decide +kernel

def pat113 : BasisPattern := ⟨113,2086600993532990144149029168045694,107,0xf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34ffdf7d75d78eefdffbf3d6bfb71a7fefbebaebc777effdf9eb5fdb8d3ff7df5d75e3bbf7fefcf5afedc69ffbefaebaf1ddfbff7e7ad7f6e34⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid113 : basisValid stride width pat113 = true := by decide +kernel

def pat79 : BasisPattern := ⟨79,90262783041439694060286,28,0x6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6bdd1f7ef6fddf6b7afed7ba3efdedfbbed6f5fdaf747dfbdbf77dadebfb5ee8fbf7b7eefb5bd7f6⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid79 : basisValid stride width pat79 = true := by decide +kernel

def pat71 : BasisPattern := ⟨71,1904538357533391683582,56,0x3fdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc7dcb7bbfdff9fddbb8fb96f77fbff3fbb771f72deeff7fe7f76ee3ee5bddfeffcfeeddc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid71 : basisValid stride width pat71 = true := by decide +kernel

def tables : List BasisPattern := [pat47,pat11,pat89,pat37,pat31,pat67,pat41,pat83,pat53,pat73,pat97,pat107,pat127,pat103,pat109,pat101,pat61,pat113,pat79,pat71]

lemma tables_valid : tables.all (basisValid stride width) = true := by
  simp only [tables,List.all_cons,List.all_nil,valid47,valid11,valid89,valid37,valid31,valid67,valid41,valid83,valid53,valid73,valid97,valid107,valid127,valid103,valid109,valid101,valid61,valid113,valid79,valid71,Bool.true_and]

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

private def screen3850 : BasisPattern := ⟨3850,SierpinskiOriginalResidueFamilies.mask3850,151,
  (10440103880185943046544594580312890046264657546318385101086208982676948897880389824987983228541769706507601554837257431797743246145931523772611819355566832476538492709258877783545740202864138098697071127740218289878347709737185406405520966644400981314225907870876619292324372859007071099034747220700968819613269589212669801279705050214225364691165787062462596000782682974162767076856446180549150269880263601908138600544910166675054753206939434846810140833976453820069429613868080170182539508640493545259340332323501988057540656894553777467543456613265098628618413782108928929143666774612227824511014772792751603410479482442636880645552724338453816447859377445685959143419910812863928150786657379077529048158142678752269721251302420491139575785082576167544267986010445435669670601988842407257028556388420315769266987592884477776197999302187521220215707425502198610412601791577375031538725329143206124439510176243509402083632169378870847612556743647124947761680303010925668746971177593060756366431127655589791255734781377115552759340452258776715637092601392122311864889634583571426796702422865892183949065963797122389824058257334715608231461980232431294219273 * ((2^15400-1) / (2^3850-1))) % 2^15114⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3850 : basisValid 32151401 width screen3850 = true := by decide +kernel

private def screen1936 : BasisPattern := ⟨1936,SierpinskiOriginalResidueFamilies.mask1936,1625,
  (2285325155171654306883557053173448936328267684623598678309461933889859608248810845006755584315198149312239748012505807330425722391637032342872910052297012791598559088888627936196183134605870671791017660763082481166386626273673335261828517919228689379731024768094384040913087174408376339567017756641759232420786922107945755413191079700634569440549644328669401157524933401760983465155977643382299354076095910161190697738299667147833745390594984587270024549015199321183225301652361431594429362341133118342974753192354282905377826502884097261384657110037140336592682692316540296589433215 * ((2^13552-1) / (2^1936-1))) % 2^13200⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid1936 : basisValid 32151401 width screen1936 = true := by decide +kernel

private def screen3875 : BasisPattern := ⟨3875,SierpinskiOriginalResidueFamilies.mask3875,2851,
  (10034650649676661246153271688360144853549963634738712228894169158319946914509843848960788231995494648482638376119802533866120330938569395054892570691682646941849525651244296206782632611024530168294105756422259782028141581972972821887525093165839809489795268618078115260457566836979938208091190059091957105453620064820134724315312980824001234340804439578969532919978062671167026594772613764047874867035399252149250743768558326128657779238169448991166071144463762460247014307335048954508887408885061047426736557510900916474852113142141190485616081267485895560096840861628933606911809239621267409998210243673909443081737722033014579280738123540352182446478847426630451389321266888271423277952381546063295425523745473788841483663849402672103946066780007154198724024746640839505306726417209818490307957723482231822510596759285941618917592415244022865688700606340423476756150043847405879970228149463004120777983424301023539039749697984954268036277636448758833292745904381332481492704043326858265347407119840423027384382849247784109820309161031103021082499566367443314109791974641794059925009917167632234498291074380227124568388111156333200606290720897361360762859746788393 * ((2^15500-1) / (2^3875-1))) % 2^15139⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
private theorem screenValid3875 : basisValid 32151401 width screen3875 = true := by decide +kernel

private def screens : List BasisPattern := [screen3850,screen1936,screen3875]

private def screenPairs : List (ℕ × ℕ) := [(3850,SierpinskiOriginalResidueFamilies.mask3850),(1936,SierpinskiOriginalResidueFamilies.mask1936),(3875,SierpinskiOriginalResidueFamilies.mask3875)]

private theorem screens_pairs : screens.map (fun e => (e.q,e.mask)) = screenPairs := by rfl

private theorem screens_valid : screens.all (basisValid 32151401 width) = true := by
  simp only [screens,List.all_cons,List.all_nil,screenValid3850,screenValid1936,screenValid3875,Bool.true_and]

private def basisRowFast (W : ℕ) (e : BasisPattern) (r : ℕ) : ℕ :=
  (e.basis >>> ((e.inv*r)%e.q)) &&& ((1 <<< W)-1)

private theorem basisRowFast_eq (M W : ℕ) (e : BasisPattern) (r : ℕ) :
    basisRowFast W e r = basisRow M W e r := by
  simp only [basisRowFast,basisRow,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

private def screenRows (r : ℕ) : List ℕ :=
  if r%278460=1 then screens.map (fun e => basisRowFast width e (r/278460)) else []

def bitmap (r : ℕ) : ℕ :=
  intersection ((tables.map (fun e => basisRowFast width e r)) ++ screenRows r)
    ((1 <<< ((bound-r)/stride+1))-1)

/-- Read the highest set bit, then remove it. The finite comparison in
`verified` checks the enumerated list against the whole original bitmap. -/
def seekTop (bits : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | steps+1, acc =>
    let trial := acc + (1 <<< steps)
    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial

private def collectPositions : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits =>
    if bits=0 then [] else
    let i := seekTop bits 14 0
    i :: collectPositions fuel (bits % 2^i)

def positions (r : ℕ) : List ℕ := collectPositions 4 (bitmap r)

private def displacements : Array ℕ := #[
  0x1010004040001406069000110100000002000460004e02400004040c80100801004130000d00c030000200c01000020242902c080880c004030c81a01001014000044e008000001206002000000080100004000000000102005000020cc0202c090202302c08000000181400c00014080145300806048020101403c03000090080103c05018010980801005004110000501c00000000080e000110100000804,
  0x180001807004020000501c2704008004000140102c0b0000109c0000400000030000000c0000c0001c1e000020380300405020030540402005000000100400004000040102f0040103c02008110001402c030141b00000000020040e0080000c010001b0285713002000060000000c080844f0007505c0501816024310200100000068000040101c040000304c000140f000010000502c000140300c0100026,
  0x700c0001802034000a40c0040300402000070382a00002010410180300800018210200c0385e08c0504402024000140a0f05201800020010140203c0806c0e000000502e004180040302c050340201c00008000b00d0000003c0701c000040b020000043401c060004208c0005407000020740b00000040270042300406058030240700027004020302103402108000040501007000e8004010000000000,
  0x17000190000400403008060000300c0705420004030600801c030000001407028250441f020010080005800000010000b00c0800c070181309c0100806000030300006400000020280603805000000306e004500580305c140000406005000070500407c0c040290a8090000c288000044d0000300002010090040001c13018070201c04c000140001c120000113c0006c0100003004010080202c0a00008,
  0x34030100400004000000040018800000000000909c010040b00016138000000200407024000141e0141800804000130040f0ac71000060180100003048040000c0340101c2101001034000000600002004490500300024028120101f03800180070a409004460140800000000020003f0000002c00000020140901001014030300c0080b0041f0040e0000e01c02000130440f0d84602819010060103900000,
  0xc00098050000801c00004000344904c000000300400008012241c014000081c0784206c0600824000010140306803014020880000402034060d4010000300009000500100300802034000001300c00010000000301802020000000008009034010000006400010000580001400034020080300c19000000040501003080240180e014000180106001030040601e05001004100a8150101e010000642f0283b,
  0x8032078000000400419000020040006c0801c12020060840d0840e0081e01c2c014000204e0040003004028010440a0a000018000300f0000b00c0c064030000303801020000040202c04054040000004006010250242f0041345400004000246909c0303008050090680100002070120080100010000110100c0080d0300001c0001c210040000800010040240f00c190080201400000020041d00402,
  0xc030100000c0a0000001018004160000604c0001400038000000008c390040b0201800003004000580401c010a439018050100e00c1606451000031680301002004030480000004008140ac51000030b8050000002c030040b0040200402098080240d00c2f030010044e01400010080640701c0002801004ed000020000008800030100200300c090b00308405008040100b010040180003c08014010b000,
  0x100902405000080080b0b819010000cc000180a0440f00001048000000308c27000060101f198000140000c02020000182800809004040140401c04098010183502c050c00401c00014070040001400048040002301809018010200f0000002c1b05c1400c0e034110140004c0800411124140102c0100800000028220040501000018020240700c000bc08248010100a034040940201c010000000c0b00000,
  0x6c040600002c000400b01c090c0070e0031581d0040200400000170140402800010010700c040011740320855260000540e018040081105c01014000400c020520841c034050180101409000240080107c020040b01400004010080e0000000000000020800404803008100d0360183d00c0205011060020040d014030000b00c4d004050040704c000ac000800000c040203700c12008020b0000880005c08,
  0x281301001008120480002c14038090080d000050000b0540001000018040cc7801c000040b0a000008090180601000034100001e00409008010040a00c0100c000180508403010080040502802000060b00300c1a0300e0103d0881a0083c000040180100400004010a80b00c0002401098020b80612018000100080300c0700c00000040cc270080100c00018020940000c1b0080214003004090080204010,
  0x380c00001000010840e03c00040140682802c2702c3901819000000000003c0002c030340000806018050c0000980e000010200800c050400100801070000342e0181501800008360000c0040500c6b0100202801020020000c01c1502c1d010000181c01c0800405014100440402400008000581600002018420000200c110000500c020000000c01004a4000090240400001054000080701c050100601807,
  0x10000000600833004070301b0001c0181500c01004030d423074040080005802000060640b04c150080400001004010981500402000140040203400064000100d00c4100874000070000000800358150081606402028130ac0300001004010000c0380001002010000001305c080000001c000044900402018150001d0300000800008250483900000120000000a018000685900c0c0e80000c06008000003a,
  0x2c1d0000f01c01030020340606c000142502c08004000000a0001800c050380f0001700000004000c84100000000010d805024040300300404010010040b0041d00c15010010e8560100d040720780e0680b030000200200c0401c0026c03004040081e00c000041c020000280100c0906c2a0040113c09008130000c014000c0060000a0780208092038011fc1200c2c02c3b3d40d08c03000010003702400,
  0x180f0103609827018100040615c350b82e0040307c00000000000006004004000280f0043404402030201283903c050544e09c000040304c25044144f8300240e0981f030260a4450000000806018000f80f008330f427060000043500000030000d0040ac1603c240180303005008310f80e04403014000003300000024241dc0c0040c0201000c080000537000000190540b000000bc000082305c0505401,
  0x8020040e0000004c02004000042c0300801c1f0502602c020040e03c1200c1c0080221c0f02c0700400044070001305401008080901c0100801006000000384b04c3d0247e0cc080100201c0901807060020100509804498010080201c2301428000050282000007048090000006c0d01413008030100504c00008110000b000041781218c05068000380018408070170c8010d00404c0100802004aa01c03,
  0x141504004018040700000c070380200800004900000700006000430100700000030020004600401014080102b148470100805c0811c0308c020006d000080080201c000180400013038010180100401070210202c17c0b0000900c0a054090040000c000040801c0e000010f400000030240202c1501c1b0701607c010080037406008010100903c000140e0000a000191001300c00000080084e330000200d,
  0xc850a0000701b004020080805042018030081c00458008090000200815004650041e1700000c1c00806018000980001c250cc0405000000090302800409030000140300824000000040a0105f010040000b0101d0108000819080100340d07c00000030040001c01090000940600005004020900c028410000300030004020100500c1a03400010370ac01060000c4000881d0440c07c02000000e0800c001,
  0x500402827014132540b0200d05016024180241f0100003400000050000618c030f801000180e80704c000040307c000200700007018170180325c000741d0140005c06044040100c000420002f0143c0202a0008d00c0f0a801138010482205401144250481200c0a0409b0180003c150180302c1202c0217c17058070040306400038050e80000006004160000203401004000140500c00010020403700019,
  0x4020ec190080301c1b0504d064081d853018021440219005000040542f0300b198440000018c0f0002740c4f02452000020000105c000702f0181d024030001a02c030900000c1c0001f090100c80404401004000d005008130c0040d81402c0a0840200c0202432020ab0341a008020a00309c0a0100102c140040008800090230c80502c140740800003168010200025800020010dc0d0002d00c0506803,
  0x201400032010270703329c050040401002004d20101521800000130585c2884901406030060000005c0b000630fc08008c80201300c060ac0b0001401c040703f00c013740108c17008092401216000008000601103002088d406c0a220020005e17c080000000c050040c000050180001c13000042600604c000841126802040050040900009000210800602402000000080202c58018060140f004ab00053,
  0x240001001004010146c014060900003403068680940405833134000000e0b01600c210481e0500000c09070000409f0580918403038130dc590200900c0111c0700c002b8160a01b00c0704800048110480008813100be0001929001064001340000026014050043f00008000001c49a03c150041605c0300c140b0000141416c14004020086601c0001c0002800008090440805c1622800090150701e00005,
  0x3009074000000636c0601802004000000b09c87014030043e028160d4040909d2a41b018070381c07c07030a701c31200050240102413048030000a030ab00c0c0040800823020040080143c030940f040010b4040bc07010010001807c0002c020446d0080c01c000080a008000c8250040b000000d00a0cc2b0000006007060000240000c0407415024010000a000c40c40307c350181c02c000182c1c80e,
  0x1f80a034000600d00015054020240101012000020446e058582784f0000e000000040d0440800445014270100a0001300018130290006a01400010050682e13004000590300410039044000140235000008010a825000080741f05c1801c330142600c07000481001f0040005c0105c40008030c02c4040f024140000e06c2600034064000401f0700101c4f0101207c090440100804000000240200c7600c38,
  0xc000b4001c022568280a49c0440c03c0002445000041040000000000040480c0a8160008c000000d00201c080445d3e82c0101e0985e01c000642c000000106c00c3910c0560c0002c1c0080115c010102d004091780700467000000200605409044060e01c01c2e1c4000001a0e02a0a460078010842b07004024330302b034130980003c0005c380f8d1264140001c04814010110100d0100b0101001000,
  0xfc0608002000030080f010ce024100006346c0604010000000002a0007d00c00008010500c01c041b40c0d4230a01300015000790089a0fc1f0000b00822000100040002c060a80204c4822c1d000d4028121700f000030340109801015330001006001024090f00c02802028ad0141c07800110710080309c02050210a0020380305c49148002a023004000000e0e80600859034100000008c2906c7b,
  0x6b00409034190040004cb6010001a4101141b118000a47e0180417c030243a024000501f0002a00069000b50108a0f82d020040004507c260580b04c010004f04c290683f0180e06472130032601b14c600083800c1600006030000fc5c0002e030080980406c130000f038250c01500c091640d078140084a0a40f1e082048000d4040c03f0007c0040e05cbd0000424c20098020000a034040042600000,
  0x80a0990101406068080301a0280302810004531501a00c01028010045903c460640b0502b0b4b6034010a8d80249400c1c0107b26c07314de0181b008140000a2f401010000f0011f07f0300003c080246c01c27100020040224407004220081f01800000181804005801008010105f0203c0c0011743c0000e064090f01b138004d04d0143c0e4960c0032e8044305001c1107c060785608c1e0480c0740d,
  0xa07f0a01e0180d000020b4ee014093d44b04404000050280002c1d11c000fc1d014060440c0a40201405000010180106432008551c4000101b00c480442d07c0300803000a003c430080801142530430482812c040007d028d6000220c80900078000770000405807088411ec220800a038010c80e03c1f35c040012b0bc0b00088020160fc1504c0102802034392140303c080189803c0a0642406c0200027,
  0x807024573d40a0e80102c48010330602202011140380004807c09024690300e1c840044060f4014a403000170407f10ca60700b0000401c00128113bc00034050f00802118010190500f60c000d00101008010061900c0540c01400094210080500894000690ac8d00c00008000300d0601006c0c0040200c95060000100807001014130000716c070110801401010051740c018050181b1f0710141f26c2f,
  0x147234c1415c0402814014030ac0f00808000e60147e0200b0000f110030342f14000000960900518000080075a8b81663e0040503c660ec080a8012100c008094b15c0108f51000034080140b0e8220003a0ec370681e01c210000237802008040ec030140902c060100f034912e01a000011f82c1ec0000004080030880616c001481305423190080282507c1c1cc251c01f0e80605003008e82b40600050,
  0x811c000840c02c09300c7018842d4e70186a03c02014050000c0a81b0e45b008b20ac060000203813
]

private def tags : Array ℕ := #[
  0x1045a0008d12c4e000428e0531163837c3516e678083f0b149138588fc2c208560009618c5a168860f037158640d05a104074c060000000b0190c4410a0850f8561e0b000068001213304403c412106a098770fc410b0100ac001889d579230f115148e614c501682c1287f0985e0e823215f80a0480647210ca12581a23094238545452d2fd6440407115da450582a4f333c640702a9501c788f11dc6d8382c,
  0x1153703eaf19d56094417442b001771045d314b9100a9098001bc540d46d5b5f9500191a8285c01f0a000000190031601c351dd1a0705633aab6f8190f8286655f00078610361dc411dc412700023cc20380fc40001404f07c5209877150541283b1b0260380e200b366c230a0b7098af3f4fe1044f330e1cf40703c0070d20000b8299400f80055040099121dc4e1b1541592d0409b1ed483f05b1b85f7fd4a,
  0x1040e18c640b8486504c1b8be15063ab9801d854a1c56370ed1693c514863fc81070e77a8d821a630703c1583d3580e341150b900830931d02c1b430630dc0d97c0a0192383001c5101ce509845038104344a0647501d0e16444040a34a41c150cf0d0f3038a05c0e603f0b16d1c068502793e0c598064dc0e1aa1048100019508006480e09930084773e63c40c50254641b0640c86c370281a40f098af51c10,
  0xc09335c7dcc88d158425905016c35140365bc7f0a03c0a85920c5d3d4aa098100f8070ad8f0004500041000402ec2c0012f098280b0510980027407398002d53d1482513c999ec590001c1a819358762c441196a85cc452d8281dc602ac953a4193a019cc4f2284810ec0e2904201c413cc0f238641e54603c540b10710090098f01d104308ca0ed2003c211cca01328e4793e2904108c45038571147f76c4b,
  0x2f6158980c8340b0a574d1f184fa340ae1a8540941c1401f0ca7601c1c7004f1f1fa5445661c3147841094000d42a0d8720015652400001841219059045481be2cce43c86d3c82bc44001287f214a106920114b7180a50e0001dc191541079d003304014d560d5931407b53c0e8448a104451d45e0d412218281cc1a528a73e05a00106174dc00056834a21407b20e29070772149a460420d93212832259d5,
  0x1c845340e6734391dc54108b91e8264785a0f8103e88c0f99b164287990d1e44a129c31084522445108a0159587541901d2f3f56d8485d150252b0361688c0b0ed2904847cb6139490983b040410d26f03c507f8261a869264351b8bc94c19174ba129081dc4116c7b0000015056000450006ea6c600684a4800720110a6400b3c8e1987431028481b51d442258002608a359032ec541502a000541581907131,
  0x18c002dc63180001504a40073000510fc76228456646500028150581580038c0f114cf184ef0944f0d9ab1a45613c431bc260b0722605c1040f0f86b064a02707f4ec7210c891b4541b8003e456128450416056cdf538191e0961480003c100006f1709817ca210456158312941a69d010005f57830529211819a13c6a3ccbb5b1133089f42458136932900f06522410288880e1687e27dc22500e3d830c003b,
  0x144773302f235d20d8a93c504114ef278410c05f1281937c991009bb5c351e47f03c10039008746401f180c03101d287b86644c25178c146c251e939158543c43a1d41055c56000001b8260c91f0d83027000040521047a128f51d0a1000002c010000500004572c000002500145270001605400000129401ec001b4dc0386f038dc000359a0960d0250489815d045cd640392412c009461d07061150192d862,
  0x645f001ad209131c46913828140bd1a01a4c0650a05d609620e83d0003c0005401c82000450000013104198df750002940e0c0231a5753044bb4c2f0b0540406198051370545c80016c000a0101000028007750000005a5e07b0000009800370194002c3ec264910f000003e19d00110064f309860214b5104a91b4850e8509dd560403cd552f112be226484580e89d2d180516245617c8f0c4192281c32c5d,
  0x12c31500510ec455297e230072e4c34182a1081910456128a01682c3fcd58e15f040301286403828128280f89f28d071dc5b064b413c263cc420ec261dc0f490820407b38c421b1ca3ac23041075b03c064261485612d876f05310400240dc150a40f832000910641c8c04127e0368d5a0004a0985468c4253000170b31780012c000642a2e8c00015715407a700018c4e000003c82615054068cc0018437041,
  0xc400160000b8b70ac230404f0645a0984182c420986709854141255c1eca3e1987c1c0a01939ca10003503df312c007dc3c240af0ace22a472194dc4e06b1545215023168d41d0412d8584049b52048244645004a06845ba8541885a09885250f06843315077308eb111d3184950b05447869354075a49801c1c1d8441a84e03c5f2191190c7603c9a21c9c070dc0987a4b02e1fc282dc94349880d84a1dc25,
  0x12819064e6114190a93e2c054064af55841114d2bcd916884409873bcc760a099381252fce4134411507603c7f5640061c0028cfa158580996439d4979913386461584b218330401c3f4620c0560e807264c81f810001ae0644c3b8570003c01c5306425d18760006f32d2c444410380003980280231360958854429592185d0693e594c5038651740f0cb39758000ec001585219c12400f5428101693e258dc,
  0xa867070781101c0f0558f0621d94d0009e500771580ea7400188cf0e660000dc1d834000b913c451980031c3343c715ad933c5134646b142941a83c00000105d61e80015830000621002c3cc44064000cd200013c2d80f064bc14800330007fc9401cdc114773fd2022498a751f5244a104f517c19085751285044c673cc0f19819bc07f818f00fd3b0640011562002bf33116189910a8b6098531780018000,
  0x1b4340bc9abe881064bd4881021c3f214000649b01c880dc000ed130a04a15821000b40c03e0c800404401d9871a4593142a12b331dc000d800038000f83000000588004b854114191280015862a5dca0a0a512010070f3070191c01a01c891b8561df220d4411781c0644f5c85e1a85e5643f5f8565f0890fc1a40064160980ec5a03c10222022d4002d2700008d31400121640a80000055000841510644077,
  0x5849b4880019c1f002d90a80048c008341a98819328001ef3b564830c07d8080048c6b1508abdd13098a521400065203b0072dc191504a00000a4c691d9a90cca3000a4000192d87b040818fc3e001360381016a6f0004a000b5000fa1c000114287642a5644a0ecdc000004586e1c2cb334304070c13c4d0009f0702a190642181c0406124023070540c05bb5800190000000e0006527c004fc190002637845,
  0x705622400190511c80026c431604a104ee1284a3554a105822447b152ea1e812038003a81912cb519c8f4011f04858134540d407104b846519404ff39c414801c0a000064515947711419348b3370414b445240001380e1208d18c260641918431000100001017c86000de20042000000388e104e974c0014d56105d016c44038002280014ad31055301c454281c2c1383d8190a07113c856012613e5010410,
  0xa8997848d260e629896158380945d4b8b73907701eff2e0cb104502e80f4143e0a8471044c48045038723248a2a9874e352158860640e0fc4c0647610c1c2a40e0942a7082b06876111d52388a01c771601c4f841284820688f0bc0f280bb6a86c12c2a0e898040772843a00000064760382301c00529400a02661021a80e6085d51502848810000005c4003605628c5058508308e118c07000dc5f421324a2,
  0x578101047606582178890643525419120451104110c870f019038531051439c0f1fa5b2148e1f82c2641a104121044537c703511307041164c7220f80ec105dc50038a0220880674d0d0336e43b0a05031c414243e15048175d20c4df160561b67d01c410e826399761287e0649a7a19503c00439bc0a02c2115e1c045140c50a1650412f038a60e4810a0ed12913b40580a0a4244a733ccf280191600f1f426,
  0x15861158432f8402d8410985e2369f128652147d040451dc540d4070b069ad0260002615056150001285d042582e5ff0384e43cb90a3010fcea0648001c770a140068590c04a230813a428348a201c000fc19002800f854070000643d0389e10454370541c477500316f0872e874198880c4321045f1007f3792f47681002700c4a30d0762e823064760001f1d4423cc4516c3a2b8e9289205942a0a06537000,
  0x534263010800098204a01ccd0070dc4b901280651e058281be8085c064ff0d93e2191f50c23174370680004054250284e031038002dc10064b6200781043d1542a0008f01c771c0400640e1d48e1bc302dc7403c850a06d0aee21043437c260654719442105430a042071cf21c5640428b69ad298450a0422dd0044dc41502f27c0e2cc7d1d8562c0d6140cd4cc9c401564744a2bc00175040645403800388f3,
  0x7d42c2fc5b0a8711dd1610477150775588343844098532fc400a834164360d82ad04280c02c0484a6e82b48c5401c8c9704547c00098dc07012069f60a0280023540561139cc240361d4a43e636000bb0cc500c00f0c8120d400001161dce80649c80819480962458ac65bd1447748010470701c4742c87748c6330c1c42a861782f150581dc264040f154ac280650c47117c5c398b88c82f1c45421428105c3,
  0x1f45a1c57c0ec77128810384b5fc41324a23704e10cd79204b52812140911ac6d4286d0a09901c3618c443b06f6481903ccc064770b0f0394191506314800039f01f031048450380f1b8d725a1d488533ccf60e84d130fc3708e1d4360f07f0af270489c49ce61a0e60943c108613cc52064777e00e128e215094194331000e158e51fc2f2fc3f36d3916a240a30a220cf0c48d1d4dc01c54069c4150a05640e,
  0x58421108dc07d794ec38049020f1310ec451ac4b2c9001485f258531a8672460110476150dc040a20400e304260ec730bc4407c4b114ab01c58040f9b3c4a01c560c44454a335d43a15885428ad14c4c01c7759861040ea0c810150401f44d01c41198c81f06f178590fd243501c10c1a3d05635030ab0531156c105701a832168dc6d8251d8a121c593ec9a12876064431dc4a1585a2819b161161082b104c3,
  0x1dd040949a61c0e86c344650d2f0451282603c8d04030104b9150760ec0e3dc321b032bbd001d0a40b04b19800410193881917461329bc0e86f1ec5c244e6064b90b04e6c06e680b81d82a1d4871b80e194401542c1145a0cc3b24cbc18c50064443a800204190f8124e12008c453389c0e8192a841000dc16850341da0a0000001c1045a61123470b759023114263306d1c8503304e38c282d44117c4e0f821,
  0x19400150b001c251a4b2100721080f2040e148071506728149290872387701c1ad051b1dd362e4651287f2385a17c47178dc304414e071564332805c28c791281a104452f840460190f8411581a1cc127549e0a81a44cab1510926841043151f83244026231d21004a16826288191285116c4f468b21cc2c0645f03ce00642819cf37b274624262149412c560d082105dd0d48c0648572e390940710c0718dcb,
  0x1689409828128e90a0ad0c02a52837800411d8dc3bc0e03845354b0804c2400072884a19ee80ae239100e1058e48c0e61d27644ea1dc1f3f0b9068350a20f2fa2517d85730fb33c3a17ca15922f1343048c1903ca5150e61c4e1134c31895609a492cc761dc1c1281c58c0090d832d800048122dc870a80e08c5f1653b0640f0fc19069b827400068cb0662514c3c064194781c1042a04021065cc340771d877,
  0x7043b243b21c4306452178ccc984218168064a24e04103c64484263c88541456330570ac4b316be4e5b42644e6365a140481989c1d80f38c000380e03c4500123170001cc0013c832142806436150c04cc9c17a5b1585a1e87650c0e48c481d51048c5610dd3158418b16617c0e13486104ff064004781a18c41378326f04d43c64478210003c4b165370562145e0a0000003b168000d84a0c0b030c8966c34,
  0x2c8521d8410ec48864901e48a178582e5232e4ca03a7f2800f0950c57c072600e16074065b50f08f3cc891b0e630825159281461e0d8100641c16885204731282c929540704f1b8cc24c45b796b514501144a0a8006f40015800214b71dd7417800000190005a500780005a064b6b70730e8f91dc0027825150541a87c12800158d2000313413b270b707c64430001342f2d211064e231c331580e2813c63071,
  0x778071040e2817f0b060270504bf3e5598711c37bd4280d8362dc280705d3acc96242c065a048d561580f0dc2b44c2501c372ac9e8d0520aab60b0260c01a1a856128fb2dc3e39c7746d74480231f410410622e078349000a14949c8a2ea1f14087280cc1a8411582624c9510445bac4181864280af1d9820c0fba844d15632104070a16b07019131d90c09d1f5ae1cc410c0a166433990883925026ca30644a,
  0x2f0ed214070ac0078469368264dccd2b819bc5a42b441114391041023938144da0d05048cc70001906400435130000e038881050a39407404ca114a70980007c1a002864f8000a86da7c0026c3c1b56b1943b064002503a001633bcba0ad002b4001a8660f1040381901c4110a0d93840068232900e0d45701cb009948b9461a3454b84c431ccd169562806b0641c278e603c770f9fa1841a1523548c7d1d025,
  0x218cc381a10642113010040411dc0f0fc5414c430643277419186fe0c45f01c512144a1dc4861d28094452243801c2c2b4a40004147e231d0191316a16800594540f0702305952937510750005b3c00f03cc40006018c480000013800150500980053d30064e6144540002141c2806549104771a4000c4006d295350810d82b23000154551d0253b0190fc280b1590002a000340005a01c001d4dc1580e1706c,
  0x380d30a01a28c260ac6901c210b045240c012810550eb08c3010444114b20d86c27a51500431c85d1d4580ac19064074014d1040f1f48f215e301c100da2c040002707dbf0f8108000a81c19c6a4884a8b83f3f9971d80015845166a70ecd3780410489b00000370002094d66c4a1ac1c3d00e314351c55f0001a4b51251c5401c687cc4e0f8410403f064511e0e81dcfb151402200017e900ed3f0652f5b573,
  0xd5207124540cc46004a23d6932852158450b01c0bc2c1ec00cd00e19800096450000050556098f11b4000007d00053269ac6a0120022c5f43c098951c916068b616c541400709956720c41040e002bf1288aa08a01741a1c4073204f3982648085434190641045010150411288d154bc0980051c7616845128501d9233d40000096401791d12f0a8074ecdfa8c7b405223126b57873818261b9190004f0641f,
  0xd441270ef6d0f53ac0010c00000722a574214fa084544181923f53b000e1f17903c000000701c56098bc0649b000000003b44cf210d43401041dc58098071f1ee488541383664c42140c91e83c54911115882d41c3080f1f1664d43629d0421869b80412e0774007f1147761c0f0d02131da61401907c9a2d97d47400000b401c58171d00380e104e727d209941908cec2805014085608a0141641d8a019850,
  0xec0e03c07000567b00001c1903c850000e0406c0701c1dc940693d1a0000702a08dc5140314dd7e4bc78000540dc3f39c1a39490115520691048019000262142b0005306400170af2540f6d4561704111428064a00a0a90002514d331dd0412c000009c360fa320ce0007fd686112054040195f8455b46a8e0d4040b90c80000000168300007a0f1502ac9d11456272071dc0f1001914c511b62d284072a4b5,
  0x150a921450549752d81906875038280f1765384a19c5253828104071142832c52a90c800125064310001900000474ed2ec4a1283d0c0f9254953e89e065eb0bcde1884b1d82807c26388191040000019480002584d1e0ba01c37310410a05d0001a2bc3b3b8260f0211583203c5012026184df0485407c910e0415b4268105062c410a0ae1282613b2d148882703b038ef370331689d0645b000413b04f3985c,
  0x65ad1dd3c1501c0a04a2944e039d91162c1045e41c0f06476120193d421288540000e0a14b000633304b3807c1602b1f8c9168634a0b01584503ccd0391421c3c14657101201841a2541a0e0c01502a23cafa2d0616856ca41903c522d467114ca108d51dc421203e4840e1502e2e0664d8840ecb919c94114003703648019000004045c50d391658906448239b43684b1a84328e452745635488214c709527,
  0x13cd74001013428100400988510c4f1081a150411404d0b01c0d83a03f57148410402e03cb92f43c7558f6fd43c74523dc7a0e82616b041583f0f08c01c0714010a741908c1961c2a1dc6c2d80017c000ac1c3d4254be5a000284044a151f1064618d11721cf937b2d0ace61113f1040e0c045550521cd4d1047419041151c00a02c0850d1043f038320a291285090bc250645a240da1a485198264e4a310426,
  0x2c4be130ae0d01910c0f3385a1587083c2b7a40701c003009a0b895104251142f068851545c48d4b1c065158318f94a041352ca25168565740f1283f0848a1892f150e814e624047712877150544b4568a08d0ac388ad1b2404c069170ac6516856388e98785e1d896070360c506104473cd390f0852e459514261dcd81dc4541c454d4312c84e08c197a856181000a0547803b0659f1391317c1077c5815877,
  0x9a504cc30158071dc4043023138980bc0f3783d1c494099200e9d10dc001405951c48379d70cd01120252807c1406215c0e0032a371090845c158620003032c0f000778e01928855000aeb3c940682a308070481c07d87104122542803c565905416c00184433042e1553caa51b298300402f000411941c065582359b6e06521056ae01907f4c03d52140410411e2c1541307f000191d9ce03e0248c8314c80,
  0x518a0094361a00e06496371560d5520dc0f520e50683c2186c25054630232ac762144e08c2f0000e280f319000038009f07506477040542848e0715f0c86a1580e500078744166d12208721d8661df421842a168562400e21e2c068994d000000ba03c9c4009b7d44a15a503d0410c810484001609e21c54219c21f5870e82834ca051c0f1a8582047700000120415985014c5c281ac280b70fd381502321c25,
  0x250300a0e70f80f098771582a4104012c1f430414194e0ec2604856c14002f8c3198006c400268d00003a77c2a410fd1d9551dcae404002ec581d8771804169c941540e1a400000192fcac2086e0dc7321430258672089d10c5303800499bc304100005a27c4b01c354340f0b0009d8286606a3589467c8914c0f148dc0f52d1290409a69064545593d08c3a0f83e1509b56430087131e00052880000730d850,
  0x114e4000a407c1013c3b0e9463707d000eb0000f1e00e0e8000a000000c20002615000048af0d93c2305621546070401590d1e40e3306e0f43513539100191cc3f1fee9114480dc287bd319502a12c0e0d979122663604348063140450e87648c4f5e0190e934104001b8000a0c4416e60a9d53f0001d92b17407114d81782a151790d0550a833158573b10417ca03a8192300f288541694e0ca850a0512f823,
  0x160568159f215e400028065ce0dd294ec0000000002a29e0d553400230070d42b53400535dd000d7001120000086456000250c4810002b038ab114001e8001140f094530003e0384a8c83f16e73000410d02a4100016c002ec3e0acf916c791d5790640e0b1060010100026220211089b000002bc300cc260007412800000871109f0002b578a00981c0d84116041128bd001a20002a06400000000400e40c00,
  0x65770d80f13ce046800040981503a261182b43f01c5721c191d821098341dc87070f317d391345031c533cc485480717c00198c62144e14819158768e1311dcea0a2130717c1592b268b1134890403617d0e1504f14543152ca371cf158c8690005a01a150000034f0711677c7616810000000640e16c3c0013f0644d000192f14b06400129a13084d1c400066a438c0e19c0011410040c7000540c14b00000,
  0x70702e6372600e1045806428120102443f3ac67524071140f7375010938920750008a0640e50df71151913c48274e71050a0d0216ac501f4100982a1006814841661eda34c1000b00bc88b104c000266c04c1043f150a0b8e14524db1105c01c00000289ee4b000330012e362160643148cc616c993c06314c41001041443586c281d441156890012d0382b00007065870f8be37800128000002600000408b0,
  0x1e836134480698680825038591504c1bc43480101984a03901868550647e0d0c7150513f87e398231c44e150e20e87f0ac560c84d238df1041009847460072b84f0ac3c9f43b250455000f5012718ab33e8191a4360ac50098e63b80e6f0122b4343fcb606885121201dd0d6e06b1747b3706a13c340a89a1ac4e039f23687d03856479d50e85a1484407c4843840151c834c653cc0e50c070642a560100a038,
  0x3847732a3735d98129660c9c61212e0009ab3c00000a900064000000f854064002803a0e08201c2e1109e064423042639c584a8232a46f3250bae43fa08990f87d1502c178451c0301d8641280f3700e0b054038820cd3250025104450c0a9250560685433c1a1906e1011f0945e2dc7a1109a46c19158190682b6fd023d42f4045d1047c3089117c52144cd341523ec1c1516714043040ca750458984a12c19,
  0x130a31e03e158100c0590402f4e44f80c6c2af0e795fd1ec4a0c44101d502ac4d040610d8814909f1a8489c096a2a2d2e9db03c0e0641c064d043465104231047c1c8350d8e90865c0bcb53e8e303d370985a1527e01c77064451148327000001ba15835658956d439458501500e03e7f000a0a5819214190d0321041f4250dad01a1f9c34812000026158231d84a4e86e0ecd50d8000a3382d8f112831150f4,
  0x644b0389606836bf477114197a01a1063c398dc040592f4770a103140b60c1227d94a150c40a8776405e39c41a51561710029c352fc190c104128ec114560c419cb04f4054d2145e3b435320070986210cca1c09c1c44a19c540e4e607c190641a280b9410a019c41120c1474451681919c6d098263484a9dec004050aec0e18c401c03221428038910640fc503c49c195281203c53001402bc7c1294315845,
  0x2f0430b1f144035338104703c801222544b4b4c710419158b75bc1933c77270b91e0401ccfb09a7927c6f15901d45543405a4647f490191e85021c5b6d8532d8dc1144a1045a0403a098f50ec5a4002c2800e2b00f1f0720e941040191d5e11203f1dcd01941c0d476228452ac41140510383f070281504568c4351c45038281bcf613b074c03bc856321c67140a30a04d1f9240644b4809c0aa1a1581c14c41,
  0x400af0c5bc1584f1a8a01583f1100e158070682a33421330a003c505b0a02646c4dc0e14279838301572f07085450b82ec7f334e74b9764806383c5606668128640ec0e611733842a1dc74149b609456114c6344530650d23c3728c403d45c2349d038324205d01c6f4383255c2614c6c114663708e1e82f104779009d62854334823c030094541309a3003780c2641d4c150980700e0c8261448c2e9d069877,
  0x1503315028b0a66160426b870430450720b33c56185561326ca10584f0e612889098a228c531b5320a93d2f0539b9a9180781dc2812028458501ede10682888448104696ba8557c8091d360384a398dfd646b108413701023445290d74e854164a219045308723b4db135e31290413cdc1dc870b03c2e483142311a8640480e14c6a0d07795f1e24c1c155c155916bf1062155a01cdc1286265c4166c415545c,
  0x5005e0a0100ec3b240ac4805526065244568e82a4041a4b5260c864280babe0e61583e7541c0403a519401142a1c904098ba5e4661045a0f84d578361942832d0a480d25244f578fd1844a2d42e8604837c251602c4071221c0000203000800642c3cc40128890b077158260ec9e2a6c1000831dc1a2340012854070450c8e106441341622085d1cc41068b8234190c54c478403988910407760561c8b634d09,
  0x3002e48ca149435158502fc4a21d04038ba0a823040e90640f0f82b0d82b5dc07038903892444c320c8661dc632056d0a00e164bd950e61ace250019094630e81919426150191046b0e877279d80383e1604b0f04d1d44e120501b2d81151443058174aa104a61844509434128be2808e1284101c35150f96dc56040339843c3d98f2302e0c0961b9321a44d106060643114850638675284112819104e61c810,
  0x4800e0f1000706603ca01b00f3d4a10384013c260c86d0d0450390914cdcc46df08c7710f0a08e6134c5a39879040770ae050c41c4a0f40c8ce744193d48710452128f21d8563d4c301c8606825370450430d174eb1e0b72f41022123108771282e4815b048b3038602b4ca03c410d02a17c82168251f84a1143f8dcbc329bc1d05c1043f3f0df13c19541230701a0f01062128308410a00f1ee02038320661f,
  0xcd144ac064411c03f19c1a3ccca19cb928f44128f3340cacc07117c283705f29d321b87710c191be205649f30c501a04a0bd1610c431dc4425854234b51885664435b6d052b03e5844c121134ecb60ec2861b3c0b0565e8821dc941dc540a2ba370d0760450d81c138524606377ad53b57c6781903848280360383503c261d4e60650514530a208d070416b4412cc730a028275d51804803c071593e4fc48,
  0x3444c1508e1844d1b41966c2a108414586c1842511485002910641a000ac06459c6c900acda1946f1960a0852eb9c42108a00001a064000003a2e456151270e84d7ec0077042000000bc36000000703a1b000001ff8383e070551043a55800000000000039828378260401222400128dc00040d0c74108000003c19cd8000d13244f33c5a0000e128000cd9c2f5993b8000e9d05ac0745c551888e0fc3f11450,
  0x31c411048628c002e4413e89c6b469169eb1dc26000410c84450c772808f81187175370003064ce9140071108a0644a0384d500cc0ec430f0b92bc261e42b000071044f3c00031c9a8a4771d0102c032071643d819225030000e1502f83007104e71149c4807a03d041ee0203c283b8411a8f70988114076528bb1585412c9cbb8500709515833038dc1d9cb0bc601ac45460192303c250651708a03c4109954,
  0x17c23808501587f2e02a0981c4dc261b8da1f8ae070520da0232d201e8001552c0d4194882b2408a1c9450c45603853784001286c18c451d4501581c45421480002583c00176001285886e000101044c115651544510130154100d0770a886215200004a2ecaa000d71bd5c1d8bf351ca0a05445019d50a211454064881f491038190e8522b46f168d60a0000704f3d45b1dce613c120a8821c5984642511026,
  0x3a290fc0e79d7f1540f0413b14127590191527a40949168f81dcc909856134193701f1e0601c4ab0bca00fc700acb4100401592315a2c108671954215061038c7b143510d0e1584117443274dc1bc5717d648e0ec228e11f454298dc0dcf6178102b456038730008127d2f000574a0450646701c00214c044400128231880e1400f168451a8453ac190a032450d80659310470560764a05e19c10000560e875,
  0x8511171be1dc762747faf0305542a2288d064542dc1910c422b85f40cb929c9c095220ad8c099010a1bc29c387a13b0d4dca605217a5e8f46d068e11ec1915840d38fb0e44509832484261fe0263ce0064e6104a3528261f8560c0280405d450570854010c563a6181044b42d201dc632e12001c361c6a3378ec2b4560a04b0645a578566368d0705913423098681140f3084526c2b72dae78cbc03c3a27c26,
  0x8c101144107019144e436c7618878104412244101cd41403a150661b828188301ec77064851cd0a4382657d4a4b52816cf006621001db18454064000011b03c0010a278a4001046a0d42a06419371950ec6a480301b041100610f4412e4e43a01c1dc6b0400f15054104cc064862ece40bdfc0a03f0683e0945616c87214501bc2a01d00191d503c545084410512098c52b0a91894907c264915f1429d4b00e,
  0x7e2e400a2c000a0c01dca4228dc2dca00bc36170f5528540408c2842f5009f110f328854094194043c06641064c507de32745a0013b0bc1a158753e8fa5891e100540a07610cbf2d41a1045018851371fd34c284d00f1e4660955415836138a040d0b145460406240052100d313c34c80361fcb2114c9105160a091158122743d041e517cfd104321043e03c5b1d8562b067150a6450301044308d1f03c50,
  0x386b338281009b1f41950c794ec363dc2803c3d0a03104826128c21548a0a05b2fc76151a61b08a0489404031bb076084fb3cc450bce40bc0f1d8a0144d2098a61585013053150419a8e6040361dce44887604073b487103c1c3c82603d311c1810000048c5b00000000771440f000003c00036400098b6180520012312cb91482f1046f40c3e46400438001dc41000c200000064102355a7cc002d517001e2,
  0x3809a4890b09800001a1158441fc000d874000191c83a000261414b000002804a0a00018a1c2f47c528695ac000004f08c075f4269e05410d1606450821471d71737028138500fc5d1e9e1132192900e11445070510d91b158e6104ab141a52d8450ac41064100bc230d41a225c60f9030656d0d97b2e45f718cc2545630c2b13c5a12874100fb0387e0984e588390641c1385a210448a4482743ead42e130b2,
  0x1d459120601480700050114b60fca017d04a98682814a428772104563419104e418c5a33851204dc3987e3a0213cc19558ce470623c0d8150a05e08a155000995d760e60944e108691505b3204a6a18615a4b1281a128991ac5413c482d04a0391c169bf0d84d01edd0680e0d03b0bc7e1049b2b81914c32450074001a000000e8d54d5fa7683c11445000a309923254af1505c1fc6801c2c1b8c70f55223cc1,
  0xc8542a441370322fc941298b4303a28d623482c122cb0956b4e87746187038d7230b30ec573720e03c8e039201d52303cbf2144403c7c098563e4a0349733cc4a10091278190c57013cff138430c47d000ba1c52014d713505a0005c44585227065002b30036150281487026900508e401c260e42601c1022a8e4906d01c1f3e01003cc11044f18cf501c7231d7e1fc0f35c190fc861147614caf8b72803d24,
  0x5f456048540ac8f1dcca0002533c3b000704c0a5158280d8000704a000bc608b9290000642a064441a42c55062571bf0c89c000f118c1023c28001808b8b70002c150000019e48050308b91822a92026144611e400104260d8382657c0943c99cc60ac560003246c26784a00648717c193ac00000001c800002433040012885104002ec002504011421110662555dab4cc1d09d0eca1418781980f0f03a0c0a6,
  0x1504f01c43164530995b1532e150481c45c03882002370d01a65c560fc62064362e13915c561dc283cc1009864268a70d8513ad84230410fcba3200e03843280311143a104540ae284b02ca785b1dc0f128280d519070e31149d170529343f2312729976288280f842038504703c4805612c070c03b394565e04a299d5674321587744dc90981055c4146c0f15120120442d43b1bc5aa487e401401485512828,
  0x18cd2438850387f3e02835c4a160ae3312f9b49400031504002e0452cc774344f5004516085208431b4004982b9211e1142615075104560b2551dc361c49f1442c0727201c3e2b8ea628281d86b790561dc314803d106650f2880402601c0f1d86d108676804a65856328582712046d8a2940f0e8101503612b2111410184350d5e3038071851b350bf21498168354bc5cbae665005010c23040100380f1444a,
  0x144690a82a0f8864705616855114736f0560646f070b6108ab74500128f50003a1349f3ec630fc0061c48140e95fd5516852174851508e10074d247f110334dc452147e158001900743c6b588774883306400114430fc28128a3048261048d00000271980000001c2e0683526819434329c40000000000280acc5094331581a1cc41264072f03027c0e03c5121c074901cc844d0f82b0002c0003e2013616885,
  0x210413586d10800104710ec00188364343f1b1570013700076000931792f230541508801ca73d03b00052144a057000368bf0b0661584a3710b718101352e098d90643403c3200000215282dc2ac96a00fc30190ca1ce4e1449328072102ed039cf0383d1a85c0002fc8c1a0a8192456916c000010e1044e1cc851159b29a2c29c0000000064dc89c100984715853828410c541808743a43342461798a648c47,
  0xe4eb3983508cb9098760f033160f34e02626854064421d0b62004e4d87e3a453138e515819491bc1294a1d0b30a0563c441590dc65c3b04154104620686a3984228095140263715915a741644e07056328611583a0a01960c410b01a1a43e27c103061013d782440f2c021094782fc19411491048701c008dc3b0c84301c100682c0385f360550646f1210411039098942149847ca3150a9150566b41c4804a,
  0x427b180411583368e072503f03923104b61502f6582a1682a06922300773b41975c370401c2386328c772309f7e0560e83f0c93e44cee100414ec840640e1c1fcad4b3410190b08a2c840150721147d1581903c6f0a1ab0d48203c99198ab0f4101505b03e0e1054a8a8dc27436591018bdaabd04d0e0281fe250ec413cc56184ff1dd040bc952504193ea11d88c1c44241880cdc28224941dc751040e40140,
  0x1f054198853645603c520e4e044c403312f230d6000261054a3546b000000000f3c04f00000110230006b1e0000009b03856104ab000713640016c0000012038501504c000000a18c2e40015000319001000003c2600000000b70013800076480002f0db14d971dc6d4b0542c0cc0c86e098e63102312828490541319c0a956a30500c82c094121c49c09807128ad0e05f158cd0721516ea607ec328c1215830,
  0x644003c307540f1f8880c0c5070620edff284411506c10470954531bcf093c5a2145e770360b096184421503c03d990708d6f00e4880f1ac48214400ac4a215645dc3210f5614c2b038fd2dc771e1a98e0323a0501402b47885371641cd1410435480dc1a487144190b0da131642446f0c056115fd1dc4a114411c425070300384b10c6e0a059160a360e5d1489d1a48a150330404f129498f810150870983e,
  0x3b42806419c081c4557d128500852d67c41158610944c1dc1ab3d0ab18351e03b0985a03c6c735230402315c19072b11e8c01401c55430104502bc2614de0038410cc0716c400d4ad23d0a4446c134610385d99436128a52d92f4243438c264c0b6280451b44a348281b8280655918c690702c2b108184a04806859c4123c561404821072104344809b1dd23140361d87a2f0a10fdbe0a00f104330390ac6810,
  0x994005b4cb0c52c208771dde11ac502283f1280009845000261ec4ba94e23bb2b11d7145909754001382800043000b74502c6ac00000c7a68231c0e60644b160199bddd150b0b142a0703a298a033052279f4064560f830138410b0190e8c51dc711e10d1392208575158c21501a9adbe37cb93b43f1c05214041354f32a587165ff2b854100d6629ff3602f2e8775ac47498450dca01040f064353303a28c99,
  0x15464280ea2ac0010400150001515303dc448852410b915062518ce000d366d9d14c2b6c876a88410003b094ee84a3270c0039956198001140000000000190400e684e65ac802d4690ce2029cc53b87b1044a3716e1b4331494e00172a69a0104105285621c1987c45410fc1148e1c9cc3f8074b86111656168361dc451582643807111b6630f2000eb0e4881dc8d1382c16881070bd349ca0c22c18af94ac8c,
  0x150811142f128000002c0c41aaa9a82d49f208451b00e001043984b48cb9070fe01c361c836041043cc410014a1d9181811c2d469099501742319d761755c9191c1dc5a0684a0014a10466150ad4e93f270dc45c0e39b241901037053150400c6a1038301e9e1100351140f3d55401d230c2693485621a254c80e1d9622346d42c25104365340e255050645649c8910c1f098b61d886218e3001ac0002c19d49,
  0x101168a01383c1de492bcea12000071241409601c2a1e102000fd5d40009a9e4e812040600006e820197b9045804b0390b000007b5d51ac515582c868906645a1292318d403d4000f8540c055000101449e0000000054b04400e840098520c5842987f388003d4381b0001fc76000ae0000017c001c00074d0e390420002b1f42b43c41180b02b9103a40088c006a03057826048580a07917c771de552cc5a,
  0x981075617620de1a9046b426170a51145d0dc56425131d826238451522b0d07e150702e421048562b87630cc86b96031d38204cd104673892f1504b7347e0705b064da2f8500cc8956536778cb234633702b218430cc69070ae37c7701cd52dc4104045098072e8301e5c91009b134684d0430384c1e87708471480483fc19c25041500e0c04e1e74a8a8195b442218540a083104311484b0f09f01c4a03819,
  0x258c60a0613046c258c91344e335002d4261dc513383e410870cc431100e548322deb701da814d9c2d83b329cf03c2a45a9d07c3c17d04039956dc5315819270620a0f8100ce0bc216aaf20bc562f8541a918098431e4fd7b4de174430b0ee1b4cb3005406441170260c04545c261760814419409a11c841d1c3b4e8a213d122829d01c4ba241003d31154bfac0264305609a4d1b42b134333c86510c941b856,
  0x3d4ea1e84225825000451584aaf4541f04510d951491e068865642319159000e04882f0004c3402c1740ecd8721fd002ccab03807000000b8282ad361208587d408684108c760404510e484301c500401ac803880f1dc000008f000000fc0048cf4000215900011540000370003c002b2bec600c9560a8a3000c1158001d92317d9ad20001384e104310bd4a1f13e0012033d33039ad064b637045940880a038,
  0x691edb70684500278001f8038d31782b43cbd0001200000000f1000002803a1e40e0e499198480000f2102e2f03b940001dc2b21c00154000007e13c0000000158b676d091071c12826001d50482640c32105134181f0a00003c001c4780702501d5a0000004117000006f4414c82fb3800b908d7e524408256a10033c774d1362c12042ca23342fa5c36000cf2e1746480e1401f128260005a00259,
  0x150000009e065050c8894b142038500d85a2d45a215364bd290647511072138a0106d10f1d55903b4cc4f104549d4f31ec421682845acd434660702a28e1f155321dc2b040810002a158230a0002781973c88000546e8b9000000033503c360404a47c5a0e921065582e1a496067394261c4481340707cca944412680706460658651740e3003c0004b1b04c000000a845064d203c876a000039241280018ce4,
  0x122602cc44159541585907125810fb18036000281d4cb000ca0c47f2f8001040040e342e0e9b314a1b9ad4f4c310c39294260a87b444c20c0261486444c721f44139877104a527c191c82630c6e07c3b150420a80703c470a2681944039831110b23cc25068cb168195284a1fc1f1805a181600390419c711044561c5003c1f2142b1512c1b500198861fd40140f50d8600a0ad388cc1d84b0fcf00700031843,
  0x99e70c07319e4c480944801a1d8540403c638a03bcd20d070040732507801c5014890130410001f01c1915028141a513c56244ed4289a9f5121833a3593b1dc19000a2040345514a594104040f0a2550f0281d40052819098280000009826000951593744800994641511b4057715800280540380072c000983c1d8001b40000088000740a040000551b1b93d4511ac310696e4c49c5e43d01c661405614151,
  0x845630cdb00000064541b0431003e0a0600391648c9947419038ae1d09328000216c70008e1dc77398652e51d9283035c0721d27354b0168660704108c480e4513324f180bb0004300041128261004a0983b214df218443ac5e14c00071096f0194e0a51dc3b0c4191091b8f4071ce190985420caf09450000000380f0001000023b5072148b6a7f400d4070940e0ec770d0000006028800164c312cbb00000,
  0x2143a0cc57188581042c9446dcfc4107cb20a12003c770682f12c3a1586117d8728cf35146a33c07064764ccdf10c001585c1dc320a10c78c2a63c260383c0942b10458084001582513400c3c3a01c00000501c00f158001d8f3070c72d8190c8a10980f3107610451098940e80001c7877b0803e520ad0e0706307cc21a0560683110050214d6064613d06e194e41c0414acf469cad3cc425005f0f07b03c7e,
  0x1388801c10114d92e42553b1f2606e6ec6e4252012e394dd222652c954360b0b41f0191703a155020856901c2b25828438d2000e9440ca094b54909814441049bc0d0d91ece60989b104540ec76141200a0a40cc471cccb03c450a0251b86a6cc1911426000000a04e110280e019000540d80f30400128003707c01c459683c0e8414c86e534770641c510781680750dd61709a3284a21c41178302453e199a5,
  0x1cc4c08c54638546302b1d81a198561e45d370501a82a7144dc1d20064283004a0005446c45994252a44d1a95b1dcc70689010488550262043219419000001044a01c4210e9ca045a4b41a099280003552873120413302b745371052f5f8da0a0560689c37c451d8410b000229aa4f40016434114000984d040885885a1a85b0e99d1582b5901c189410cc3f1581a370412144a2e5205e283064775b43015841,
  0x383c3550a0008f5b8003984d000370984e2200734aea0a8071ac4d01c41104770646815800110000643c84c361280015135000d33a4001053c150dc9b41a2105632869000402874514c642504b10c3c104513cddd0644a12c1213c3a152cf3ccad5a4191fc7f1e80f12832770283b8a91dc6c20425128250993d2e47601c191286d1407dd6054268d81586b0f0550984c0384a17410099041146226dad648ea,
  0x98700a0257540f4400006445155de188632a4db0a80f001a9150190000f0ec0f0f000106421282e114bf040311dc280004c098ca03d223105f590414c0283140000000000760e8cb28c3656cdf064e146c2a1d84810563568c2310770d43012856100a01688f01c2a75400048430004147c3227000000c41204a625a1278000c8000004c1f8761414e048101509c7c91a0010400025000263546a1cc7115476,
  0x6a85648c547546b480440a82a270602903228c6b7782c0ec4100073294e53300059f100f0c6d2c3045498244075443b110772140f1dc30c0c3c15025128763fc260005927400000000006904a7f0a00e224fc2e10e16c8a0be9d0008c065f518425001a80ec1c03c000f80e2d25f064002a5f0001c51581913c3b0007d4c4008c4a31e000230002ec96000333303a0ac00158506350f3640047d33180410000e,
  0x104
]

private def field (pages : Array ℕ) (bits i : ℕ) : ℕ :=
  let page := pages[i/128]?.getD 0
  (page >>> (bits*(i%128))) % (1 <<< bits)

private def assigned (n : ℕ) : ℕ :=
  let k := n/278460
  let delta := field displacements 10 (k%4001)
  field tags 10 ((k%12289+delta)%12289)

def verified (r : ℕ) : Bool :=
  decide (bitmap r = bitMask (positions r)) &&
    (positions r).all (fun t =>
      SierpinskiFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t)))

def headMasks : List (ℕ × ℕ) := [(23,4178),(43,340798646),(29,6588774),(19,7558),(59,2323434605418366)]

def tailMasks : List (ℕ × ℕ) := [(47,18835637523434),(11,1594),(89,46407209737292398989844478),(37,12048781294),(31,1916651182),(67,3660145826484698782),(41,1867241186814),(83,1257535800131598351022014),(53,1235138021096878),(73,801827491959699061758),(97,13273208295288282532824480766),(107,1534246092520493449164376367102),(127,4624538610445492180189527913733283838),(103,216860567636961622674791858174),(109,131160268505048864256579317530622),(101,2182831581441917915888233737982),(61,2273613226524528638),(113,2086600993532990144149029168045694),(79,90262783041439694060286),(71,1904538357533391683582)]

def scan : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => verified r
  | (q,mask)::rest, m, r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then scan rest (m*q) r' else true)



end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

lemma tables_tests : tables.map (fun e => (e.q,e.mask)) = tailMasks := by rfl

lemma row_sound {e : BasisPattern} (he : e ∈ tables) {r t : ℕ} (ht : t < width) :
    (basisRow stride width e r).testBit t = e.mask.testBit ((r+stride*t)%e.q) := by
  exact basisRow_sound (List.all_eq_true.mp tables_valid e he) ht

lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (hm : n % stride = r)
    (hp : SierpinskiFiniteRange17.passes tailMasks n = true) (hc : verified r = true) :
    SierpinskiFiniteRange17.good n = true := by
  by_cases hg : SierpinskiFiniteRange17.good n = true
  · exact hg
  let t := n/stride
  have heq : n = r+stride*t := by
    have h := (Nat.mod_add_div n stride).symm
    simpa only [hm] using h
  have ht : t < width := by
    have hn' : n ≤ 100000000000000000 := hn
    change n / 8952879122460 < 11264
    omega
  have hcap : t < (bound-r)/stride+1 := by
    have hn' : n ≤ 100000000000000000 := hn
    change n = r+8952879122460*t at heq
    change t < (100000000000000000-r)/8952879122460+1
    omega
  have hb : (bitmap r).testBit t = true := by
    apply intersection_bit
    · simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one, hcap, decide_true]
    · intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
        rw [basisRowFast_eq stride width e r,row_sound he ht, ← heq]
        have hmem : (e.q,e.mask) ∈ tailMasks := by
          rw [← tables_tests]
          exact List.mem_map.mpr ⟨e,he,rfl⟩
        exact List.all_eq_true.mp hp (e.q,e.mask) hmem
      · by_cases cls : r%278460=1
        · simp only [screenRows,if_pos cls] at hB
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
          rw [basisRowFast_eq 32151401 width e (r/278460),basisRow_sound (List.all_eq_true.mp screens_valid e he) ht]
          have repr : n = 278460*(r/278460 + 32151401*t) + 1 := by
            have decomp := Nat.mod_add_div r 278460
            change n = r+8952879122460*t at heq
            omega
          have bad : SierpinskiFiniteRange17.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg
          have certified := SierpinskiFiniteRange17.alive_of_failure (r/278460+32151401*t) bad
          have possible : SierpinskiFiniteRange17.passes screenPairs (r/278460+32151401*t) = true := by
            simpa only [SierpinskiFiniteRange17.passes,screenPairs,SierpinskiOriginalResidueFamilies.survives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc] using certified
          have member : (e.q,e.mask) ∈ screenPairs := by
            rw [← screens_pairs]
            exact List.mem_map.mpr ⟨e,he,rfl⟩
          exact List.all_eq_true.mp possible (e.q,e.mask) member
        · simp [screenRows,cls] at hB
  have hv : bitmap r = bitMask (positions r) ∧
      (positions r).all (fun t =>
      SierpinskiFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t))) = true := by
    simpa only [verified, Bool.and_eq_true, decide_eq_true_eq] using hc
  rw [hv.1] at hb
  have hg := List.all_eq_true.mp hv.2 t ((bitMask_spec _ _).mp hb)
  simpa only [← heq] using SierpinskiFiniteRange17.ownerHit_sound hg

lemma scan_sound (n : ℕ) (hn : n ≤ bound) (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = stride → scan tests m r = true →
      n%m = r → SierpinskiFiniteRange17.passes (tests++tailMasks) n = true →
      SierpinskiFiniteRange17.good n = true := by
  induction tests with
  | nil =>
    intro m r hm hr hpos hprod hc hmod hp
    have heq : m = stride := by simpa using hprod
    apply verified_sound hn
    · simpa only [heq] using hmod
    · simpa only [List.nil_append] using hp
    · simpa only [scan] using hc
  | cons e tests ih =>
    rcases e with ⟨q,mask⟩
    intro m r hm hr hpos hprod hc hmod hp
    have hq : 0 < q := hpos (q,mask) (by simp)
    let t := n/m%q
    let r' := r+m*t
    have ht : t < q := Nat.mod_lt _ hq
    have hsplit : n = m*q*(n/m/q)+r' := by
      have h₁ := Nat.mod_add_div n m
      have h₂ := Nat.mod_add_div (n/m) q
      dsimp [r',t]
      rw [hmod] at h₁
      calc
        n = r+m*(n/m) := h₁.symm
        _ = r+m*((n/m)%q+q*(n/m/q)) := by rw [h₂]
        _ = m*q*(n/m/q)+(r+m*((n/m)%q)) := by ring
    have hlt : r' < m*q := by dsimp [r']; nlinarith
    have hmod' : n%(m*q) = r' := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hrem : r'%q = n%q := by
      rw [← hmod', Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
    have hp' : mask.testBit (n%q) = true ∧
        SierpinskiFiniteRange17.passes (tests++tailMasks) n = true := by
      simpa only [SierpinskiFiniteRange17.passes, List.cons_append, List.all_cons,
        Bool.and_eq_true] using hp
    have hrow : scan tests (m*q) r' = true := by
      rw [scan] at hc
      have h := List.all_eq_true.mp hc t (List.mem_range.mpr ht)
      simpa only [r',fastBit_eq,hrem,hp'.1,if_true] using h
    apply ih (m*q) r' (Nat.mul_pos hm hq) hlt
      (fun e he => hpos e (by simp only [List.mem_cons]; exact Or.inr he))
    · simpa only [List.map_cons, List.prod_cons, mul_assoc] using hprod
    · exact hrow
    · exact hmod'
    · exact hp'.2

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

def walk (leaf : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

lemma walk_sound (n : ℕ) (tail : List (ℕ × ℕ)) (target : ℕ) (leaf : ℕ → Bool)
    (Q : Prop) (hleaf : ∀ r : ℕ, n%target = r →
      SierpinskiFiniteRange17.passes tail n = true → leaf r = true → Q)
    (tests : List (ℕ × ℕ)) :
    ∀ m r : ℕ, 0 < m → r < m → (∀ e ∈ tests, 0 < e.1) →
      m*(tests.map (fun e => e.1)).prod = target → walk leaf tests m r = true →
      n%m = r → SierpinskiFiniteRange17.passes (tests++tail) n = true → Q := by
  induction tests with
  | nil =>
    intro m r hm hr hpos hprod hc hmod hp
    have heq : m = target := by simpa using hprod
    apply hleaf r
    · simpa only [heq] using hmod
    · simpa only [List.nil_append] using hp
    · simpa only [walk] using hc
  | cons e tests ih =>
    rcases e with ⟨q,mask⟩
    intro m r hm hr hpos hprod hc hmod hp
    have hq : 0 < q := hpos (q,mask) (by simp)
    let t := n/m%q
    let r' := r+m*t
    have ht : t < q := Nat.mod_lt _ hq
    have hsplit : n = m*q*(n/m/q)+r' := by
      have h₁ := Nat.mod_add_div n m
      have h₂ := Nat.mod_add_div (n/m) q
      dsimp [r',t]
      rw [hmod] at h₁
      calc
        n = r+m*(n/m) := h₁.symm
        _ = r+m*((n/m)%q+q*(n/m/q)) := by rw [h₂]
        _ = m*q*(n/m/q)+(r+m*((n/m)%q)) := by ring
    have hlt : r' < m*q := by dsimp [r']; nlinarith
    have hmod' : n%(m*q) = r' := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hrem : r'%q = n%q := by
      rw [← hmod', Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
    have hp' : mask.testBit (n%q) = true ∧
        SierpinskiFiniteRange17.passes (tests++tail) n = true := by
      simpa only [SierpinskiFiniteRange17.passes, List.cons_append, List.all_cons,
        Bool.and_eq_true] using hp
    have hrow : walk leaf tests (m*q) r' = true := by
      rw [walk] at hc
      have h := List.all_eq_true.mp hc t (List.mem_range.mpr ht)
      simpa only [r',fastBit_eq,hrem,hp'.1,if_true] using h
    apply ih (m*q) r' (Nat.mul_pos hm hq) hlt
      (fun e he => hpos e (by simp only [List.mem_cons]; exact Or.inr he))
    · simpa only [List.map_cons, List.prod_cons, mul_assoc] using hprod
    · exact hrow
    · exact hmod'
    · exact hp'.2

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

def prefixMod : ℕ := 7986511260

def prefixMasks := headMasks.take 3

def restMasks := headMasks.drop 3

private def residuesPart0 : List ℕ := [1, 12809161, 16150681, 24782941]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart0 : residuesPart0.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart1 : List ℕ := [41769001, 69615001, 75462661, 101637901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart1 : residuesPart1.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart2 : List ℕ := [144242281, 147305341, 152317621, 192137401]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart2 : residuesPart2.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart3 : List ℕ := [216363421, 216920341, 227501821, 236134081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart3 : residuesPart3.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart4 : List ℕ := [261195481, 280966141, 287370721, 300179881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart4 : residuesPart4.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart5 : List ℕ := [333038161, 338050441, 351416521, 387616321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart5 : residuesPart5.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart6 : List ℕ := [395691661, 408500821, 421866901, 422702281]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart6 : residuesPart6.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart7 : List ℕ := [472546621, 499557241, 511531021, 515707921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart7 : residuesPart7.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart8 : List ℕ := [542997001, 563603041, 608435101, 626813461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart8 : residuesPart8.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart9 : List ℕ := [650204101, 652431781, 685290061, 695036161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart9 : residuesPart9.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart10 : List ℕ := [697263841, 703111501, 722882161, 742931281]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart10 : residuesPart10.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart11 : List ℕ := [747943561, 755740441, 767157301, 767714221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart11 : residuesPart11.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart12 : List ℕ := [771891121, 818393941, 819786241, 831760021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart12 : residuesPart12.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart13 : List ℕ := [835936921, 838164601, 844012261, 888844321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart13 : residuesPart13.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart14 : List ℕ := [890236621, 914462641, 925601041, 959294701]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart14 : residuesPart14.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart15 : List ℕ := [970433101, 978508441, 998279101, 1029745081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart15 : residuesPart15.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart16 : List ℕ := [1030302001, 1043111161, 1050351121, 1066501801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart16 : residuesPart16.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart17 : List ℕ := [1095183181, 1111333861, 1114396921, 1119409201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart17 : residuesPart17.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart18 : List ℕ := [1143356761, 1164241261, 1165633561, 1189859581]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart18 : residuesPart18.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart19 : List ℕ := [1191251881, 1203225661, 1236083941, 1258639201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart19 : residuesPart19.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart20 : List ℕ := [1261702261, 1277852941, 1305142021, 1306534321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart20 : residuesPart20.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart21 : List ℕ := [1322685001, 1325748061, 1329089581, 1341898741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart21 : residuesPart21.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart22 : List ℕ := [1376984701, 1388958481, 1393135381, 1401767641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart22 : residuesPart22.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart23 : List ℕ := [1452447361, 1463585761, 1466648821, 1510088581]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart23 : residuesPart23.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart24 : List ℕ := [1511480881, 1536263821, 1537099201, 1553249881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart24 : residuesPart24.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart25 : List ℕ := [1581095881, 1638180181, 1652381641, 1668532321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart25 : residuesPart25.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart26 : List ℕ := [1694150641, 1721996641, 1738982701, 1764601021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart26 : residuesPart26.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart27 : List ℕ := [1772676361, 1799686981, 1809433081, 1811660761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart27 : residuesPart27.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart28 : List ℕ := [1857328201, 1873478881, 1879883461, 1888515721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart28 : residuesPart28.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart29 : List ℕ := [1952561521, 1985419801, 1997393581, 2003241241]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart29 : residuesPart29.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart30 : List ℕ := [2039997961, 2048073301, 2072020861, 2074248541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart30 : residuesPart30.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart31 : List ℕ := [2080096201, 2084830021, 2119915981, 2131889761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart31 : residuesPart31.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart32 : List ℕ := [2144142001, 2144698921, 2188974061, 2195378641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart32 : residuesPart32.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart33 : List ℕ := [2208744721, 2244944521, 2265829021, 2278638181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart33 : residuesPart33.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart34 : List ℕ := [2279195101, 2350480861, 2395312921, 2400325201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart34 : residuesPart34.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart35 : List ℕ := [2419538941, 2427335821, 2430677341, 2439309601]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart35 : residuesPart35.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart36 : List ℕ := [2443486501, 2464371001, 2484141661, 2491381621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart36 : residuesPart36.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart37 : List ℕ := [2503355401, 2536213681, 2542618261, 2554592041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart37 : residuesPart37.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart38 : List ℕ := [2566844281, 2577982681, 2580210361, 2613068641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart38 : residuesPart38.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart39 : List ℕ := [2622814741, 2625042421, 2625877801, 2630890081]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart39 : residuesPart39.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart40 : List ℕ := [2650660741, 2675722141, 2695492801, 2714706541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart40 : residuesPart40.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart41 : List ℕ := [2746172521, 2747564821, 2763715501, 2765943181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart41 : residuesPart41.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart42 : List ℕ := [2766778561, 2771790841, 2811610621, 2816622901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart42 : residuesPart42.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart43 : List ℕ := [2853379621, 2855607301, 2887073281, 2900439361]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart43 : residuesPart43.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart44 : List ℕ := [2914083901, 2926057681, 2930234581, 2957523661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart44 : residuesPart44.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart45 : List ℕ := [2978129701, 2994280381, 3021569461, 3022961761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart45 : residuesPart45.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart46 : List ℕ := [3039112441, 3041340121, 3047187781, 3093412141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart46 : residuesPart46.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart47 : List ℕ := [3115967401, 3117638161, 3119030461, 3162470221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart47 : residuesPart47.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart48 : List ℕ := [3163862521, 3173608621, 3181683961, 3186417781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart48 : residuesPart48.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart49 : List ℕ := [3188645461, 3232920601, 3234312901, 3246286681]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart49 : residuesPart49.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart50 : List ℕ := [3250463581, 3304763281, 3320913961, 3367416781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart50 : residuesPart50.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart51 : List ℕ := [3368809081, 3374378281, 3380225941, 3393035101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart51 : residuesPart51.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart52 : List ℕ := [3394427401, 3464877781, 3481028461, 3508874461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart52 : residuesPart52.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart53 : List ℕ := [3509709841, 3525860521, 3528923581, 3545074261]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart53 : residuesPart53.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart54 : List ℕ := [3565958761, 3580160221, 3596310901, 3621929221]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart54 : residuesPart54.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart55 : List ℕ := [3666761281, 3692379601, 3700454941, 3714656401]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart55 : residuesPart55.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart56 : List ℕ := [3727465561, 3737211661, 3739439341, 3740274721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart56 : residuesPart56.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart57 : List ℕ := [3756425401, 3784271401, 3807662041, 3816294301]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart57 : residuesPart57.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart58 : List ℕ := [3880340101, 3897326161, 3913198381, 3925172161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart58 : residuesPart58.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart59 : List ℕ := [3931019821, 3931576741, 3942158221, 3967776541]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart59 : residuesPart59.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart60 : List ℕ := [3975851881, 4002027121, 4014836281, 4047694561]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart60 : residuesPart60.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart61 : List ℕ := [4052706841, 4071920581, 4083058981, 4116752641]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart61 : residuesPart61.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart62 : List ℕ := [4123157221, 4136523301, 4155737041, 4200569101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart62 : residuesPart62.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart63 : List ℕ := [4230364321, 4278259441, 4288005541, 4303042381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart63 : residuesPart63.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart64 : List ℕ := [4323091501, 4347317521, 4367088181, 4399946461]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart64 : residuesPart64.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart65 : List ℕ := [4411920241, 4416097141, 4419160201, 4424172481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart65 : residuesPart65.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart66 : List ℕ := [4463992261, 4470396841, 4481813701, 4482370621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart66 : residuesPart66.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart67 : List ℕ := [4494622861, 4507988941, 4550593321, 4552821001]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart67 : residuesPart67.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart68 : List ℕ := [4558668661, 4603500721, 4609905301, 4623271381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart68 : residuesPart68.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart69 : List ℕ := [4667546521, 4673951101, 4693721761, 4694557141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart69 : residuesPart69.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart70 : List ℕ := [4744401481, 4757767561, 4771412101, 4781158201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart70 : residuesPart70.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart71 : List ℕ := [4783385881, 4814851861, 4825990261, 4829053321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart71 : residuesPart71.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart72 : List ℕ := [4834065601, 4841862481, 4853836261, 4858013161]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart72 : residuesPart72.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart73 : List ℕ := [4878897661, 4898668321, 4905908281, 4917882061]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart73 : residuesPart73.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart74 : List ℕ := [4922058961, 4950740341, 4957144921, 4966891021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart74 : residuesPart74.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart75 : List ℕ := [4969118701, 4973295601, 4974966361, 5014786141]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart75 : residuesPart75.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart76 : List ℕ := [5019798421, 5021190721, 5043745981, 5045416741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart76 : residuesPart76.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart77 : List ℕ := [5056555141, 5090248801, 5091641101, 5103614881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart77 : residuesPart77.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart78 : List ℕ := [5116424041, 5129233201, 5160699181, 5162091481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart78 : residuesPart78.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart79 : List ℕ := [5178242161, 5181305221, 5197455901, 5224744981]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart79 : residuesPart79.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart80 : List ℕ := [5226137281, 5242287961, 5250363301, 5302156861]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart80 : residuesPart80.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart81 : List ℕ := [5322205981, 5344761241, 5352836581, 5367038041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart81 : residuesPart81.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart82 : List ℕ := [5392656361, 5408807041, 5436096121, 5436653041]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart82 : residuesPart82.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart83 : List ℕ := [5437488421, 5453639101, 5507938801, 5524089481]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart83 : residuesPart83.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart84 : List ℕ := [5549707801, 5571984601, 5594539861, 5596210621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart84 : residuesPart84.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart85 : List ℕ := [5597602921, 5664990241, 5667217921, 5700076201]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart85 : residuesPart85.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart86 : List ℕ := [5712049981, 5724302221, 5735440621, 5783335741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart86 : residuesPart86.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart87 : List ℕ := [5788904941, 5799486421, 5808118681, 5825104741]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart87 : residuesPart87.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart88 : List ℕ := [5852950741, 5858798401, 5859355321, 5895555121]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart88 : residuesPart88.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart89 : List ℕ := [5903630461, 5940387181, 5943450241, 5959600921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart89 : residuesPart89.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart90 : List ℕ := [5980485421, 6010837561, 6044531221, 6071541841]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart90 : residuesPart90.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart91 : List ℕ := [6083515621, 6134195341, 6145333741, 6158142901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart91 : residuesPart91.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart92 : List ℕ := [6160370581, 6170952061, 6179027401, 6206038021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart92 : residuesPart92.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart93 : List ℕ := [6218011801, 6230820961, 6250870081, 6275096101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart93 : residuesPart93.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart94 : List ℕ := [6294866761, 6319928161, 6327725041, 6339698821]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart94 : residuesPart94.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart95 : List ℕ := [6343875721, 6346103401, 6351951061, 6391770841]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart95 : residuesPart95.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart96 : List ℕ := [6403744621, 6410149201, 6467233501, 6478371901]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart96 : residuesPart96.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart97 : List ℕ := [6480599581, 6481434961, 6486447241, 6526267021]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart97 : residuesPart97.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart98 : List ℕ := [6531279301, 6537683881, 6550493041, 6551049961]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart98 : residuesPart98.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart99 : List ℕ := [6570263701, 6601729681, 6615095761, 6622335721]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart99 : residuesPart99.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart100 : List ℕ := [6667167781, 6672180061, 6699190681, 6708936781]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart100 : residuesPart100.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart101 : List ℕ := [6711164461, 6753768841, 6755996521, 6761844181]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart101 : residuesPart101.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart102 : List ℕ := [6781614841, 6814473121, 6826446901, 6830623801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart102 : residuesPart102.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart103 : List ℕ := [6833686861, 6849837541, 6877126621, 6878518921]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart103 : residuesPart103.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart104 : List ℕ := [6884923501, 6894669601, 6896897281, 6897732661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart104 : residuesPart104.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart105 : List ℕ := [6901074181, 6902744941, 6947577001, 6948969301]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart105 : residuesPart105.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart106 : List ℕ := [6960943081, 6973195321, 6986561401, 7018027381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart106 : residuesPart106.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart107 : List ℕ := [7019419681, 7082073181, 7088477761, 7089034681]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart107 : residuesPart107.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart108 : List ℕ := [7109083801, 7125234481, 7172294221, 7202089441]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart108 : residuesPart108.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart109 : List ℕ := [7224366241, 7248592261, 7249984561, 7259730661]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart109 : residuesPart109.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart110 : List ℕ := [7272539821, 7280615161, 7293424321, 7294816621]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart110 : residuesPart110.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart111 : List ℕ := [7320434941, 7332408721, 7336585621, 7365267001]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart111 : residuesPart111.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart112 : List ℕ := [7381417681, 7387822261, 7429312801, 7435717381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart112 : residuesPart112.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart113 : List ℕ := [7445463481, 7451868061, 7453538821, 7460500321]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart113 : residuesPart113.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart114 : List ℕ := [7522318441, 7592768821, 7594996501, 7595831881]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart114 : residuesPart114.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart115 : List ℕ := [7611982561, 7627854781, 7639271641, 7639828561]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart115 : residuesPart115.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart116 : List ℕ := [7640663941, 7652080801, 7656814621, 7716683521]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart116 : residuesPart116.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart117 : List ℕ := [7752883321, 7780729321, 7786576981, 7797715381]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart117 : residuesPart117.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart118 : List ℕ := [7800778441, 7823333701, 7831409041, 7868165761]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart118 : residuesPart118.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

private def residuesPart119 : List ℕ := [7870393441, 7915225501, 7938616141, 7972309801]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkedPart119 : residuesPart119.all (fun r => scan restMasks prefixMod r) = true := by decide +kernel

lemma append_scans (xs ys : List ℕ)
    (hx : xs.all (fun r => scan restMasks prefixMod r) = true)
    (hy : ys.all (fun r => scan restMasks prefixMod r) = true) :
    (xs++ys).all (fun r => scan restMasks prefixMod r) = true := by
  simp only [List.all_append,hx,hy,Bool.true_and]

def residues : List ℕ := ((((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ++ ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))))) ++ (((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ++ ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem all_chunks : residues.all (fun r => scan restMasks prefixMod r) = true := by
  exact (append_scans (((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ++ ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))))) (((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ++ ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))))) (append_scans ((((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) ++ (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))))) ((((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) ++ (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59))))) (append_scans (((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) ++ (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)))) (((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) ++ (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29)))) (append_scans ((residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ++ ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6))) (((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ++ ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14))) (append_scans (residuesPart0 ++ (residuesPart1 ++ residuesPart2)) ((residuesPart3 ++ residuesPart4) ++ (residuesPart5 ++ residuesPart6)) (append_scans residuesPart0 (residuesPart1 ++ residuesPart2) checkedPart0 (append_scans residuesPart1 residuesPart2 checkedPart1 checkedPart2)) (append_scans (residuesPart3 ++ residuesPart4) (residuesPart5 ++ residuesPart6) (append_scans residuesPart3 residuesPart4 checkedPart3 checkedPart4) (append_scans residuesPart5 residuesPart6 checkedPart5 checkedPart6))) (append_scans ((residuesPart7 ++ residuesPart8) ++ (residuesPart9 ++ residuesPart10)) ((residuesPart11 ++ residuesPart12) ++ (residuesPart13 ++ residuesPart14)) (append_scans (residuesPart7 ++ residuesPart8) (residuesPart9 ++ residuesPart10) (append_scans residuesPart7 residuesPart8 checkedPart7 checkedPart8) (append_scans residuesPart9 residuesPart10 checkedPart9 checkedPart10)) (append_scans (residuesPart11 ++ residuesPart12) (residuesPart13 ++ residuesPart14) (append_scans residuesPart11 residuesPart12 checkedPart11 checkedPart12) (append_scans residuesPart13 residuesPart14 checkedPart13 checkedPart14)))) (append_scans ((residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ++ ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21))) (((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ++ ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29))) (append_scans (residuesPart15 ++ (residuesPart16 ++ residuesPart17)) ((residuesPart18 ++ residuesPart19) ++ (residuesPart20 ++ residuesPart21)) (append_scans residuesPart15 (residuesPart16 ++ residuesPart17) checkedPart15 (append_scans residuesPart16 residuesPart17 checkedPart16 checkedPart17)) (append_scans (residuesPart18 ++ residuesPart19) (residuesPart20 ++ residuesPart21) (append_scans residuesPart18 residuesPart19 checkedPart18 checkedPart19) (append_scans residuesPart20 residuesPart21 checkedPart20 checkedPart21))) (append_scans ((residuesPart22 ++ residuesPart23) ++ (residuesPart24 ++ residuesPart25)) ((residuesPart26 ++ residuesPart27) ++ (residuesPart28 ++ residuesPart29)) (append_scans (residuesPart22 ++ residuesPart23) (residuesPart24 ++ residuesPart25) (append_scans residuesPart22 residuesPart23 checkedPart22 checkedPart23) (append_scans residuesPart24 residuesPart25 checkedPart24 checkedPart25)) (append_scans (residuesPart26 ++ residuesPart27) (residuesPart28 ++ residuesPart29) (append_scans residuesPart26 residuesPart27 checkedPart26 checkedPart27) (append_scans residuesPart28 residuesPart29 checkedPart28 checkedPart29))))) (append_scans (((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) ++ (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)))) (((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) ++ (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)))) (append_scans ((residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ++ ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36))) (((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ++ ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44))) (append_scans (residuesPart30 ++ (residuesPart31 ++ residuesPart32)) ((residuesPart33 ++ residuesPart34) ++ (residuesPart35 ++ residuesPart36)) (append_scans residuesPart30 (residuesPart31 ++ residuesPart32) checkedPart30 (append_scans residuesPart31 residuesPart32 checkedPart31 checkedPart32)) (append_scans (residuesPart33 ++ residuesPart34) (residuesPart35 ++ residuesPart36) (append_scans residuesPart33 residuesPart34 checkedPart33 checkedPart34) (append_scans residuesPart35 residuesPart36 checkedPart35 checkedPart36))) (append_scans ((residuesPart37 ++ residuesPart38) ++ (residuesPart39 ++ residuesPart40)) ((residuesPart41 ++ residuesPart42) ++ (residuesPart43 ++ residuesPart44)) (append_scans (residuesPart37 ++ residuesPart38) (residuesPart39 ++ residuesPart40) (append_scans residuesPart37 residuesPart38 checkedPart37 checkedPart38) (append_scans residuesPart39 residuesPart40 checkedPart39 checkedPart40)) (append_scans (residuesPart41 ++ residuesPart42) (residuesPart43 ++ residuesPart44) (append_scans residuesPart41 residuesPart42 checkedPart41 checkedPart42) (append_scans residuesPart43 residuesPart44 checkedPart43 checkedPart44)))) (append_scans ((residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ++ ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51))) (((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ++ ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59))) (append_scans (residuesPart45 ++ (residuesPart46 ++ residuesPart47)) ((residuesPart48 ++ residuesPart49) ++ (residuesPart50 ++ residuesPart51)) (append_scans residuesPart45 (residuesPart46 ++ residuesPart47) checkedPart45 (append_scans residuesPart46 residuesPart47 checkedPart46 checkedPart47)) (append_scans (residuesPart48 ++ residuesPart49) (residuesPart50 ++ residuesPart51) (append_scans residuesPart48 residuesPart49 checkedPart48 checkedPart49) (append_scans residuesPart50 residuesPart51 checkedPart50 checkedPart51))) (append_scans ((residuesPart52 ++ residuesPart53) ++ (residuesPart54 ++ residuesPart55)) ((residuesPart56 ++ residuesPart57) ++ (residuesPart58 ++ residuesPart59)) (append_scans (residuesPart52 ++ residuesPart53) (residuesPart54 ++ residuesPart55) (append_scans residuesPart52 residuesPart53 checkedPart52 checkedPart53) (append_scans residuesPart54 residuesPart55 checkedPart54 checkedPart55)) (append_scans (residuesPart56 ++ residuesPart57) (residuesPart58 ++ residuesPart59) (append_scans residuesPart56 residuesPart57 checkedPart56 checkedPart57) (append_scans residuesPart58 residuesPart59 checkedPart58 checkedPart59)))))) (append_scans ((((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) ++ (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))))) ((((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) ++ (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119))))) (append_scans (((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) ++ (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)))) (((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) ++ (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89)))) (append_scans ((residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ++ ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66))) (((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ++ ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74))) (append_scans (residuesPart60 ++ (residuesPart61 ++ residuesPart62)) ((residuesPart63 ++ residuesPart64) ++ (residuesPart65 ++ residuesPart66)) (append_scans residuesPart60 (residuesPart61 ++ residuesPart62) checkedPart60 (append_scans residuesPart61 residuesPart62 checkedPart61 checkedPart62)) (append_scans (residuesPart63 ++ residuesPart64) (residuesPart65 ++ residuesPart66) (append_scans residuesPart63 residuesPart64 checkedPart63 checkedPart64) (append_scans residuesPart65 residuesPart66 checkedPart65 checkedPart66))) (append_scans ((residuesPart67 ++ residuesPart68) ++ (residuesPart69 ++ residuesPart70)) ((residuesPart71 ++ residuesPart72) ++ (residuesPart73 ++ residuesPart74)) (append_scans (residuesPart67 ++ residuesPart68) (residuesPart69 ++ residuesPart70) (append_scans residuesPart67 residuesPart68 checkedPart67 checkedPart68) (append_scans residuesPart69 residuesPart70 checkedPart69 checkedPart70)) (append_scans (residuesPart71 ++ residuesPart72) (residuesPart73 ++ residuesPart74) (append_scans residuesPart71 residuesPart72 checkedPart71 checkedPart72) (append_scans residuesPart73 residuesPart74 checkedPart73 checkedPart74)))) (append_scans ((residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ++ ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81))) (((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ++ ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89))) (append_scans (residuesPart75 ++ (residuesPart76 ++ residuesPart77)) ((residuesPart78 ++ residuesPart79) ++ (residuesPart80 ++ residuesPart81)) (append_scans residuesPart75 (residuesPart76 ++ residuesPart77) checkedPart75 (append_scans residuesPart76 residuesPart77 checkedPart76 checkedPart77)) (append_scans (residuesPart78 ++ residuesPart79) (residuesPart80 ++ residuesPart81) (append_scans residuesPart78 residuesPart79 checkedPart78 checkedPart79) (append_scans residuesPart80 residuesPart81 checkedPart80 checkedPart81))) (append_scans ((residuesPart82 ++ residuesPart83) ++ (residuesPart84 ++ residuesPart85)) ((residuesPart86 ++ residuesPart87) ++ (residuesPart88 ++ residuesPart89)) (append_scans (residuesPart82 ++ residuesPart83) (residuesPart84 ++ residuesPart85) (append_scans residuesPart82 residuesPart83 checkedPart82 checkedPart83) (append_scans residuesPart84 residuesPart85 checkedPart84 checkedPart85)) (append_scans (residuesPart86 ++ residuesPart87) (residuesPart88 ++ residuesPart89) (append_scans residuesPart86 residuesPart87 checkedPart86 checkedPart87) (append_scans residuesPart88 residuesPart89 checkedPart88 checkedPart89))))) (append_scans (((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) ++ (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)))) (((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) ++ (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)))) (append_scans ((residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ++ ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96))) (((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ++ ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104))) (append_scans (residuesPart90 ++ (residuesPart91 ++ residuesPart92)) ((residuesPart93 ++ residuesPart94) ++ (residuesPart95 ++ residuesPart96)) (append_scans residuesPart90 (residuesPart91 ++ residuesPart92) checkedPart90 (append_scans residuesPart91 residuesPart92 checkedPart91 checkedPart92)) (append_scans (residuesPart93 ++ residuesPart94) (residuesPart95 ++ residuesPart96) (append_scans residuesPart93 residuesPart94 checkedPart93 checkedPart94) (append_scans residuesPart95 residuesPart96 checkedPart95 checkedPart96))) (append_scans ((residuesPart97 ++ residuesPart98) ++ (residuesPart99 ++ residuesPart100)) ((residuesPart101 ++ residuesPart102) ++ (residuesPart103 ++ residuesPart104)) (append_scans (residuesPart97 ++ residuesPart98) (residuesPart99 ++ residuesPart100) (append_scans residuesPart97 residuesPart98 checkedPart97 checkedPart98) (append_scans residuesPart99 residuesPart100 checkedPart99 checkedPart100)) (append_scans (residuesPart101 ++ residuesPart102) (residuesPart103 ++ residuesPart104) (append_scans residuesPart101 residuesPart102 checkedPart101 checkedPart102) (append_scans residuesPart103 residuesPart104 checkedPart103 checkedPart104)))) (append_scans ((residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ++ ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111))) (((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ++ ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119))) (append_scans (residuesPart105 ++ (residuesPart106 ++ residuesPart107)) ((residuesPart108 ++ residuesPart109) ++ (residuesPart110 ++ residuesPart111)) (append_scans residuesPart105 (residuesPart106 ++ residuesPart107) checkedPart105 (append_scans residuesPart106 residuesPart107 checkedPart106 checkedPart107)) (append_scans (residuesPart108 ++ residuesPart109) (residuesPart110 ++ residuesPart111) (append_scans residuesPart108 residuesPart109 checkedPart108 checkedPart109) (append_scans residuesPart110 residuesPart111 checkedPart110 checkedPart111))) (append_scans ((residuesPart112 ++ residuesPart113) ++ (residuesPart114 ++ residuesPart115)) ((residuesPart116 ++ residuesPart117) ++ (residuesPart118 ++ residuesPart119)) (append_scans (residuesPart112 ++ residuesPart113) (residuesPart114 ++ residuesPart115) (append_scans residuesPart112 residuesPart113 checkedPart112 checkedPart113) (append_scans residuesPart114 residuesPart115 checkedPart114 checkedPart115)) (append_scans (residuesPart116 ++ residuesPart117) (residuesPart118 ++ residuesPart119) (append_scans residuesPart116 residuesPart117 checkedPart116 checkedPart117) (append_scans residuesPart118 residuesPart119 checkedPart118 checkedPart119)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 12809161 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 57641221 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 64045801 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 89664121 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 134496181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 147305341 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 160114501 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 192137401 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 204946561 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 224160301 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner0_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 268992361 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece0 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 1 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((1+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (1+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_inner0_0
  · rfl
  · exact prefix_inner0_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_2
  · exact prefix_inner0_3
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_4
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_5
  · rfl
  · exact prefix_inner0_6
  · rfl
  · exact prefix_inner0_7
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_8
  · rfl
  · exact prefix_inner0_9
  · rfl
  · rfl
  · exact prefix_inner0_10
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner0_11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 9746101 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 16150681 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 41769001 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 86601061 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 99410221 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 112219381 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 144242281 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 157051441 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 176265181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 221097241 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 227501821 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner1_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 240310981 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece1 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 3341521 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((3341521+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (3341521+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · rfl
  · exact prefix_inner1_0
  · exact prefix_inner1_1
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_3
  · rfl
  · exact prefix_inner1_4
  · rfl
  · exact prefix_inner1_5
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_6
  · rfl
  · exact prefix_inner1_7
  · rfl
  · rfl
  · exact prefix_inner1_8
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner1_9
  · exact prefix_inner1_10
  · rfl
  · exact prefix_inner1_11
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 17821441 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 62653501 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 75462661 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 88271821 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 120294721 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 133103881 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 152317621 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 197149681 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 203554261 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 216363421 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 261195481 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner2_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 267600061 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece2 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 5012281 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((5012281+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (5012281+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · rfl
  · rfl
  · exact prefix_inner2_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_1
  · rfl
  · exact prefix_inner2_2
  · rfl
  · exact prefix_inner2_3
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_4
  · rfl
  · exact prefix_inner2_5
  · rfl
  · rfl
  · exact prefix_inner2_6
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_7
  · exact prefix_inner2_8
  · rfl
  · exact prefix_inner2_9
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner2_10
  · exact prefix_inner2_11
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_0 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 5569201 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_1 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 11973781 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_2 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 24782941 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_3 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 69615001 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_4 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 76019581 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_5 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 101637901 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_6 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 146469961 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_7 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 159279121 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_8 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 172088281 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_9 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 204111181 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_10 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 216920341 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem prefix_inner3_11 : walk (fun r => decide (r ∈ residues)) [(29,6588774)] (278460*23*43) 236134081 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_piece3 : walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)] (278460*23) 5569201 = true := by
  change (List.range 43).all (fun t =>
    if fastBit 340798646 ((5569201+278460*23*t)%43) then
      walk (fun r => decide (r ∈ residues)) [(29,6588774)]
        (278460*23*43) (5569201+278460*23*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 43 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_inner3_0
  · exact prefix_inner3_1
  · rfl
  · exact prefix_inner3_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_3
  · exact prefix_inner3_4
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_5
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_6
  · rfl
  · exact prefix_inner3_7
  · rfl
  · exact prefix_inner3_8
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_inner3_9
  · rfl
  · exact prefix_inner3_10
  · rfl
  · rfl
  · exact prefix_inner3_11
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prefix_checked : walk (fun r => decide (r ∈ residues)) prefixMasks 278460 1 = true := by
  change (List.range 23).all (fun t =>
    if fastBit 4178 ((1+278460*t)%23) then
      walk (fun r => decide (r ∈ residues)) [(43,340798646),(29,6588774)]
        (278460*23) (1+278460*t) else true) = true
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 23 := List.mem_range.mp ht
  interval_cases t
  · exact prefix_piece0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_piece1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prefix_piece2
  · rfl
  · exact prefix_piece3
  · rfl
  · rfl

end SierpinskiBitmapRange17

namespace SierpinskiBitmapRange17

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiFiniteRange17.passes (headMasks++tailMasks) n = true) :
    SierpinskiFiniteRange17.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiFiniteRange17.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
    simpa only [← List.append_assoc,heq] using hp
  have hpos : ∀ e ∈ prefixMasks, 0 < e.1 := by
    have h : prefixMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  have hmem : n%prefixMod ∈ residues := by
    apply walk_sound n (restMasks++tailMasks) prefixMod (fun r => decide (r ∈ residues))
      (n%prefixMod ∈ residues) (fun r hm _ hc => ?_) prefixMasks 278460 1
      (by decide) (by decide) hpos (by decide +kernel) prefix_checked hbase hp'
    simpa only [hm] using (of_decide_eq_true hc)
  have hrest : SierpinskiFiniteRange17.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiFiniteRange17.passes prefixMasks n = true ∧
        SierpinskiFiniteRange17.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiFiniteRange17.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

end SierpinskiBitmapRange17

namespace SierpinskiTypeI

/-- The least denominator also supplies two of its own divisors, with an exact
weighted sum divisible by its offset from p/5. -/
theorem ordered_certificate {p a d f e v : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hf : 0 < f) (hfit : p+f = 5*a*d*v) (hfac : f*e = 5*a^2*d+1)
    (hlarge : 10*a^2*d < p) (hoff : f ≤ 2*p) :
    let h := v*e-a
    let X := a*v*d
    let Y := h*v*d
    let Z := a*h*d*p
    0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z) := by
  let h := v*e-a
  let X := a*v*d
  let Y := h*v*d
  let Z := a*h*d*p
  change 0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z)
  have he : 0<e := by
    by_contra! he
    have ez : e=0 := by omega
    simp [ez] at hfac
  have hva : 2*a < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (5*a*d) bad
    nlinarith only [cmp,hfit,hlarge,Nat.zero_le f]
  have hv : 0<v := by omega
  have grow : v ≤ v*e := by
    simpa using Nat.mul_le_mul_left v (show 1 ≤ e by omega)
  have add : h+a=v*e := Nat.sub_add_cancel (by omega)
  have hha : a<h := by omega
  have hpos : 0<h := by omega
  have hX : 5*X=p+f := by dsimp [X]; nlinarith only [hfit]
  have one : 1 ≤ a*d := Nat.mul_pos ha hd
  have modulus : 5 ≤ 5*a*d := by nlinarith only [one]
  have c := Nat.mul_le_mul_right v modulus
  have small : v<p := by omega
  have cap : p ≤ a*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤a by omega)
  have weight : f*h=v+p*a := by
    have s := congrArg (fun n : ℕ => n*a) hfit
    have t := congrArg (fun n : ℕ => n*v) hfac
    have u := congrArg (fun n : ℕ => f*n) add
    nlinarith only [s,t,u]
  refine ⟨by dsimp [X]; positivity, ?_, ?_, by omega, by omega, by omega,
    ⟨a*d, by dsimp [X]; ring⟩, ⟨v*d, by dsimp [X]; ring⟩, weight.symm, ?_⟩
  · have cmp := Nat.mul_lt_mul_of_pos_right hha (Nat.mul_pos hv hd)
    simpa only [X,Y,Nat.mul_assoc] using cmp
  · have cmp := Nat.mul_lt_mul_of_pos_right (small.trans_le cap) (Nat.mul_pos hpos hd)
    simpa only [Y,Z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cmp
  · calc
      5*X*Y*Z = (p+f)*(Y*Z) := by rw [←hX]; ring
      _ = p*(Y*Z)+(f*h)*(a*h*v*d^2*p) := by dsimp [Y,Z]; ring
      _ = p*(X*Y+X*Z+Y*Z) := by rw [weight]; dsimp [X,Y,Z]; ring

end SierpinskiTypeI

namespace SierpinskiFiniteRange17



set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem bounded_families :
    families.all (fun t => decide
      (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
       10*t.1^2*t.2.1 ≤ 56121610 ∧ t.2.2 ≤ 491934)) = true := by decide +kernel

/-- The numeric family bounds remain part of the extracted witness, including
when the masked input is composite. -/
theorem bounded_parameters {p : ℕ} (hn : p ≠ 1) (hg : good p = true) :
    ∃ a d f : ℕ, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f ∧
      10*a^2*d ≤ 56121610 ∧ f ≤ 491934 := by
  have h : p = 1 ∨ families.any (fits p) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  obtain ⟨⟨a,d,f⟩,mem,hit⟩ := List.any_eq_true.mp (h.resolve_left hn)
  have hv := List.all_eq_true.mp bounded_families (a,d,f) mem
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    10*a^2*d ≤ 56121610 ∧ f ≤ 491934) = true at hv
  change decide (5*a*d ∣ p+f) = true at hit
  obtain ⟨ha,hd,hf,hdiv,hsize,hoff⟩ := of_decide_eq_true hv
  exact ⟨a,d,f,ha,hd,hf,hdiv,of_decide_eq_true hit,hsize,hoff⟩

end SierpinskiFiniteRange17

namespace SierpinskiBitmapRange17

/-- All 25 canonical masks and a single congruence suffice for these bounded,
ordered witnesses throughout the finite interval; no primality test is needed. -/
theorem ordered_window {p : ℕ} (hl : 56121610 < p) (hu : p ≤ bound)
    (base : p%278460 = 1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w := by
  have good := checked_good hu base masks
  obtain ⟨a,d,f,ha,hd,hf,hdiv,hnum,hsize,hoff⟩ :=
    SierpinskiFiniteRange17.bounded_parameters (by omega) good
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨v,hv⟩ := hnum
  obtain ⟨xx,xy,yz,below,above,offset,dv,da,weight,fraction⟩ :=
    SierpinskiTypeI.ordered_certificate ha hd hf hv he.symm (hsize.trans_lt hl) (by omega)
  refine ⟨_,_,_,v,a,xx,xy,yz,fraction,below,above,dv,da,?_⟩
  rw [offset]
  exact ⟨v*e-a,weight⟩

end SierpinskiBitmapRange17

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1.H1 := by
  intro p low high base masks
  have pass : SierpinskiFiniteRange17.passes
      (SierpinskiBitmapRange17.headMasks++SierpinskiBitmapRange17.tailMasks) p = true := by
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at masks
    simp only [SierpinskiFiniteRange17.passes,SierpinskiBitmapRange17.headMasks,
      SierpinskiBitmapRange17.tailMasks,List.cons_append,List.nil_append,List.all_cons,
      List.all_nil,Bool.and_true,Bool.and_eq_true]
    tauto
  obtain ⟨x,_,_,u,w,_,_,_,_,lo,hi,du,dw,weighted⟩ :=
    SierpinskiBitmapRange17.ordered_window (by omega : 56121610 < p) high base pass
  exact ⟨x,lo,hi,u,w,du,dw,Or.inr weighted⟩

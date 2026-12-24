import OMAReductions.R_oeis_a215895_R1

-- Reduction oeis-a215895.R1.H1.R1 of step oeis-a215895.R1.H1
-- Credit: @ksepehr

namespace OMA.R_oeis_a215895_R1_H1_R1

open Finset
open private obstruction from OMAReductions.R_oeis_a215895_R1

/- A seven-term prime progression either has step divisible by 210
or starts at 7. The first type can be tested by shifting a single row
of prime bits. The second type can cross rows, and only its contribution
outside the first type matters.

We prove the exact disjoint accounting identity, the need for each of
22 corrections, and the endpoint statement. A cover of the 150051
possible ordinary step indices at the endpoint uses 723 congruence rows.
The remaining checks are two independent finite counts. The code adapts
the one-sided bit checks from PR 278937 to a moving center and a double
length prime table. The parent obstruction is due to @thatoneguy006. -/

/-- Store the primes in rows modulo 210. A center reads three entries on each
side, so the prime rows extend to twice the bound. The table being counted
contains only the first half. -/
def H1 : Prop :=
  ∃ P M : ℕ → ℕ,
    (∀ r < 210, ∀ q < 900310, (P r).testBit q = true ↔
      210*q+r ≤ 189064994 ∧ (210*q+r).Prime) ∧
    (∀ r < 210, M r =
      let A := fun s : ℕ =>
        let a := P r &&& (P r >>> s)
        let b := a &&& (a >>> (2*s))
        (b &&& (b >>> (3*s))) <<< (3*s)
      Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) 150051) ∧
    (((range 210 ×ˢ range 450155).filter fun x =>
      210*x.2+x.1 ≤ 94532497 ∧
      ((P x.1).testBit x.2 && !((M x.1).testBit x.2)) = true).card = 130655)

/-- Exhaust the progressions starting at seven. The twenty-two listed centers
are proved below to need that start. The rest must have an ordinary spacing. -/
def H2 : Prop :=
  ∀ m ∈ Icc 1 1050361, (∀ i ∈ Icc 1 6, (7+30*m*i).Prime) →
    90*m+7 ∉ ({457, 8287, 10357, 27457, 42577, 60127, 63727, 190807, 230137, 352267, 367027, 402757, 553417, 553867, 569077, 711187, 824497, 936007, 1496707, 2036257, 3043627, 5201467} : Finset ℕ) →
    ∃ s ∈ Icc 1 ((90*m+7)/630),
      ∀ i ∈ Icc 1 3, (90*m+7-i*(210*s)).Prime ∧ (90*m+7+i*(210*s)).Prime

/-- A word of equally spaced bits contains only multiples of the spacing. -/
lemma only_multiples (d j k : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 1
       (fun i t => t ||| (t <<< (d*2^i))) j).testBit k = true) : d ∣ k := by
  induction j generalizing k with
  | zero =>
    change (1 : ℕ).testBit k = true at h
    rw [← pow_zero 2,Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst k
    exact dvd_zero d
  | succ j ih =>
    let t := Nat.rec (motive := fun _ => ℕ) 1 (fun i x => x ||| (x <<< (d*2^i))) j
    change (t ||| (t <<< (d*2^j))).testBit k = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨le,b⟩
    · exact ih k h
    · have aux := dvd_add (ih _ b) (dvd_mul_right d (2^j))
      rwa [Nat.sub_add_cancel le] at aux

lemma divisor_obstruction {p d c a s : ℕ}
    (hd : 1 < d) (le : a ≤ s) (small : d < p - c*s)
    (h : d ∣ p - c*a) (inc : d ∣ s-a) : ¬ (p - c*s).Prime := by
  intro hp
  have div : d ∣ p - c*s := by
    have aux := Nat.dvd_sub h (dvd_mul_of_dvd_right inc c)
    rwa [Nat.mul_sub, Nat.sub_sub, Nat.add_sub_of_le (Nat.mul_le_mul_left c le)] at aux
  have := (hp.eq_one_or_self_of_dvd d div).resolve_left hd.ne'
  omega


lemma divisor_right {p d c a s : ℕ}
    (hd : 1 < d) (le : a ≤ s) (small : d < p)
    (h : d ∣ p+c*a) (inc : d ∣ s-a) : ¬ (p+c*s).Prime := by
  intro pr
  have div : d ∣ p+c*s := by
    have aux := dvd_add h (dvd_mul_of_dvd_right inc c)
    rwa [add_assoc, ← mul_add, Nat.add_sub_of_le le] at aux
  have := (pr.eq_one_or_self_of_dvd d div).resolve_left hd.ne'
  omega

/-- Positions 1 to 3 are left of the center. Positions 4 to 6 are to its right.
A congruence class of spacings is discarded only where the term strictly
exceeds its displayed divisor. -/
lemma covered_row (p n i d a s : ℕ)
    (hit : (if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ (if i ≤ 3 then p-i*210*a else p+(i-3)*210*a) then
      ((Nat.rec (motive := fun _ => ℕ) 1 (fun j t => t ||| (t <<< (d*2^j)))
        ((n/d).log2+1)) <<< a) &&&
          ((1 <<< ((if i ≤ 3 then min n ((p-d-1)/(i*210)) else n) + 1))-1)
      else (0 : ℕ)).testBit s = true) :
    ¬ (∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime) := by
  by_cases good : 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ (if i ≤ 3 then p-i*210*a else p+(i-3)*210*a)
  · rw [if_pos good] at hit
    obtain ⟨li,hi,hd,hp,dvd⟩ := good
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
      decide_eq_true_eq] at hit
    obtain ⟨⟨le,step⟩,small⟩ := hit

    have inc := only_multiples d ((n/d).log2+1) (s-a) step
    intro terms
    by_cases left : i ≤ 3
    · rw [if_pos left] at dvd small
      have b : s ≤ (p-d-1)/(i*210) := by omega
      have u := (Nat.le_div_iff_mul_le (by omega : 0 < i*210)).mp b
      rw [mul_comm] at u
      have pr := (terms i (mem_Icc.mpr ⟨li,left⟩)).1
      rw [← mul_assoc] at pr
      exact divisor_obstruction hd le (by omega) dvd inc pr
    · rw [if_neg left] at dvd
      have pr := (terms (i-3) (mem_Icc.mpr ⟨by omega,by omega⟩)).2
      rw [← mul_assoc] at pr
      exact divisor_right hd le hp dvd inc pr
  · rw [if_neg good] at hit
    simp at hit

lemma accum_bit (A : ℕ → ℕ) (k s : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A j) k).testBit s = true) :
    ∃ j < k, (A j).testBit s = true := by
  induction k with
  | zero => change (0:ℕ).testBit s = true at h; simp at h
  | succ k ih =>
    let prev := Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A j) k
    change (prev ||| A k).testBit s = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,lj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    · exact ⟨k,by omega,h⟩

/-- Kernel-checkable certificate of failure for all steps up to n. Records
use 3 bits for the term number and 14 bits each for the divisor and offset. -/
lemma obstruction_certificate (p n count data : ℕ)
    (cert : (Nat.rec (motive := fun _ => ℕ) 0 (fun j t =>
      let v := data >>> (31*j)
      let i := (v >>> 28) &&& 7
      let d := (v >>> 14) &&& 16383
      let a := v &&& 16383
      t ||| (if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ (if i ≤ 3 then p-i*210*a else p+(i-3)*210*a) then
        ((Nat.rec (motive := fun _ => ℕ) 1 (fun z w => w ||| (w <<< (d*2^z)))
          ((n/d).log2+1)) <<< a) &&&
            ((1 <<< ((if i ≤ 3 then min n ((p-d-1)/(i*210)) else n) + 1))-1)
        else 0)) count) = (((1 <<< n) - 1) <<< 1)) :
    ¬ ∃ s ∈ Icc 1 n, ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime := by
  rintro ⟨s,hs,terms⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp hs
  have hit : ((((1:ℕ) <<< n)-1) <<< 1).testBit s = true := by
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    omega
  rw [← cert] at hit
  let A := fun j =>
    let v := data >>> (31*j)
    let i := (v >>> 28) &&& 7
    let d := (v >>> 14) &&& 16383
    let a := v &&& 16383
    if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ (if i ≤ 3 then p-i*210*a else p+(i-3)*210*a) then
        ((Nat.rec (motive := fun _ => ℕ) 1 (fun z w => w ||| (w <<< (d*2^z)))
          ((n/d).log2+1)) <<< a) &&&
            ((1 <<< ((if i ≤ 3 then min n ((p-d-1)/(i*210)) else n) + 1))-1)
    else 0
  obtain ⟨j,_,h⟩ := accum_bit A count s hit
  let v := data >>> (31*j)
  have no := covered_row p n ((v >>> 28) &&& 7)
    ((v >>> 14) &&& 16383) (v &&& 16383) s h
  exact no terms

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
lemma endpoint : (94532497 : ℕ).Prime ∧
    ¬ ((∃ s ∈ Icc 1 (94532497/630), ∀ i ∈ Icc 1 3, (94532497-i*(210*s)).Prime ∧ (94532497+i*(210*s)).Prime) ∨
       (∃ m ∈ Icc 1 1050361, 94532497 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime)) := by
  constructor
  · norm_num
  · rintro (h | ⟨m,_,eq,pr⟩)
    · exact obstruction_certificate 94532497 150051 723 0x12aeb98db5206968d9a7cf9b70fd8e775efd1572bce2505979b40882d11b21d5a1765b631d6b7d961dc40eab3a9ab4965525152c122a7657dc7938afb818595bb0d3f28de09335134aeba9ce9ec89357013b268a6d1547bc26648b199ca514711c121ce7f8d4084f4b47d69b708f5935ae1df2424d3b545ce876a97398ec329f99cb2537c38ec36286e98572cd8514519a5a210634040c0c63b8d270c310424980e1b312fa46e365dc8e448b9b152916a20f262c8cb20c58a8e6b0abd010914fe3e1229bc59885318cf84a5725d5147a213928e42fe44f58528c9e31b2c934623e9266c24f84c481d309550254929e074a253448f6495893b4905176210e23a9c2144202a419867d48210ec2101e20991fdc78ea3f588d687db0f048f86339d1ed468863ce8c54478d1c210f162c4a1de435383a884bb8745042c8e8a21221c4c034238480cd86fd16ba0df628261b6400843698c5cc6cd15a10d9a0a7a1aec10fc35084bf46a100f90cfe00b5194c5a0632383e1063d06ce8c5e2f54188c271830b846e4607168c8be61b6c172c5a722e5804885c901d68b66260916b40d8c2d583bac599032d8b2a27b216541dc22ca8771458f13710b1e059d1594533c2a880a88551134d8a5e12e314a42bd8293829d851b03590a2a1b8b14443036281817644ff03a709d6093b13ac3c4a27083df04e10f79099e1a3d12f44b2625e8660c4a907688952072b128c328c24088e18469048a08d21b35118c218a22e881d444f102e089e1e3d1114034221682b284271040884e1fc910941fca20c849d040f0f6208121caa102403ac20386ff83fd024307f6115d0fec143c1f8808c83f10e2307ca0f8a0f942ee61ef820483df060d07ae0c510f5c314a1e8858383cb0eba078e13130ecc35c41d6854d03a9045d871604460ddc1a0c1b980568371021f06da124c0db400161af82ae835f014f06b200a40d542a041aa840b83470322067604190cd403fa19583fcc32b075c865200fd0c74060c18984234301094606020d090c04160417c801082ef030b05ce03440b9c138617384ff02e30aa485c601d60b5c07f216b82b582cf001a859e004a0b3c2c62167857b42c50332058a0cc30b1423dc15e81ae82bd0070857a01c60acc273a15984a6c2b3010305560d9a0aac1742155807b42a50534854a005c0a8402fa14a818302950609052a0ea10a541138149830ec29304d5851a14010a34266c14180ba428305b284ee037109dc19b813584b8c26906c484d2020d0994193813281828265034b04be12cc097c24d612f800c425f004b04b201f1096419f612b802e8257053884ae022d09441d9c1258046c24b08a10496078c09041e54120805d823b004f0472041908e40b0411980f14223051d044606e508741ea410e8067820b01ce04160acb082c198410580b2420b02cb04120a6d08240ef810483bc820904688412015d07f40b740fe828cc1f7057883ee016507cc05e60f9821d41eb010983d60dfa079c07520f381d581df01e683be0d2a077c03aa0e981cb01d3072983a6001a074c0eec0e7820ac1cf0329839a08c207341a4c0e4805341c9048903920539072414e80e08062c1c1046d038206410704190a0dd8234c1bb03fd836e077a06dc08b20db822d81b1020a8362061b06c412f20d8805781af054a835e026106bc117c0d281a541a504ee034a068b06940d340d280d441a50351834604d1068c02ba0cc80ee419902ae8322040c064410240c88220818d0417030a00c5061402420c2827b817f02be02fe047305fc0d020bf81e3817b052682f6098405ec0e540bd8096417b025a02ea02d305d415740ba8291816f00d282de027405bc09c60b782774167055e02ce0a3b059c0fa40b380204167008202c20a160574009a0ae8178c15d055102ba05090574142c0ad81bd415b053602b609f9056c01ca0a881d0c151011b02960325052c09680a58258c14b039d029605ad04f40fa809e816e813d010c827a043604e4013a09c8173013900e58272093204e4080209c820141370136026e04d304dc09c409b81d5813302468266020404cc08060998144813303cf024a079d04940da8092811ec12500c9024a02590494096c08d8197011b00ad82360282046c078208d81e18119002a8232007c046401e608c821e8119042b022a051404540d1608a80e681150088822a0226043c00880878030c10f041d021e081e0434009a0868129010d006d821a082104340f2c08380f3410700ca020e0323041c08e408381aa4107028f02020645040402b808080acc10100e5020206b104040abc07d80cb40fb006a01f601a303ec096407d81c380f1023281e2069403c40b34078803e40f100fb01de007d03bc08e8077805ac0ef038101de030e03a406fa074806500e9019181d203d203a40b72074810b80e5013e81ca002403940086072812c80e5038481ca06ee038c015a071812300e300fd81c60672038c0522071814980df010a81be031b037c09d406f80f840df006701a600b5034c02180698084c0d302f501a60591034c091c063801140c70032018e00c3031c0bf4063817640c702bf018a02f5031408d806280aac0c5019d018a01c10314070c060812340c101e60182018b03040304060809040c10243017e00cd02fc085805f8096c0bf0299017e01d102fc074c05a809b40b50066016a019302d4068405a813840b5020f016604cd02cc08c805980cac0b300690166013902cc04ec056804d40ad00e6015a039302b4087405680e840ad00ef014e0465029c02b805380acc0a7006d014e03e1029c051c051802d40a3008601460213028c08d4051810440a30187013a02ed027403d804e80f4c09d0101013a03010274023c04b80e94097005e012e0173025c023404b8100409701a7012a0295025407b804a80c2c095010d012a00d10254034c04580df408b0186011601bb022c01c40458054408b015301120095022401b8044806cc08901dd011203710224053c041806b4083003a010600e3020c04e404180ea4083019f00fe037d01fc067803f809ec07f004100fe00c101fc030c038802f4071016e00e2022b01c405a4038802c407100b300da028501b400b8036802cc06d007500da031101b4057c0358071406b015200d601eb01ac0334035802e406b00bb00ce032d019c064803380c2c067000900ce0019019c006c03280854065018e00ca030b0194023403280044065001300c201fd018402e803080b8c061008900c201990184005c02c8083405900d600b2008b0164018402c80484059012300a60125014c03680298032c05300bd00a600e9014c03ac0278047404f0036009e00d3013c02c40278084404f00d7009201c5012400b8024802cc0490045009201f10124033c02380894047007e008e01f3011c00340238050404700270086001d010c02680218012c0430101008600e9010c03ac01e8019403d004a007a012300f4031401e8056403d0067007601bd00ec035801d805ec03b00110076003100ec00cc01a8013403500a2006a00db00d402c401a801a4035006b005e009500bc01b8017800ec02f0075005e00a100bc028c0158041402b00160056005300ac00b4015804c402b0087005200fd00a401a80148016c02900290052007900a401ec012803140250092004a011b009400d401280024025000b003e002d007c017800f801ec01f0069003e0041007c010c00e8003401d0042003a001b007401c400e801a401d006b002e009d005c011800b8016c0170011002e0031005c00cc00980134013001200260043004c00a4009801e4013002f0022007d004400e80088016c0110009002200190044006c0068003400d0022001a001b003400c4006800a400d002b00160035002c0098005800ec00b001500160011002c004 (by decide +kernel) h
    · have one := pr 1 (by decide)
      rw [show m = 1050361 by omega] at one
      exact (by norm_num : ¬ (31510837 : ℕ).Prime) one

/-- The only way a seven-prime progression can cross classes modulo 210
is to begin at seven. We use the parent reduction's small-prime obstruction. -/
lemma center_split (p t : ℕ) (ht : 0 < t) (lo : 90*t ≤ p)
    (h : ∀ i < 7, (p-90*t+i*(30*t)).Prime) : 7 ∣ t ∨ p = 7+90*t := by
  have w := obstruction (by omega : 0 < 30*t) (by decide : Nat.Prime 7) le_rfl h
  rcases w with div|eq
  · exact Or.inl (((by decide : Nat.Prime 7).dvd_mul.mp div).resolve_left (by decide))
  · exact Or.inr (by omega)

lemma split_at (p : ℕ) (lim : p ≤ 94532497) :
    (p.Prime ∧ ∀ t ∈ Finset.Icc 1 (p/90), ¬ ((p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime)) ↔
    p.Prime ∧ ¬ ((∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime) ∨
      (∃ m ∈ Icc 1 1050361, p = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime)) := by
  constructor
  · rintro ⟨hp,none⟩
    refine ⟨hp,?_⟩
    rintro (⟨s,hs,terms⟩ | ⟨m,hm,eq,terms⟩)
    · obtain ⟨lo,hi⟩ := mem_Icc.mp hs
      have a := terms 1 (by decide)
      have b := terms 2 (by decide)
      have c := terms 3 (by decide)
      apply none (7*s) (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [show 30*(7*s) = 210*s by omega]
      exact ⟨c.1,b.1,a.1,a.2,b.2,c.2⟩
    · obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      apply none m (mem_Icc.mpr ⟨by omega,by omega⟩)
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · rw [show p-3*(30*m) = 7 by omega]
        decide
      · convert terms 1 (by decide) using 1
        omega
      · convert terms 2 (by decide) using 1
        omega
      · convert terms 4 (by decide) using 1
        omega
      · convert terms 5 (by decide) using 1
        omega
      · convert terms 6 (by decide) using 1
        omega
  · rintro ⟨hp,none⟩
    refine ⟨hp,?_⟩
    rintro t ht ⟨a,b,c,e,f,g⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    have seq : ∀ i < 7, (p-90*t+i*(30*t)).Prime := by
      intro i hi'
      interval_cases i
      · convert a using 1
        omega
      · convert b using 1
        omega
      · convert c using 1
        omega
      · convert hp using 1
        omega
      · convert e using 1
        omega
      · convert f using 1
        omega
      · convert g using 1
        omega
    apply none
    rcases center_split p t lo (by omega) seq with ⟨s,rfl⟩|eq
    · left
      refine ⟨s,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [show 30*(7*s)=210*s by omega] at a b c e f g
      intro i h
      obtain ⟨l,u⟩ := mem_Icc.mp h
      interval_cases i
      · exact ⟨c,e⟩
      · exact ⟨b,f⟩
      · exact ⟨a,g⟩
    · right
      refine ⟨t,mem_Icc.mpr ⟨lo,by omega⟩,by omega,?_⟩
      intro i hi'
      have cut := seq i (by have := mem_Icc.mp hi'; omega)
      rw [show p-90*t=7 by omega, mul_comm i] at cut
      exact cut

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_457 :
    (457 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (457/630), ∀ i ∈ Icc 1 3, (457-i*(210*s)).Prime ∧ (457+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 457 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 457 0 0 0x0 (by decide +kernel),
    5, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_8287 :
    (8287 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (8287/630), ∀ i ∈ Icc 1 3, (8287-i*(210*s)).Prime ∧ (8287+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 8287 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 8287 13 12 0x40098017800d0032001a0053003400140068010400d000f00160035002c0098005800ec00b001500160011002c004 (by decide +kernel),
    92, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_10357 :
    (10357 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (10357/630), ∀ i ∈ Icc 1 3, (10357-i*(210*s)).Prime ∧ (10357+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 10357 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 10357 16 13 0x1005c00a6009800ec0110012801a000c003400240068018400d002f0016004d002c0088005800ac00b000900160019002c006 (by decide +kernel),
    115, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_27457 :
    (27457 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (27457/630), ∀ i ∈ Icc 1 3, (27457-i*(210*s)).Prime ∧ (27457+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 27457 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 27457 43 20 0xc015801b40290078805200b10094009c00f8008c01d0021802e0015004400ec0068005400d000e001a0033003400b40068014400d001f0016003d002c00580058014c00b001100160031002c001 (by decide +kernel),
    305, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_42577 :
    (42577 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (42577/630), ∀ i ∈ Icc 1 3, (42577-i*(210*s)).Prime ∧ (42577+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 42577 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 42577 67 27 0x18095005e00a6011400ec006601580178025002a804a007e007c00b200e8012c017000e00260011004c011c00880114011003200220039004400ac0068009400d001a001a006300340094006800e400d00070016002d002c00280058008c00b001900160049002c007 (by decide +kernel),
    473, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_60127 :
    (60127 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (60127/630), ∀ i ∈ Icc 1 3, (60127-i*(210*s)).Prime ∧ (60127+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 60127 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 60127 95 28 0xc01a801b802b00a4803e00c4005c006600b802a401700470026004d004c00480098010c01300288026005e0044002a00880070011001900220071004400bc0068009400d001a001a006300340094006800e400d00070016003d002c00580058014c00b001100160031002c001 (by decide +kernel),
    668, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_63727 :
    (63727 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (63727/630), ∀ i ∈ Icc 1 3, (63727-i*(210*s)).Prime ∧ (63727+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 63727 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 63727 101 30 0x201820322012404120238045402f003a003e0062007c019600e8028c017001d002e00b1005c015c009800d40130026002600960044006a0088013001100058022005a0044008c0068005400d000e001a0033003400b40068014400d001f00160035002c0098005800ec00b001500160011002c004 (by decide +kernel),
    708, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_190807 :
    (190807 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (190807/630), ∀ i ∈ Icc 1 3, (190807-i*(210*s)).Prime ∧ (190807+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 190807 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 190807 302 50 0x1016a046b0184051c02780178047006c808e01ee00d400a801a803c8035009a805e00db00bc01d60158026c0290015004a0111009401fa00f8013001f0048803e006e0074002a00e8007001d0019003a00d6005c012a00b800900170021802e002a005c013c00980214013001600260053004c0034009801c401300270022000d004400a80088006c011004100220039004400ec0068019400d0016001a0053003400140068010400d000f0016003d002c00580058014c00b001100160031002c001 (by decide +kernel),
    2120, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_230137 :
    (230137 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (230137/630), ∀ i ∈ Icc 1 3, (230137-i*(210*s)).Prime ∧ (230137+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 230137 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 230137 365 54 0x82c202c904540e08036804040650052809201ba00f400bc01d8043803500ba806a008200d4025201a802ac02f007d005e00bd00ac00d8015803540290041005200c900a4009a012802ec025008a803e007c007c01e600f802a401f0005803a009e005c012800b8010c0170015002e0099005c00fc00980214013001600260053004c0034009801c401300270022004d004400580088014c0110021002200610044007c0068013400d001e001a000b00340044006800c400d00330016004d002c0088005800ac00b000900160019002c006 (by decide +kernel),
    2557, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_352267 :
    (352267 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (352267/630), ∀ i ∈ Icc 1 3, (352267-i*(210*s)).Prime ∧ (352267+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 352267 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 352267 559 62 0x182f60171040407a207280bb40c5010d816604c401ac056a02c8024c0590136009e004a013c023801d8050803b009c8076009c00bc0112017803d402b0039005600ec00a40012014805100250079804a00da00940162012800f801f002e003e0013007c014400f803d801d003e803a00440074010600e801c401d0037002e0095005c004800b8010c0170015002e0099005c00fc00980094013001a00260063004c00f4009801a4013001f0022003d004400280088008c011002900220079004400dc0068019400d0016001a0053003400140068010400d000f00160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    3914, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_367027 :
    (367027 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (367027/630), ∀ i ∈ Icc 1 3, (367027-i*(210*s)).Prime ∧ (367027+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 367027 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 367027 582 59 0x1013903e281de016303bc082c06980cec0bf00ed80a601ea013c0198024807f804300fa007601b500d401ba0178022402f00360056006b00ac00a2015803d8029003a0052000b00a401b801280044025008e803e009b007c008400f8018401f0062003a00630074019400e802e401d0047002e005d005c005800b8014c0170031002e0091005c00dc009800b401300460026007b004c00e40098004401300130022001d004400d80088012c0110039002200210044008c0068013400d001e001a000b00340044006800c400d00330016003d002c00580058014c00b001100160031002c001 (by decide +kernel),
    4078, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_402757 :
    (402757 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (402757/630), ∀ i ∈ Icc 1 3, (402757-i*(210*s)).Prime ∧ (402757+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 402757 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 402757 639 67 0x101eb0272024a0182019c02a6032805b4061009e00b202c3016401e60298016805300eb00920036011c005602380850043008f007a016500f4005601e8022403b003e806a00eb00ac0242015802d8029002b004a00cd00940136012801880250048804a0126007c00fa00f800ec01f0041003e00c1007c011c00e8035401d002a003a00a30074003400e8026401d0027002e00a5005c007800b801cc017000d002e0081005c009c0098011401300320026002b004c00b4009800e4013003b0022003d004400280088008c011002900220079004400dc0068011400d0032001a005b003400540068002400d000b00160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    4475, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_553417 :
    (553417 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (553417/630), ∀ i ∈ Icc 1 3, (553417-i*(210*s)).Prime ∧ (553417+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 553417 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 553417 878 80 0xa10e82c3018504a5021e038e02d4084804a807ec08b01e4811602ae01b4001c0358015406b003e00d600f201ac05cc030808080610007009e005b013c044c024804c40470086808601c4010c02d601e805e403d004f006a00cd00d400b201a803f002f0068805e00ae00ac020a015800a802b009a8052012c00a40216014803c40290023004a00ed00940198012801ac0250023003e007d007c007800f801cc01f0041003e00c1007c011c00e802f401d0052003a005b0074006400e8012401d004b002e000d005c00d800b8006c0170059002e0051005c014c009800b401300460026007b004c00e40098004401300130022000d004400a80088006c011004100220039004400ec0068003400d0022001a001b003400c4006800a400d002b0016002d002c00280058008c00b001900160049002c007 (by decide +kernel),
    6149, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_553867 :
    (553867 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (553867/630), ∀ i ∈ Icc 1 3, (553867-i*(210*s)).Prime ∧ (553867+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 553867 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 553867 879 79 0x14223002c821a05dd02fc01a605980e4c09d010280fe0035019c02f6032806c80610025009e014d01240092024806f8047009d008e0184010c03e6021803080430093007a00b300f4027c01d8010c03b00cf006a017d00bc01680178058c02f00070056009d00ac0078015801cc02b0060805600ed00a40218014803280290023004a00bd00940104012802a40250017003e000d007c011800f8006c01f0079003e0071007c01cc00e801d401d0056003a006b007400f400e8010401d0043002e00a5005c007800b801cc017000d002e0081005c009c009800f4013000600260013004c00c400980244013004700220055004400f8008801ac011001d002200110044004c0068009400d001a001a006300340094006800e400d00070016004d002c0088005800ac00b000900160019002c006 (by decide +kernel),
    6154, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_569077 :
    (569077 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (569077/630), ∀ i ∈ Icc 1 3, (569077-i*(210*s)).Prime ∧ (569077+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 569077 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 569077 903 73 0x1074c0d9c0878123808b003580d6026101ac00ea033809a8065002580b200db012402780238008c04700ba00860179010c014a01d804e803b00508076014400d4008601a801f402f0041805e002e00ac00180158006c02b00ab0052010d00a401d2014803180250052804a00f400940174012800e4025003b003e00f5007c00e800f8038c01f0005003e0089007c003c00e802f401d0052003a005b0074006400e8012401d004b002e004d005c002800b8008c0170039002e00a9005c013c00980154013003e0026005b004c00940098008401300230022007d004400e80088016c0110009002200190044006c0068009400d001a001a006300340094006800e400d000700160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    6323, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_711187 :
    (711187 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (711187/630), ∀ i ∈ Icc 1 3, (711187-i*(210*s)).Prime ∧ (711187+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 711187 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 711187 1128 93 0x50bd40c9c0d8833501af0467029603c103ec0af6069815840c502a30166023902b4033c05380664097009a012a027401c40136038808ac06d00bc80d60203019402cc030807f0061017180b2005d014c008602980648053012d809201c10124016c021802e8043010b007a00ca00f4036201e805f403b00a90076008e00d4020601a802b802f009a805e005100bc01ba0158003002b00090056015100ac029c014803d402900118052005a00a4025201480434025005a004a003b009400a4012801e4025007b003e008d007c00a800f8028c01f0039003e00a9007c00bc00e8023401d002e003a00b3007400c400e8024401d001f002e00a5005c007800b801cc017000d002e0081005c009c009800f4013000600260013004c00c400980244013004700220045004400c8008800ec011002500220029004400ac006800b400d0006001a0013003400840068018400d002f00160035002c0098005800ec00b001500160011002c004 (by decide +kernel),
    7902, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_824497 :
    (824497 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (824497/630), ∀ i ∈ Icc 1 3, (824497-i*(210*s)).Prime ∧ (824497+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 824497 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 824497 1308 95 0x10223036904460db5079c0a0a063814340a30232813a005d025c018404a810f008900d90112037201fc05540388005806d011500da01e2019c04bc03080b70061013f008e002c011c00f80218010404300ef007a001500f4003801e800cc03d00ed007a01d100f4037a01d8009003b0021007601bd00d402f401a800c40350032805e013a00bc00820178021802b0006805600bc00ac00360158054802b00508056014600a4014a014803d0029004d805200a900a4016c01280174025008e004a010b009401a4012800440250013003e000d007c011800f8006c01f0079003e0071007c01cc00e800f401d0066003a00ab0074016400e8008401d0023002e005d005c005800b8014c0170031002e0091005c00dc00980134013001200260043004c00a4009801e4013002f0022001d004400d80088012c0110039002200210044008c0068013400d001e001a000b00340044006800c400d003300160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    9161, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_936007 :
    (936007 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (936007/630), ∀ i ∈ Icc 1 3, (936007-i*(210*s)).Prime ∧ (936007+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 936007 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 936007 1485 101 0x40ea41f460a580bf413d00b1821e02cb03a404d20718046c0c10097017e033202fc0262056810b009d01df01160214022c03b60458092c083002b00e20056019c052a03280604065001580c202b10184040c0298029804900b9809200da0124004a0238035004700d0808e009a010c01bc01e8010c03d00d5007a018e00ec02a601d8022803b00de806a00a300d4016201a801b802f0096005e008b00bc00a2017803d802b009e8056012c00ac01f60158008802b00188056006600a4007a014803f002900550052005100a4014c01280274025002a004a00a300940124012803640250047003e0055007c00f800f803cc01f0055003e0081007c001c00e8009401d001a003a00630074019400e802e401d0047002e0095005c004800b8010c0170015002e0099005c00fc00980074013003a0026004b004c0104009800a4013002b0022006d004400b8008800ac011001100220031004400cc0068003400d0022001a001b003400c4006800a400d002b0016004d002c0088005800ac00b000900160019002c006 (by decide +kernel),
    10400, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_1496707 :
    (1496707 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (1496707/630), ∀ i ∈ Icc 1 3, (1496707-i*(210*s)).Prime ∧ (1496707+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 1496707 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 1496707 2375 118 0x28b96069c115411a616e801f81eb07a9839a05f306c415680bd82e041390089026e041604cc06e20928210c10f029a021a019303c40e34074815380c500c2018a048602d401f804b80258071006280e2012301c4059403680a0806b011280ce00c60194033a03080b10061013d00c200490184012c02c804f0059007280a600bc014c02ec0278034404f0005009200cd011c02880238012c0470111008e00fe010c01e6021804a80430059007a015500ec01a801d8068c03b00590076010e00d402a601a8016803500af005e014500bc00d80178034c02f001d005e011100bc015c0158013402b008e005600db00ac02240158010402b00430052009d00a400880148020c02900590052010900a4019c01280234025001e004a007300940144012803c4025005f003e009d007c00d800f8034c01f0031003e0091007c005c00e801b401d0016003a00530074010400e8030401d004f002e0015005c003800b800cc0170055002e00a1005c011c009800d4013002600260093004c00d40098014401300070022003d004400280088008c011002900220079004400dc0068011400d0032001a005b003400540068002400d000b00160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    16630, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_2036257 :
    (2036257 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (2036257/630), ∀ i ∈ Icc 1 3, (2036257-i*(210*s)).Prime ∧ (2036257+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 2036257 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 2036257 3232 142 0x1866e0e850af42b04125806a421d017c839a016605fc0c460bf8177817505bd02de04db0544147409b80d0c11b02c9823207f6041c0e0a072808480e3033601be0241037c097c062808140c50181018a032e02fc014c05680d0c0a70183014600cc028c04b204e803b00950169812a03ba022c06c804480e8407f00fb00e2003b01c406aa036803a806d014200d602e301ac005803280668065006700c202150184002c02c80130059006d80b20281016403e802980348053011a809e00c4013c0304027806f804900fa809200a10124021a0238010c04700a9008e01f9011c037c02180470043009980860102010c0302021803b803d00c2807a005c00f4016601e801a803d00ca0076016b00ec02c401d800e403b003b006a00d500d4027801a803280350038806a00e600bc02ba0178053002f008d005e003100bc00cc015803f402b00660056003b00ac00c40158024402b00930052003500a400980148024c029008d0052010100a4017c012800340250052004a001b0094024401280224025008b003e0025007c006800f8018c01f006d003e00c9007c013c00e8015401d003e003a000b0074013400e801c401d0073002e006d005c008800b8020c0170029002e0079005c007c00980154013003e0026005b004c00940098008401300230022001d004400d80088012c0110039002200210044008c0068009400d001a001a006300340094006800e400d000700160055002c00480058010c00b000500160039002c003 (by decide +kernel),
    22625, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_3043627 :
    (3043627 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (3043627/630), ∀ i ∈ Icc 1 3, (3043627-i*(210*s)).Prime ∧ (3043627+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 3043627 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 3043627 4831 159 0x14623037f08d206040eb40656180834b02cf0112054202ac0964126c10480f181c1029e8362024105bc150a0b381d6415100c6827a08bb04dc0d9a09980f5810d0321820203990404058607d812ec0ef02cf01d20031037c02a4069803100c702f28182030202fc0aca059814d00b302658166040402b400d605680de80a3013d012e003d0254069204a80b180890099811203190224017803f80bc807f014280e2031101c401ec0368027006d00e700d6000c01ac003c033807d4067017600ce029e0194022203280c9006100e480c20146016400ca02c80248059011f00a60155014c03f80298056405300a3009e0265013c0238027808c804f00b30092022d01240438024807b804700fe808e01dc011c02f60238011804300b20086020a010c001c01e8047403d005a007a016300f401a401e804e403d00470076004d00ec02b801d8036c03b00c90076008100ec020c01a8023403500d2006a019b00d4024401a80024035000b005e015500bc01080178040c02f0015005e00f900bc00fc015802f402b0036005600d300ac0144015803c402b00470052003500a400980148024c029008d0052010100a4017c012803d40250022004a008300940074012803a40250057003e008d007c00a800f8028c01f0039003e00a9007c00bc00e800d401d0026003a00930074017400e8028401d002f002e000d005c00d800b8006c0170059002e0051005c014c009800f4013000600260013004c00c40098024401300470022001500440038008800cc011003d00220071004400bc0068009400d001a001a006300340094006800e400d000700160035002c0098005800ec00b001500160011002c004 (by decide +kernel),
    33818, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 9000 in
private lemma repair_5201467 :
    (5201467 : ℕ).Prime ∧ (¬ ∃ s ∈ Icc 1 (5201467/630), ∀ i ∈ Icc 1 3, (5201467-i*(210*s)).Prime ∧ (5201467+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, 5201467 = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 5201467 8256 196 0x226a802e43cb08a9866a0bc30964198c125842781eb048d83ce08b6073407820e680cb41bb03c20376012906ec19660d88330c1af055e8322067305d415520b78236415d011282b605f9052c07aa09e8150412503ca8236046a046c08ec08c80cb41150194821e06bc043402f207d805680ef018581ca024e038c047a06f8044c0d3008c81a6034d03140588062816040c50056817e005c02fc016205f815240b501e6016601be02b40aba053810b00a7018d814e0432029c022c051812740a3022e01460399025c02b804a8030409501f581160382022c01d804480bcc08900f10106004e01fc00b803f8042807f00bc80fe02f601c4054a038801a8071019300da002501b4006a035804d006b013180d6017101ac01f2033808b8065003a00ca01530194057203280778061012280c2005c0184016603080328061015880c2025d0164037802c802ac059014900b201110164044c02980110053006180a6025a014c04720298077804f0039809e0209013c025c024806d4049002200920083012401340248082404900e7008e01c5011c00d6023801e804700eb008601bd010c0318021803ec043003100860091010c024c01e8069403d0046007a011300f4009401e8058403d006f0076018500ec00d801d8034c03b002d0076017100ec021c01a806940350066006a019300d4001401a80384035000f005e00ad00bc00880178020c02f0069005e013900bc01fc0158003402b005e0056001b00ac02a40158028402b00a30052009d00a400880148020c02900590052010900a4019c012803d40250022004a008300940074012803a40250057003e00c5007c005800f8014c01f001d003e00d1007c015c00e800f401d0066003a00ab0074016400e8008401d0023002e0085005c001800b8004c017001d002e00b1005c015c00980154013003e0026005b004c009400980084013002300220035004400980088002c011002d002200410044010c0068013400d001e001a000b00340044006800c400d00330016002d002c00280058008c00b001900160049002c007 (by decide +kernel),
    57794, mem_Icc.mpr ⟨by decide,by decide⟩, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

lemma repaired_primes (p : ℕ) (mem : p ∈ ({457, 8287, 10357, 27457, 42577, 60127, 63727, 190807, 230137, 352267, 367027, 402757, 553417, 553867, 569077, 711187, 824497, 936007, 1496707, 2036257, 3043627, 5201467} : Finset ℕ)) :
    p.Prime ∧ (¬ ∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime) ∧
    (∃ m ∈ Icc 1 1050361, p = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) := by
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact repair_457
  · exact repair_8287
  · exact repair_10357
  · exact repair_27457
  · exact repair_42577
  · exact repair_60127
  · exact repair_63727
  · exact repair_190807
  · exact repair_230137
  · exact repair_352267
  · exact repair_367027
  · exact repair_402757
  · exact repair_553417
  · exact repair_553867
  · exact repair_569077
  · exact repair_711187
  · exact repair_824497
  · exact repair_936007
  · exact repair_1496707
  · exact repair_2036257
  · exact repair_3043627
  · exact repair_5201467

/-- Doubling one term to two to four, then overlapping two such runs by
one term, tests all seven positions. The result is aligned to the center. -/
lemma train_iff (P q s : ℕ) :
    (let a := P &&& (P >>> s)
     let b := a &&& (a >>> (2*s))
     ((b &&& (b >>> (3*s))) <<< (3*s)).testBit q = true) ↔
    3*s ≤ q ∧ ∀ i ≤ 6, P.testBit (q-3*s+i*s) = true := by
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,⟨⟨a,b⟩,⟨c,d⟩⟩,⟨e,f⟩,⟨g,h⟩⟩
    refine ⟨le,?_⟩
    intro i hi
    interval_cases i
    · simpa only [zero_mul,add_zero] using a
    · convert b using 2
      omega
    · convert c using 2
      omega
    · convert e using 2
      omega
    · convert f using 2
      omega
    · convert g using 2
      omega
    · convert h using 2
      omega
  · rintro ⟨le,ok⟩
    refine ⟨le,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
    · simpa only [zero_mul,add_zero] using ok 0 (by decide)
    · convert ok 1 (by decide) using 2
      omega
    · convert ok 2 (by decide) using 2
      omega
    · convert ok 3 (by decide) using 2
      omega
    · convert ok 3 (by decide) using 2
      omega
    · convert ok 4 (by decide) using 2
      omega
    · convert ok 5 (by decide) using 2
      omega
    · convert ok 6 (by decide) using 2
      omega

lemma union_iff (A : ℕ → ℕ) (k q : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) k).testBit q = true ↔
      ∃ s ∈ Icc 1 k, (A s).testBit q = true := by
  induction k with
  | zero =>
    change (0:ℕ).testBit q = true ↔ _
    simp
  | succ k ih =>
    let B := Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) k
    change (B ||| A (k+1)).testBit q = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true]
    change B.testBit q = true ↔ _ at ih
    rw [ih]
    simp only [mem_Icc]
    constructor
    · rintro (⟨s,⟨l,u⟩,ok⟩|ok)
      · exact ⟨s,⟨l,by omega⟩,ok⟩
      · exact ⟨k+1,by omega,ok⟩
    · rintro ⟨s,⟨l,u⟩,ok⟩
      by_cases e : s = k+1
      · exact Or.inr (e ▸ ok)
      · exact Or.inl ⟨s,by omega,ok⟩

lemma ordinary_iff (P r q K : ℕ) (hk : K = 150051) (hr : r < 210) (hq : q < 450155)
    (cap : 210*q+r ≤ 94532497)
    (row : ∀ k < 900310, P.testBit k = true ↔
       210*k+r ≤ 189064994 ∧ (210*k+r).Prime) :
    (let A := fun s : ℕ =>
       let a := P &&& (P >>> s)
       let b := a &&& (a >>> (2*s))
       (b &&& (b >>> (3*s))) <<< (3*s)
     let M := Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) K
     (P.testBit q && !(M.testBit q)) = true) ↔
    (210*q+r).Prime ∧
      ¬ ∃ s ∈ Icc 1 ((210*q+r)/630),
        ∀ i ∈ Icc 1 3, (210*q+r-i*(210*s)).Prime ∧ (210*q+r+i*(210*s)).Prime := by
  let A := fun s : ℕ =>
    let a := P &&& (P >>> s)
    let b := a &&& (a >>> (2*s))
    (b &&& (b >>> (3*s))) <<< (3*s)
  change (P.testBit q && !((Nat.rec (motive := fun _ => ℕ) 0
    (fun j t => t ||| A (j+1)) K).testBit q)) = true ↔ _
  have inv (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  rw [Bool.and_eq_true,Bool.not_eq_true',row q (by omega),inv,union_iff A K q]
  have pos (s i : ℕ) (le : 3*s ≤ q) (hi : i ≤ 6) :
      210*(q-3*s+i*s)+r = 210*q+r-630*s+i*(210*s) := by
    rw [Nat.mul_add, mul_left_comm i 210]
    omega
  constructor
  · rintro ⟨⟨_,hp⟩,no⟩
    refine ⟨hp,?_⟩
    rintro ⟨s,hs,pr⟩
    obtain ⟨ls,us⟩ := mem_Icc.mp hs
    have le : 3*s ≤ q := by omega
    apply no
    refine ⟨s,mem_Icc.mpr ⟨ls,by omega⟩,(train_iff P q s).mpr ⟨le,?_⟩⟩
    intro i hi
    have b := Nat.mul_le_mul_right s hi
    rw [row _ (by omega),pos _ _ le hi]
    refine ⟨?_,?_⟩
    · have u := Nat.mul_le_mul_right (210*s) hi
      omega
    · interval_cases i
      · convert (pr 3 (by decide)).1 using 1
        omega
      · convert (pr 2 (by decide)).1 using 1
        omega
      · convert (pr 1 (by decide)).1 using 1
        omega
      · convert hp using 1
        omega
      · convert (pr 1 (by decide)).2 using 1
        omega
      · convert (pr 2 (by decide)).2 using 1
        omega
      · convert (pr 3 (by decide)).2 using 1
        omega
  · rintro ⟨hp,no⟩
    refine ⟨⟨by omega,hp⟩,?_⟩
    rintro ⟨s,hs,ok⟩
    obtain ⟨le,pr⟩ := (train_iff P q s).mp ok
    have all (j : ℕ) (hj : j ≤ 6) :
        (210*q+r-630*s+j*(210*s)).Prime := by
      have b := Nat.mul_le_mul_right s hj
      have good := ((row _ (by omega : q-3*s+j*s < 900310)).mp (pr j hj)).2
      rwa [pos s j le hj] at good
    apply no
    refine ⟨s,mem_Icc.mpr ⟨(mem_Icc.mp hs).1,by omega⟩,?_⟩
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    interval_cases i
    · constructor
      · convert all 2 (by decide) using 1
        omega
      · convert all 4 (by decide) using 1
        omega
    · constructor
      · convert all 1 (by decide) using 1
        omega
      · convert all 5 (by decide) using 1
        omega
    · constructor
      · convert all 0 (by decide) using 1
        omega
      · convert all 6 (by decide) using 1
        omega

lemma ordinary_count (F : ℕ → Prop) [DecidablePred F]
    (hf : ∀ p, F p ↔ p.Prime ∧ ¬ (∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime))
    (census : H1) : ((range 94532498).filter F).card = 130655 := by
  obtain ⟨P,M,rows,hits,tally⟩ := census
  have pair (r q : ℕ) (hr : r < 210) (hq : q < 450155) (le : 210*q+r ≤ 94532497) :
      ((P r).testBit q && !((M r).testBit q)) = true ↔ F (210*q+r) := by
    rw [hf,hits r hr]
    exact ordinary_iff (P r) r q 150051 rfl hr hq le (rows r hr)
  rw [← tally]
  generalize hs : (range 94532498).filter F = S
  generalize ht : ((range 210 ×ˢ range 450155).filter fun x =>
    210*x.2+x.1 ≤ 94532497 ∧
    ((P x.1).testBit x.2 && !((M x.1).testBit x.2)) = true) = T
  refine card_bij' (fun (p : ℕ) _ => (p%210,p/210))
    (fun (x : ℕ × ℕ) _ => 210*x.2+x.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [← hs] at hp
    rw [← ht]
    simp only [mem_filter,mem_product,mem_range] at hp ⊢
    have hr : p%210 < 210 := by omega
    have hq : p/210 < 450155 := by omega
    rw [pair _ _ hr hq (by omega),Nat.div_add_mod]
    exact ⟨⟨hr,hq⟩,by omega,hp.2⟩
  · rintro ⟨r,q⟩ h
    rw [← ht] at h
    rw [← hs]
    simp only [mem_filter,mem_product,mem_range] at h ⊢
    exact ⟨by omega,(pair r q h.1.1 h.1.2 h.2.1).mp h.2.2⟩
  · intro p _
    exact Nat.div_add_mod p 210
  · rintro ⟨r,q⟩ h
    rw [← ht] at h
    simp only [mem_filter,mem_product,mem_range] at h
    exact Prod.ext (show (210*q+r)%210 = r by omega) (show (210*q+r)/210 = q by omega)

lemma correction (repair : H2) (p : ℕ)
    (no : ¬ (∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime)) (seven : ∃ m ∈ Icc 1 1050361, p = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime) :
    p ∈ ({457, 8287, 10357, 27457, 42577, 60127, 63727, 190807, 230137, 352267, 367027, 402757, 553417, 553867, 569077, 711187, 824497, 936007, 1496707, 2036257, 3043627, 5201467} : Finset ℕ) := by
  obtain ⟨m,hm,rfl,pr⟩ := seven
  by_contra outside
  exact no (repair m hm pr outside)

lemma finish (census : H1) (repair : H2)
    (E : Finset ℕ)
    (he : ∀ p, p ∈ E ↔ p < 94532498 ∧ p.Prime ∧ ¬
      ((∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime) ∨
       (∃ m ∈ Icc 1 1050361, p = 90*m+7 ∧ ∀ i ∈ Icc 1 6, (7+30*m*i).Prime))) :
    E.card = 130633 ∧ 94532497 ∈ E := by
  classical
  let F := fun p : ℕ => p.Prime ∧ ¬ (∃ s ∈ Icc 1 (p/630), ∀ i ∈ Icc 1 3, (p-i*(210*s)).Prime ∧ (p+i*(210*s)).Prime)
  let fixes : Finset ℕ := {457, 8287, 10357, 27457, 42577, 60127, 63727, 190807, 230137, 352267, 367027, 402757, 553417, 553867, 569077, 711187, 824497, 936007, 1496707, 2036257, 3043627, 5201467}
  have size : fixes.card = 22 := by decide +kernel
  have bounded : ∀ p ∈ fixes, p < 94532498 := by decide +kernel
  have union : ((range 94532498).filter F) = E ∪ fixes := by
    ext p
    rw [mem_filter,mem_range,mem_union,he]
    constructor
    · rintro ⟨lim,hp,none⟩
      by_cases mem : p ∈ fixes
      · exact Or.inr mem
      · exact Or.inl ⟨lim,hp,fun h => h.elim none
          (fun ok => mem (correction repair p none ok))⟩
    · rintro (⟨lim,hp,no⟩|mem)
      · exact ⟨lim,hp,fun w => no (Or.inl w)⟩
      · obtain ⟨hp,no,_⟩ := repaired_primes p mem
        exact ⟨bounded p mem,hp,no⟩
  have disj : Disjoint E fixes := by
    apply disjoint_left.mpr
    intro p h m
    have ok := (repaired_primes p m).2.2
    exact ((he p).mp h).2.2 (Or.inr ok)
  have full := ordinary_count F (fun _ => Iff.rfl) census
  rw [union,card_union_of_disjoint disj,size] at full
  exact ⟨by omega,(he _).mpr ⟨by decide,endpoint⟩⟩

lemma filtered (F : ℕ → Prop) (d : DecidablePred F) (p : ℕ) :
    p ∈ (@Finset.filter ℕ F d (range 94532498)) ↔ p < 94532498 ∧ F p := by
  let _ := d
  rw [mem_filter,mem_range]

theorem main : H1 → H2 → OMA.R_oeis_a215895_R1.H1 := by
  intro census repair
  unfold OMA.R_oeis_a215895_R1.H1
  apply finish census repair
  intro p
  rw [filtered]
  exact and_congr_right fun lim => split_at p (by omega)

end OMA.R_oeis_a215895_R1_H1_R1

import OMAReductions.R_oeis_a216468_R2

-- Reduction oeis-a216468.R2.H1.R1 of step oeis-a216468.R2.H1
-- Credit: @ksepehr

namespace OMA.R_oeis_a216468_R2_H1_R1

open Finset

/- A regular progression stays in a single residue class modulo 210.
One word stores primality in that class, and shifts test a progression
of seven terms. H1 counts the uncovered prime positions in all rows.

A progression starting at 7 may cross rows. Exactly 17 extra primes
are accounted for by this case. We certify that these 17 genuinely
need the correction, leaving only its exhaustiveness as H2.

The endpoint assertion is discharged unconditionally. For every
s from 1 to 157700, one of the six predecessors has a proper divisor.
Each row of that certificate describes many s at once. -/


/-- All regular steps in parallel, one prime word per residue. Bits above
the end of the row are irrelevant. A word for a non-unit class can only
have its bottom bit set. -/
def H1 : Prop :=
  ∃ P M : ℕ → ℕ,
    (∀ r < 210, ∀ q < 946205, (P r).testBit q = true ↔
      210*q+r ≤ 198702899 ∧ (210*q+r).Prime) ∧
    (∀ r < 210, M r =
      let A := fun s : ℕ =>
        let a := P r &&& (P r >>> s)
        let b := a &&& (a >>> (2*s))
        (b &&& (b >>> (3*s))) <<< (6*s)
      Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) 157700) ∧
    (((range 210 ×ˢ range 946205).filter fun x =>
      ((P x.1).testBit x.2 && !((M x.1).testBit x.2)) = true).card = 312739)

/-- Only progressions starting at 7 are left to test. Apart from the
seventeen certified corrections below, each must also admit a regular step. -/
def H2 : Prop :=
  ∀ m ∈ Icc 1 1103904, (∀ i ∈ Icc 1 6, (7+30*m*i).Prime) →
    180*m+7 ∉ ({907, 16567, 20707, 54907, 85147, 120247, 381607, 460267, 704527, 734047, 1106827, 1107727, 1872007, 2025187, 7510147, 11594347, 12542947} : Finset ℕ) →
    ∃ s ∈ Icc 1 ((180*m+7)/1260), ∀ i ∈ Icc 1 6, (180*m+7 - i*(210*s)).Prime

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

/-- Decode a row. It excludes s = a + d*k while the corresponding term
is strictly bigger than its divisor d. Clipping avoids discarding d itself. -/
lemma covered_row (p n i d a s : ℕ)
    (hit : (if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ p - i*210*a then
      ((Nat.rec (motive := fun _ => ℕ) 1 (fun j t => t ||| (t <<< (d*2^j)))
        ((n/d).log2+1)) <<< a) &&&
          ((1 <<< (min n ((p-d-1)/(i*210)) + 1))-1)
      else (0 : ℕ)).testBit s = true) :
    ∃ i ∈ Icc 1 6, ¬ (p - i*(210*s)).Prime := by
  split at hit
  · rename_i good
    obtain ⟨li,hi,hd,hp,dvd⟩ := good
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
      decide_eq_true_eq] at hit
    obtain ⟨⟨le,step⟩,small⟩ := hit
    have b : s ≤ (p-d-1)/(i*210) := by omega
    have u := (Nat.le_div_iff_mul_le (by omega : 0 < i*210)).mp b
    rw [mul_comm] at u
    refine ⟨i,mem_Icc.mpr ⟨li,hi⟩,?_⟩
    rw [← mul_assoc]
    exact divisor_obstruction hd le (by omega) dvd (only_multiples d ((n/d).log2+1) (s-a) step)
  · simp at hit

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
      t ||| (if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ p - i*210*a then
        ((Nat.rec (motive := fun _ => ℕ) 1 (fun z w => w ||| (w <<< (d*2^z)))
          ((n/d).log2+1)) <<< a) &&&
            ((1 <<< (min n ((p-d-1)/(i*210)) + 1))-1)
        else 0)) count) = (((1 <<< n) - 1) <<< 1)) :
    ¬ ∃ s ∈ Icc 1 n, ∀ i ∈ Icc 1 6, (p - i*(210*s)).Prime := by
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
    if 1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < p ∧ d ∣ p - i*210*a then
        ((Nat.rec (motive := fun _ => ℕ) 1 (fun z w => w ||| (w <<< (d*2^z)))
          ((n/d).log2+1)) <<< a) &&&
            ((1 <<< (min n ((p-d-1)/(i*210)) + 1))-1)
    else 0
  obtain ⟨j,_,h⟩ := accum_bit A count s hit
  let v := data >>> (31*j)
  obtain ⟨i,hi,no⟩ := covered_row p n ((v >>> 28) &&& 7)
    ((v >>> 14) &&& 16383) (v &&& 16383) s h
  exact no (terms i hi)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma endpoint : (198702899 : ℕ).Prime ∧
    ¬ ((∃ s ∈ Icc 1 (198702899/1260), ∀ i ∈ Icc 1 6, (198702899 - i*(210*s)).Prime) ∨
       (198702899 % 180 = 7 ∧ 198702899 / 180 ≠ 0 ∧
         ∀ i ∈ Icc 1 6, (198702899 - i*(30*(198702899/180))).Prime)) := by
  constructor
  · norm_num
  · rintro (h|h)
    · exact obstruction_certificate 198702899 157700 762 0x1606f61fe9d54ab63302b38ea5b181fec762d1698564c77af15a0825cf95a1237b285056efc26b8d3daf535a5165feb42e851259a41836ab3a7c495414d0a28b2583650bca3d49f6a38f11fb26fb23de65914744833a8c6a0d5118d2ef922de87e9451cbad2848938acfe932c29fa25d3c3dfc3e927b384870f0d1ead9e1646713c1c276a7779ccf0eed1f8d9dda54243a3c36c272c8e624e5736489c96025437cc5e3a6ed81668dc911b19a5a4fce33acb29a65d8ffecc250dfa180e364c2f843fec5e5870c8bb92537176e55f12d7449d259482654a67119194ce0313298c63985248a5ec99b133f12ee1b4c25ac89764ac8f7f094f1784926a13c124ac8896491825b4905162911c2356a23746cbc46589d488ad0a74915a29d521745bb64288cb188290e3190420cf2208426d23fb8c2747eb0ed08fa602e11f2451863ce826c479d0e8a8f1a22111e3463083bc807a477310f88eaa14f51d3c0ec83a285c506fb0b330dee0e9b1bdc3a623508cdcc6850dd50d0a0f6e19fc3e0c33c8122c679048a0cca2f3b19945bd232d87f4465512468ca61fdc194c365632984d7864d0a1e8c921e5b192443a4324801d061f07388c2e1146184415fa2fd8a5645cf10930b962cad17244e622e482b505b312310b661b2e16b42a982d6824f85a701828b4e15b1167c3d422c98867058f00a18b02211216040b282bb88fe45650fdd0aba26b615444cea28a85a2c5150c010a12268d140c2024281800584fd07d689d6260c13843f1626a848a84d503f5099a00b513043f7a25e880444b10ffc89522285124c437a234845a4463008a08ba1411117414e622483e484490bae088a08ad110c33542218340c43f0cbf085a178210b4076c213829884270f92084a097a109425ec20d841f441904388832096c103c366c2048783840701ca880e0abc101c0ab420382ad43f5073d87ea0d940fc4240c1ef84e883d107c487a2008d0f2c01141e5842143c70142076618360ea415381d4805143a105a6074206d90e8436c81cb8724438f09ea871613740e2c144c1bb82f8c3770be106ee07eb0dcc355a1b8820e8371036486e20d960db42ad21ac833f0355000f068e00460cf4090619e82414337035d066e03f60cd414a819a83df432901df063a03b50c7412d818e8162c3130176860a09020c142d0617c81f882f905e885f217a60bd4265a177841d02ef046b05ce13ec0b9c2486173842682e706a685c600e60b74245616e835a82d704ec859e098c0af4094415e825042bd094205660e220acc0d581558468c2ab011505560de90aac0cf6152829782a1093e85420dc60a54025614a80958293080605260dc20a4c0ddc14683d8c28d052e850e0b840a1c1cc41438223428100f604ee0b1a09dc04fc135843e826b061f04d205d509a41d68134822f426507fe84be0c92097c18ec12c8455425902e184b20fdd095c0d5612b82c64257074b049601e5092c048812580b4824b02d2848211ce08ec00a611d8028823b007b04660a1a08cc196c11683d7022d0729845a0d4d088c205811181d8c22307c6843a0c1408740d4a1058010c20b05ab0412065308241942104815581fd047a83fa0de907f40bd60fb804581f300c283e60b2907cc12080f5811ac1eb02f303ce07f2079c113c0ef821b41df038e03be0523077c03b40ef829041df02c703a609a4074c1ce40e9839241d306ff039e04bc073c1ca60e7825c41cf06ee039a0ac3073413120e6838d81c902ae83920c22072403820e480e101c10220838202fd06ec07d80dd821681bb016c837605b406dc17bc0d8823f41b106be036206b606bc19aa0d7807ac1af0615035e0b8606940e3a0d280d0c1a50086034601bb068c0d540d180dc41a3037103320729066403180c882c2c19105450322098e063403aa0c6812b8185008e830a015406140f760c2808c818501a682fe01c305fc0dd40bf8118417f046302f6081c05ec0c720bd804d4175023d82ea039605bc04e80b780eac16f027102de0756059c0ca80b3825ec16700b502ce07be0584085a0b080b30161005d82c20852058402e20b080b9815d010a82ba04ac057406360ae8108815d031882ba017d056c12e80ad8198c15b044102b601e9056c07ac0a8820b415101be02a206fd052c11680a5816cc14b005902960109052c042c09e8279413d02f6027a04ea04f413a209e826f81390402827205b404e4047409c811c41390473026e092d04dc0a5809b823881370404826e065e04cc04aa0998222c1330251026606f104cc089c092821541250329824a077a04940d420928107811b03a6823606fc046c0d0608d816e811b021482360856046406da08c8176c119036902320171046405cc08a8067411502b2022a06ba0454099208a803b810f0096821e067c043c0bf60878094810f01bf021a064d043401a8086814e810d0104821a0416041c0a1a08380b1010701b9820e01da041c0dcc0808187410103aa0202052304040854080808e4101023b01f6019d03ec00b807d8194c0fb019901f604c903ec037c078805340f1000601e205b303c4052407880f640f1001701de04d503bc089807781cec0ef011501de06f903bc0cfc07480c140e9005a01d2048303a40c0207480dd80e501ca81ca02dc03940ab607281c840e5038b01c60335038c04d80718132c0e3033101c60279038c09ec06f816740df014601be04eb037c087406f80b640df02db01a6036d034c0ad80698074c0d3001d01a603a1034c015c063816b40c700ea018e0563031c0a34063812240c7016f018a036d031403480628082c0c50055018a0411031403fc060800f40c100be0182035b030400e4060802a40c100ab017e02dd02fc047805f8052c0bf02d9017e029102fc0a4c05a803140b50106016a012302d4030405a809040b50243016604dd02cc0078059811ec0b3020d0166035902cc023c056810b40ad01f6015a038b02b405d4056806a40ad01ab014e0085029c05680538030c0a70081014e0181029c060c051800740a3021a014602b3028c0064051801240a3004b013a00b50274098804e8042c09d00b1013a02110274084c04b80a54097009a012e03db025c00d404b80be4097009f012a03f50254020804a8050c095019d012a0281025400bc0458009408b01d201160033022c00840458018408b0063011200d502240568044804ec08900d1011202710224013c04180454083010e0106019b020c044404180cc4083012700fe02e501fc055803f8016c07f00e500fe00b101fc02cc038809d4071011e00e2002301c402b403880104071004300da020d01b404e80368056c06d005500da02b101b403fc0358071406b000e00d602a301ac0054035807a406b003f00ce00bd019c007803380acc06700b900ce0229019c023c03280574065017200ca0073019405640328038406500e300c2018d018401480308032c061000500c201910184003c02c80b14059011a00b2015b0164057402c80ac4059014f00a6023d014c03480298082c05300ed00a60179014c00bc0278061404f006a009e0243013c01140278082404f00cf00920015012401180248006c049001100920031012400cc0238045404700de008e019b011c0444023803e404700fb008601a5010c03180218016c0430095008600b1010c02cc01e804f403d00ee007a00e300f4011401e8070403d00cf0076010d00ec010801d8028c03b001d0076014100ec015c01a804540350026006a019b00d400f401a8062403500b7005e00f500bc0248017805ac02f0035005e015900bc027c015802d402b008e0056010b00ac0014015802e402b000f0052009500a402680148036c02900910052006900a401ac012803d40250092004a004300940174012802040250083003e001d007c010800f8028c01f0019003e0049007c012c00e8037401d003e003a00d30074019400e802e401d0047002e003d005c00d800b802cc0170039002e00a9005c013c0098003401300160026005b004c002400980064013001b0022003d004400580088004c0110039002200210044008c0068011400d001e001a0063003400340068016400d00270016004d002c00280058010c00b001d00160029002c00a (by decide +kernel) h
    · exact (by decide : ¬ (198702899 : ℕ) % 180 = 7) h.1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_907 :
    (907 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (907/1260), ∀ i ∈ Icc 1 6, (907 - i*(210*s)).Prime) ∧
    (907 % 180 = 7 ∧ 907 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (907 - i*(30*(907/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 907 0 0 0x0 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_16567 :
    (16567 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (16567/1260), ∀ i ∈ Icc 1 6, (16567 - i*(210*s)).Prime) ∧
    (16567 % 180 = 7 ∧ 16567 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (16567 - i*(30*(16567/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 16567 13 11 0x80110014802200560034008a006800e800d002f00160015002c00980058006c00b001100160031002c001 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_20707 :
    (20707 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (20707/1260), ∀ i ∈ Icc 1 6, (20707 - i*(210*s)).Prime) ∧
    (20707 % 180 = 7 ∧ 20707 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (20707 - i*(30*(20707/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 20707 16 13 0x2013c00d800b801cc017002e8026003e003400280068006800d001b00160055002c00180058008c00b002500160041002c005 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_54907 :
    (54907 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (54907/1260), ∀ i ∈ Icc 1 6, (54907 - i*(210*s)).Prime) ∧
    (54907 % 180 = 7 ∧ 54907 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (54907 - i*(30*(54907/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 54907 43 21 0x1025400ba0148029001f000b0026004d004c00760098024401300428022002a004400420088011800d0016801a0034003400140068004400d00130016000d002c00a8005800ec00b000900160019002c006 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_85147 :
    (85147 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (85147/1260), ∀ i ∈ Icc 1 6, (85147 - i*(210*s)).Prime) ∧
    (85147 % 180 = 7 ∧ 85147 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (85147 - i*(30*(85147/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 85147 67 26 0x180e201e4011c022201a8019401f004b003a00dd007400f800e80354013003600260012004c0042009801100110011002200410044010c0068007400d0006001a005b003400640068012400d00170016001d002c00880058014c00b001900160049002c007 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_120247 :
    (120247 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (120247/1260), ∀ i ∈ Icc 1 6, (120247 - i*(210*s)).Prime) ∧
    (120247 % 180 = 7 ∧ 120247 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (120247 - i*(30*(120247/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 120247 95 27 0x40830099007600d100bc021800f8028401f004b003a000e005c004600b8010801300448026007e0044003a008800f00110035002200490044001c0068007400d0006001a005b003400640068012400d00170016000d002c00a8005800ec00b000900160019002c006 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_381607 :
    (381607 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (381607/1260), ∀ i ∈ Icc 1 6, (381607 - i*(210*s)).Prime) ∧
    (381607 % 180 = 7 ∧ 381607 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (381607 - i*(30*(381607/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 381607 302 54 0x2016a01a202d4068c05180ecc06b005f00ca018a019402e601e80370035004e805e015400bc01dc0158047002b007d805600da00ac013c01480394029002480520023009401a40128004c01f0025003e00e9007c01b600e801e401d0043002e005d005c004800b800ac0170059002e0051005c014c009800b4013001a0026008b004c00a4009801e4013002f00220025004400f8008800cc0110021002200610044007c0068011400d001e001a0063003400340068016400d00270016000d002c00a8005800ec00b000900160019002c006 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_460267 :
    (460267 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (460267/1260), ∀ i ∈ Icc 1 6, (460267 - i*(210*s)).Prime) ∧
    (460267 % 180 = 7 ∧ 460267 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (460267 - i*(30*(460267/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 460267 365 52 0x20638143807f015e80ca0264018405ea02c8037404f0012807a01d500d401920178045802b0091005600b100ac0016014801780250032004a0095007c00d800f8030401f000e803a005b007401c400e801a401d006b002e005d005c004800b800ac0170059002e0051005c014c009800b4013001a0026008b004c00a4009801e4013002f0022006d004400280088016c011002500220029004400ac0068017400d0022001a005300340094006800e400d000700160055002c00180058008c00b002500160041002c005 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_704527 :
    (704527 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (704527/1260), ∀ i ∈ Icc 1 6, (704527 - i*(210*s)).Prime) ∧
    (704527 % 180 = 7 ∧ 704527 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (704527 - i*(30*(704527/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 704527 559 62 0x182c209c60224017404180584083016300b20106013c03a802380484047000b008601bd010c042201e8031403b004d8076006100d400120178005402b0021005600a500a401380148044c0290049005200d900a400da012800d00250069004a007e007c00f600f803c401f0073003a004d0074005800e8038c01d004b002e005d005c004800b800ac0170059002e0051005c014c00980234013002600260083004c00f4009801a4013001f0022007d00440018008801cc0110035002200590044005c0068011400d001e001a0063003400340068016400d00270016004d002c00280058010c00b001d00160029002c00a (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_734047 :
    (734047 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (734047/1260), ∀ i ∈ Icc 1 6, (734047 - i*(210*s)).Prime) ∧
    (734047 % 180 = 7 ∧ 734047 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (734047 - i*(30*(734047/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 734047 582 64 0x611d80598095011680da027401ac0056035809d40650009809e0193012403d8023807ac047008a808601a4010c041c01a8050402f003f005600d400ac027601580134029004e0052011200a401b2014801b0025000d804a0022009400620128019801f000e803e0081007c012c00e8029401d0062003a000b007400b400e8004401d0013002e0095005c011800b8008c0170035002e0041005c010c0098021401300120026002b004c00d400980144013000700220015004401080088006c011001100220031004400cc0068017400d0022001a005300340094006800e400d00070016000d002c00a8005800ec00b000900160019002c006 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_1106827 :
    (1106827 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (1106827/1260), ∀ i ∈ Icc 1 6, (1106827 - i*(210*s)).Prime) ∧
    (1106827 % 180 = 7 ∧ 1106827 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (1106827 - i*(30*(1106827/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 1106827 878 75 0xc1af03df013a0382020c00aa0388044c06d005480da01fc01940644030802e405300aa809e01e20124004c02180030043008c8086003400ec025c01a804340350076006a00b900d402760178034802f009c805e00fd00ac02980158027802900328052013b00a40182014803f8025005e804a011c00940106012801280250080804a00de007c00ba00f800f001f0005003e0011007c004c00e8003401d001e003a00830074002400e8006401d001b002e002d005c006800b8026c0170029002e0079005c007c0098021401300120026002b004c00d400980144013000700220025004400f8008800cc0110021002200610044007c006800d400d000a001a004b003400c4006800a400d002b0016001d002c00880058014c00b001900160049002c007 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_1107727 :
    (1107727 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (1107727/1260), ∀ i ∈ Icc 1 6, (1107727 - i*(210*s)).Prime) ∧
    (1107727 % 180 = 7 ∧ 1107727 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (1107727 - i*(30*(1107727/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 1107727 879 76 0x40bf827380fb00fd817e03a3022c00820458031408300f580e202ac01ac0534032803b404f006d809e0169013c03880248064c04700c4808e002e010c0286021801a403d00d68076018b00ec003801a8057402f00b8805e015500ac00580158022c02b00950056011500a40228014802cc029000b004a00ed009401480128032c0250055004a0069009401ac00f8033401f0079803e009a007c00d200f8035801d002a803a00630074014400e8002401d000b002e004d005c014800b8004c0170049002e0021005c008c009801d4013003600260013004c009400980084013002300220065004400b80088002c011001d002200110044004c0068007400d0006001a005b003400640068012400d001700160055002c00180058008c00b002500160041002c005 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_1872007 :
    (1872007 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (1872007/1260), ∀ i ∈ Icc 1 6, (1872007 - i*(210*s)).Prime) ∧
    (1872007 % 180 = 7 ∧ 1872007 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (1872007 - i*(30*(1872007/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 1872007 1485 96 0x619d83b8c28d0335034a05a505fc127808a81b840a300ce010600db020c024c03f80150071000580ce0192019c04b8032804ac065014d00c202aa016400f202c803cc053007e809e000c012403f60248017804700ea808e00dc011c0106023805a804700808086001a00f4026201e801f403b0051807601ac00d400e601a80024035000f005e008500bc02680178030c02f0081005e000e00ac014a0158031002b00790056008900ac022a0148017002900618052010200a40072014801d80250086804a0054009401f6012803a80250064804a006e007c010a00f801b001f0061803e000a007c011c00e8029401d0062003a000b007400b400e8004401d0013002e005d005c004800b800ac0170059002e0051005c014c00980254013003a00260043004c01140098020401300370022004d00440048008800ac0110005002200510044003c006800d400d000a001a004b003400c4006800a400d002b00160055002c00180058008c00b002500160041002c005 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_2025187 :
    (2025187 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (2025187/1260), ∀ i ∈ Icc 1 6, (2025187 - i*(210*s)).Prime) ∧
    (2025187 % 180 = 7 ∧ 2025187 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (2025187 - i*(30*(2025187/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 2025187 1607 103 0xc2b3066903ce072c06ec095a09e80e4811b02d181f604a603c40896074809640df028b016602520274021604b80f28089014b0106017301b400f80358086406b00da00ce01d301940344032809d405900a080b200b6014c03c8029800ec0530094809e0175012401380248054c04900e0809200b5011c0274023807c404700d68086000b010c0182021800b403d00f1807a013e00ec009601d8024803b006e806a015400d401a401a8069402f0032005e007a00bc01e2017801b802b007d0056003900ac00ec014804d402900560052008300a40234014804180250086804a0053009401d4012803240250037003e0095007c003800f8036c01f0015003e00b9007c00fc00e8013401d0016003a00e30074012400e8036401d0067002e005d005c004800b800ac0170059002e0051005c014c00980194013000e00260093004c005400980224013003f00220075004400a80088008c011002d002200410044010c006800b400d001a001a000b003400a40068004400d00130016004d002c00280058010c00b001d00160029002c00a (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_7510147 :
    (7510147 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (7510147/1260), ∀ i ∈ Icc 1 6, (7510147 - i*(210*s)).Prime) ∧
    (7510147 % 180 = 7 ∧ 7510147 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (7510147 - i*(30*(7510147/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 7510147 5960 176 0x432087dd05150db1088a0fa110940d1a1e885a503550ae2867a12ed0cac0674189838b42930393051a0d5409ac02cc12b8206820b01c4841206d607ac13f80e680b441c903d583320c910634173a0b082b30161055c82ba047b04cc10d409981f5811b03e5022a06a4043c0da808081d840ef005d01d2025103a40942062804f00c10235817e032e02cc0504059807b80a701ba014e052b029c0352053813f80a3006101460246027400d604e8034c097021b012a009d025408e604a804c809500e681160114022c07080448093407f003d80fe00ca01c404cc0368031006d009100da0246019c038a0338034c067002500ce0209019c01ba032809d006500bd00ca02f10194057c030809c4061014280b201c1016400dc02980350053009f009e0265013c01c802780478049005a0092010b012402c40248084404900ef008e004c011c031602380248047006c808e01b6010c03aa02180210043005180860189010c00dc01e805d403d00ae007a004300f401f401e8020403d00830076006d00ec033801d8062c03b00690076013900ec013c01a8037403500ae006a007300d4001401a80384035000f005e009d00bc0048017800ac02f0099005e005100bc014c0158047402b00aa005600fb00ac01b40158026402b009b0052005500a400c8014801ec0290051005200f100a4013c012804940250056004a008b0094023401280444025007f003e004d007c011800f803ac01f0049003e00d9007c017c00e8011401d006e003a00630074010400e8030401d004f002e0025005c00e800b800cc0170021002e0061005c001c009800d4013002e0026004b004c00c40098024401300470022001d00440078008801ac0110019002200490044001c006800b400d001a001a000b003400a40068004400d00130016001d002c00880058014c00b001900160049002c007 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_11594347 :
    (11594347 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (11594347/1260), ∀ i ∈ Icc 1 6, (11594347 - i*(210*s)).Prime) ∧
    (11594347 % 180 = 7 ∧ 11594347 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (11594347 - i*(30*(11594347/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 11594347 9201 210 0x20c46259e163c1d9a260871f0425019908320d440e2c2cbc18e82c0430501bd05de16750b1420881498371428d04ec84ca0a8207cc167c0e08080c1b7019d036e0bb6061402c80c280854167016a82c204b5052c00d80a580c7413902ad826e04b104540a68083800b010101a58202046503c40714078814500ef03a601c60153037c06f206f80dc40d3019e018e04d20314085c06080a4c0c10291018201a9030406a605f801140b5025a815a002e029c053a053810b00a700a5814e0531029c0a4c0518068c0a301a1014604e1028c095c04e80b8409d0145812e00840254070204a8003408b020e01160409022c0634044808340830181810600ea020c06d204180af807f016280fe002301fc031c03880b94071005180e2023a01c4032a0368047006d011d00da010901b4042a035801d006b011d80d601dd019c05a403380264067009a80ca0244019405a4032809e406500e700c201fb018401d403080b84061015f00b200ed0164011802c80b0c05900e880b202ae014c042a029805d0053004100a60101014c040c027802d404f00ea009e010b013c02c40278084404f00d70092014d012401480248032c049002500920191012401bc02380334047007a008e0013011c0324023800840470023008600d5010c03a8021804ec04300d100860059010c016c01e804b403d0052007a00cb00f400d401e8064403d009f0076000d00ec00d801d803ec03b00090076001900ec006c01a8057403500a6006a013300d4021401a802e403500bb005e002500bc0218017800cc02f0021005e006100bc018c0158043402b007e005600e300ac0174015801a402b006b005200f500a402480148008c029004d0052004100a4010c01280414025007e004a005b009401b4012802c4025001f003e00b5007c00e800f8004c01f0035003e0021007c008c00e8025401d002a003a00db0074007400e8032401d0057002e004d005c014800b8004c0170049002e0021005c008c00980194013000e00260093004c005400980224013003f00220065004400b80088002c011001d002200110044004c0068005400d0016001a001b00340044006800c400d00330016000d002c00a8005800ec00b000900160019002c006 (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
private lemma repair_12542947 :
    (12542947 : ℕ).Prime ∧
    (¬ ∃ s ∈ Icc 1 (12542947/1260), ∀ i ∈ Icc 1 6, (12542947 - i*(210*s)).Prime) ∧
    (12542947 % 180 = 7 ∧ 12542947 / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (12542947 - i*(30*(12542947/180))).Prime) := by
  refine ⟨by norm_num, obstruction_certificate 12542947 9954 209 0x5257c20322fd817705cb0d7c8aba1be3101c1e941e8830b03b906ca8742088d0db426bc1ad800d43370c4705ce09d60a94278614a818d8239073704660ef308b40a62105807741fd00d503e60efe07ac0f5c0e6804b41cd050603820639070415bc0d881b081b1035c831a01f9061400220bf8192c17b054902de0ad505440ed20a8815d414b0048827a050d04e402e609b81d5810f005d820e0825039403d8072802640e5013281c60154038c0a66071808d40df020501a605cc031c0046060805680c10285017e039d02d402d805a801680b500590166033102cc019c056815140ad029f014e0486028c053405180ad809d003f012e018b025c062c04a80ed808b01f20116017b022c06d404580bd008900e28106016b020c04ba03f80b7007f014980fe021c01c4069603880364071014680da029301b4040c0358053006b002080d60106019c030a033804b0067012300ca026d01940346032806a406500ea80c20232018404e203080778059004e00b2024b0164026402c8073805300f200a6003b014c0254029801c40530073009e00f5013c0248027805ac04f00f1009e0059013c016c024805740490096009200e3012400d402480704049009f008e003d011c0338023805cc0470038808e0156010c03d80218074c04300dd00860189010c01fc01e802f403d00d2007a002300f402e401e8010403d0043007600ed00ec017801d801cc03b00e9007600e100ec038c01a8021403500ce006a00c300d4020401a8060403500af005e00cd00bc01e8017801cc02f000d005e00e100bc009c0158025402b0036005600db00ac02440158016402b005b0052013d00a400e8014804cc02900950052011900a401dc012803b40250052004a00cb00940154012801a4025006b003e00b5007c00e800f8004c01f0035003e0021007c008c00e802b401d000a003a008b007400d400e800a401d002b002e0085005c00a800b8002c0170025002e0011005c004c009801b4013002200260053004c007400980024013000b00220065004400b80088002c011001d002200110044004c0068019400d0012001a002b003400b40068014400d001f0016004d002c00280058010c00b001d00160029002c00a (by decide +kernel),
    by decide, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  interval_cases i <;> norm_num

lemma repaired_primes (p : ℕ) (mem : p ∈ ({907, 16567, 20707, 54907, 85147, 120247, 381607, 460267, 704527, 734047, 1106827, 1107727, 1872007, 2025187, 7510147, 11594347, 12542947} : Finset ℕ)) :
    p.Prime ∧
    (¬ ∃ s ∈ Icc 1 (p/1260), ∀ i ∈ Icc 1 6, (p - i*(210*s)).Prime) ∧
    (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Icc 1 6, (p - i*(30*(p/180))).Prime) := by
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact repair_907
  · exact repair_16567
  · exact repair_20707
  · exact repair_54907
  · exact repair_85147
  · exact repair_120247
  · exact repair_381607
  · exact repair_460267
  · exact repair_704527
  · exact repair_734047
  · exact repair_1106827
  · exact repair_1107727
  · exact repair_1872007
  · exact repair_2025187
  · exact repair_7510147
  · exact repair_11594347
  · exact repair_12542947

/-- Doubling one term to two to four, then overlapping two such runs by
one term, tests all seven positions. The result is aligned to the endpoint. -/
lemma train_iff (P q s : ℕ) :
    (let a := P &&& (P >>> s)
     let b := a &&& (a >>> (2*s))
     ((b &&& (b >>> (3*s))) <<< (6*s)).testBit q = true) ↔
    6*s ≤ q ∧ ∀ i ≤ 6, P.testBit (q-i*s) = true := by
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,⟨⟨a,b⟩,⟨c,d⟩⟩,⟨e,f⟩,⟨g,h⟩⟩
    refine ⟨le,?_⟩
    intro i hi
    interval_cases i
    · convert h using 2
      omega
    · convert g using 2
      omega
    · convert f using 2
      omega
    · convert e using 2
      omega
    · convert c using 2
      omega
    · convert b using 2
      omega
    · exact a
  · rintro ⟨le,ok⟩
    refine ⟨le,⟨⟨ok 6 le_rfl,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · convert ok 5 (by decide) using 2
      omega
    · convert ok 4 (by decide) using 2
      omega
    · convert ok 3 (by decide) using 2
      omega
    · convert ok 3 (by decide) using 2
      omega
    · convert ok 2 (by decide) using 2
      omega
    · convert ok 1 (by decide) using 2
      omega
    · convert ok 0 (by decide) using 2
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

lemma ordinary_iff (P r q K : ℕ) (hk : K = 157700) (hr : r < 210) (hq : q < 946205)
    (row : ∀ k < 946205, P.testBit k = true ↔
       210*k+r ≤ 198702899 ∧ (210*k+r).Prime) :
    (let A := fun s : ℕ =>
       let a := P &&& (P >>> s)
       let b := a &&& (a >>> (2*s))
       (b &&& (b >>> (3*s))) <<< (6*s)
     let M := Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t ||| A (j+1)) K
     (P.testBit q && !(M.testBit q)) = true) ↔
    210*q+r ≤ 198702899 ∧ (210*q+r).Prime ∧
      ¬ ∃ s ∈ Icc 1 ((210*q+r)/1260), ∀ i ∈ Icc 1 6, (210*q+r - i*(210*s)).Prime := by
  let A := fun s : ℕ =>
    let a := P &&& (P >>> s)
    let b := a &&& (a >>> (2*s))
    (b &&& (b >>> (3*s))) <<< (6*s)
  change (P.testBit q && !((Nat.rec (motive := fun _ => ℕ) 0
    (fun j t => t ||| A (j+1)) K).testBit q)) = true ↔ _
  have inv (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  rw [Bool.and_eq_true,Bool.not_eq_true',row q hq,inv,union_iff A K q]
  have pos (s i : ℕ) (le : 6*s ≤ q) (hi : i ≤ 6) :
      210*q+r-i*(210*s) = 210*(q-i*s)+r := by
    have b := Nat.mul_le_mul_right s hi
    rw [Nat.mul_sub, mul_left_comm i 210]
    omega
  constructor
  · rintro ⟨⟨small,hp⟩,no⟩
    refine ⟨small,hp,?_⟩
    rintro ⟨s,hs,pr⟩
    obtain ⟨ls,us⟩ := mem_Icc.mp hs
    have le : 6*s ≤ q := by omega
    apply no
    refine ⟨s,mem_Icc.mpr ⟨ls,by omega⟩,(train_iff P q s).mpr ⟨le,?_⟩⟩
    intro i hi
    rw [row _ (by omega),← pos _ _ le hi]
    by_cases zero : i = 0
    · simpa [zero] using And.intro small hp
    · exact ⟨by omega,pr i (mem_Icc.mpr ⟨by omega,hi⟩)⟩
  · rintro ⟨small,hp,no⟩
    refine ⟨⟨small,hp⟩,?_⟩
    rintro ⟨s,hs,ok⟩
    obtain ⟨le,pr⟩ := (train_iff P q s).mp ok
    apply no
    refine ⟨s,mem_Icc.mpr ⟨(mem_Icc.mp hs).1,by omega⟩,?_⟩
    intro i hi
    rw [pos _ _ le (mem_Icc.mp hi).2]
    exact ((row _ (by omega)).mp (pr i (mem_Icc.mp hi).2)).2

lemma ordinary_count (F : ℕ → Prop) [DecidablePred F]
    (hf : ∀ p, F p ↔ p.Prime ∧
      ¬ ∃ s ∈ Icc 1 (p/1260), ∀ i ∈ Icc 1 6, (p-i*(210*s)).Prime)
    (census : H1) : ((range 198702900).filter F).card = 312739 := by
  obtain ⟨P,M,rows,hits,tally⟩ := census
  have pair (r q : ℕ) (hr : r < 210) (hq : q < 946205) :
      ((P r).testBit q && !((M r).testBit q)) = true ↔
      210*q+r ≤ 198702899 ∧ F (210*q+r) := by
    rw [hf,hits r hr]
    exact ordinary_iff (P r) r q 157700 rfl hr hq (rows r hr)
  rw [← tally]
  generalize hs : (range 198702900).filter F = S
  generalize ht : ((range 210 ×ˢ range 946205).filter fun x =>
    ((P x.1).testBit x.2 && !((M x.1).testBit x.2)) = true) = T
  refine card_bij' (fun (p : ℕ) _ => (p%210,p/210))
    (fun (x : ℕ × ℕ) _ => 210*x.2+x.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [← hs] at hp
    rw [← ht]
    simp only [mem_filter,mem_product,mem_range] at hp ⊢
    have hr : p%210 < 210 := by omega
    have hq : p/210 < 946205 := by omega
    rw [pair _ _ hr hq,Nat.div_add_mod]
    exact ⟨⟨hr,hq⟩,by omega,hp.2⟩
  · rintro ⟨r,q⟩ h
    rw [← ht] at h
    rw [← hs]
    simp only [mem_filter,mem_product,mem_range] at h ⊢
    obtain ⟨lim,ok⟩ := (pair r q h.1.1 h.1.2).mp h.2
    exact ⟨by omega,ok⟩
  · intro p _
    exact Nat.div_add_mod p 210
  · rintro ⟨r,q⟩ h
    rw [← ht] at h
    simp only [mem_filter,mem_product,mem_range] at h
    exact Prod.ext (show (210*q+r)%210 = r by omega) (show (210*q+r)/210 = q by omega)

lemma correction (repair : H2) (p : ℕ) (hp : p.Prime) (lim : p ≤ 198702899)
    (no : ¬ ∃ s ∈ Icc 1 (p/1260), ∀ i ∈ Icc 1 6, (p-i*(210*s)).Prime)
    (seven : p % 180 = 7 ∧ p / 180 ≠ 0 ∧
      ∀ i ∈ Icc 1 6, (p - i*(30*(p/180))).Prime) :
    p ∈ ({907, 16567, 20707, 54907, 85147, 120247, 381607, 460267, 704527, 734047, 1106827, 1107727, 1872007, 2025187, 7510147, 11594347, 12542947} : Finset ℕ) := by
  obtain ⟨modu,pos,pr⟩ := seven
  have eq : 180*(p/180)+7 = p := by omega
  have via (i : ℕ) (hi : i ∈ Icc 1 6) : (7+30*(p/180)*i).Prime := by
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    interval_cases i
    · convert pr 5 (by decide) using 1
      omega
    · convert pr 4 (by decide) using 1
      omega
    · convert pr 3 (by decide) using 1
      omega
    · convert pr 2 (by decide) using 1
      omega
    · convert pr 1 (by decide) using 1
      omega
    · convert hp using 1
      omega
  by_contra outside
  have reg := repair (p/180) (mem_Icc.mpr ⟨by omega,by omega⟩) via
  rw [eq] at reg
  exact no (reg outside)

lemma finish (census : H1) (repair : H2)
    (E : Finset ℕ)
    (he : ∀ p, p ∈ E ↔ p < 198702900 ∧ p.Prime ∧ ¬
      ((∃ s ∈ Icc 1 (p/1260), ∀ i ∈ Icc 1 6, (p-i*(210*s)).Prime) ∨
       (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Icc 1 6, (p-i*(30*(p/180))).Prime))) :
    E.card = 312722 ∧ 198702899 ∈ E := by
  classical
  let F := fun p : ℕ => p.Prime ∧
    ¬ ∃ s ∈ Icc 1 (p/1260), ∀ i ∈ Icc 1 6, (p-i*(210*s)).Prime
  let fixes : Finset ℕ := {907, 16567, 20707, 54907, 85147, 120247, 381607, 460267, 704527, 734047, 1106827, 1107727, 1872007, 2025187, 7510147, 11594347, 12542947}
  have size : fixes.card = 17 := by decide +kernel
  have bounded : ∀ p ∈ fixes, p < 198702900 := by decide +kernel
  have union : ((range 198702900).filter F) = E ∪ fixes := by
    ext p
    rw [mem_filter,mem_range,mem_union,he]
    constructor
    · rintro ⟨lim,hp,none⟩
      by_cases mem : p ∈ fixes
      · exact Or.inr mem
      · exact Or.inl ⟨lim,hp,fun h => h.elim none
          (fun ok => mem (correction repair p hp (by omega) none ok))⟩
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
    p ∈ (@Finset.filter ℕ F d (range 198702900)) ↔ p < 198702900 ∧ F p := by
  let _ := d
  rw [mem_filter,mem_range]

theorem main : H1 → H2 → OMA.R_oeis_a216468_R2.H1 := by
  intro census repair
  unfold OMA.R_oeis_a216468_R2.H1
  exact finish census repair _ (filtered _ (Classical.decPred _))

end OMA.R_oeis_a216468_R2_H1_R1

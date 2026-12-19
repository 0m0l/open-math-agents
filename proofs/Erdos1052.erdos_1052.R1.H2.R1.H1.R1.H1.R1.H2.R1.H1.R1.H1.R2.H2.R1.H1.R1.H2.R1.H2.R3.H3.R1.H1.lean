import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1

/- Adapted from the Apache-2.0 licensed merged main proof by @rodolfoquint, PR 63360, blob 7b6d1a75f9c6c0729ba0987daa2675b374b2909e. The search invariant is specialized to the three-charge ratio 81/64. The valuation ledger is also adapted from the Apache-2.0 licensed merged main proof blob b1e0ddcd19222fdcfd2083c91ec3e5a53f53cec3. -/
namespace SupportK2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)

def ALL_PRIMES : Nat :=
  [1395,
   4348197008153041651111762018767478783691133044881427453264316059572057220462095700625426165749410499,
   8985508706815763251774607511878512520201869918605661846724232606515841805068844037168791649990032379,
   8110744450123081048179659145658453934573710892487120440068228913573797435391623883911762651830041585,
   2824505555894663765939806439507163224557822651629110624871886372455618870638747241884010332730926759,
   9486690217535468190889567551742474582345913641876711788275314490553975070243430400966047651043559652,
   3839560996276274201399852900270642339137404042550680489272428649855237833045212932783598874640910061,
   8044639315411075805064319853403994448917009461312302731461154089182483030516547374422887474186755946,
   2839240281265693240438476936070316041066741070438221841281746376968221529425634041922012463723908570,
   3216443415430301863398285446161686960519531465968254087576739248990746195726677056361683375920264180,
   1484907630649923781980992190843079346704652498126289828527017191312543175600968878232186456284775063,
   6815408299929947870546825058679488596217851245889777977431946885135126486224807843118275854974537963,
   9737111643521522373225882563069230878151067045380897069429774641432847050392380850760579342907108812,
   9151138597775001045874231876748379930297906013977390466651598982122222295362526301879270511908304576,
   7064298814377655819982596779910150886718577359701049814374044936453060909697123165704915918922367562,
   8839304852520638615211046598373989901791440953872762007704495643815200316534994758783298690469381539,
   3281058491791083932092607899511771467189192654028064545401878339342949786098752764921931402092860731,
   7386040728502559704951620672603763981565215116966919753220774001742296917197899572616548038694193143,
   4247113149380318772014601134127312093874880544415549335936888216104080817976956192825078641140248582,
   894513174877329950855862829888119301612448062231647361018345017254260784282302274149225346622247953,
   3417736841073194503845183723068724347892202145000099927074861220536349399677204280409083882021169697,
   2956762998584547505392399625422566828744668366407766546639439524437409655029076078544603605846384786,
   7883699048113990441481736511119376256506801370049527339026826342924558316480940053707316214187171872,
   8114238932272869323738960273202245236897141962722442309023529259117962770874196118672656338711449451,
   1789238544275288753254062782210746454185112287396580052284189076506342588556508165899844651181479141,
   1430566636702268352326062956587679624329754751755382247481747812512557220176334070708507941568477886,
   2001036102968679732093686089779742830942014007960185671145447687452764505709351403087244939005329169,
   8846947405340821069808905937153883223016205413322571087890844965741458739652893541011504637976198941,
   5814042252170220374041973509981592925628709106021339373920421261132049530912615092654514255141392653,
   9272527678167870571935080546449094403388940615869570130710522021909170371333428920443393931493008049,
   6135674844576894313443886077501550965701189577399953229915727105626255022542608242154603789288380490].foldl
    (fun a b : Nat => Nat.add (Nat.mul a (Nat.pow 10 100)) b) 0
def MASK0 : Nat := 76459273001935965377253995755900679058345855279051544971541122384451688217042196435625986875434495181703075163587584863945531524950952329603160010697371231549085526178473672210504118375171896201187579008649986275565023030446133012274729838525049142653400662357433272261528553119008897673283778697443022378325155252282464117845844737377347035398968657304165585423739651092196721986131040368833372818011
def MASK1 : Nat := 5550679093526572520365188262792054777968666028085578826473366674103962022173730829893388697242872298389819607052178416579552999443852132957168944788176882620668540233161601729682679941002750774805334392529623937034137319627103695
def MASK2 : Nat := 233526771090107356706551459317041799187498123864668631
def MASK3 : Nat := 1724326595553050093
def MASK4 : Nat := 543422863
def MASK5 : Nat := 24583
def MASK6 : Nat := 3260107
def BASE_NUM : Nat := 165263992197562149737978827008192759957101170741070304821162198818601447809077836456297302609928821211897803006255839576064
def BASE_DEN : Nat := 209162240125039595762129452932243961820706169219167104539283407879792457383364136765001273615691164346308156929792546963375
def BIG : Nat := 340282366920938463463374607431768211456

def compCol (v : Nat) : Bool := cond (let g := Nat.gcd v MASK0; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK1; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK2; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK3; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK4; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK5; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK6; and (Nat.blt 1 g) (Nat.blt g v)) true (false)))))))

def oldComp (v : Nat) : Bool :=
  let g := Nat.gcd v ALL_PRIMES
  cond (Nat.blt 1 g) (cond (Nat.blt g v) true (compCol v)) false

def additional0 : Nat := 4070237
def additional1 : Nat := 3977
def additional2 : Nat := 47
def additional3 : Nat := 1

def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | Nat.succ m => f (Nat.succ m)

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

def rawComp (v : Nat) : Bool := or (oldComp v) (or (let g := Nat.gcd v additional0; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional1; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional2; and (Nat.blt 1 g) (Nat.blt g v)) (or (let g := Nat.gcd v additional3; and (Nat.blt 1 g) (Nat.blt g v)) (false)))))


def comp (v : Nat) : Bool := forceNat v rawComp

def maxN (a b : Nat) : Nat := cond (Nat.ble a b) b a
def minN (a b : Nat) : Nat := cond (Nat.ble a b) a b

def stepPow (n s p : Nat) : Nat := cond (Nat.ble (Nat.mul p s) n) (Nat.mul p s) p

def pow2Le (n : Nat) : Nat :=
  stepPow n 2 (stepPow n 4 (stepPow n 16 (stepPow n 256
    (stepPow n 65536 (stepPow n 4294967296 (stepPow n 18446744073709551616 1))))))

def memB (v : Nat) : List Nat → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def dead (F : List Nat) (v : Nat) : Bool :=
  or (Nat.beq v 3) (or (memB v F) (or (memB v [7,17,67,83,331,661,53]) (comp v)))

def insertOrd (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: t =>
    cond (Nat.blt v a) (v :: a :: t)
      (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t))

def stepP (N cw pc pw : Nat) : Nat :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def gen (N : Nat) (F : List Nat) : List (Nat × Nat) → Nat → Nat → List Nat → List Nat
  | [], w, pw, acc =>
    let t := Nat.mul pw w
    cond (and (Nat.blt N t) (Nat.blt t (Nat.mul 2 N)))
      (let v := Nat.sub t 1
       cond (dead F v) acc (insertOrd v acc))
      acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N F t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N F t w pw acc))
      (gen N F t w pw acc)

def genZ (N : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 81) 0)))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc))
      acc

def isClosed (y : Nat) : Bool := or (Nat.beq y 7) (Nat.beq y 17)

def keepO (y1 : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def consO (y PN : Nat) (OQ : List (Nat × Nat)) : List (Nat × Nat) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def keepGe (N : Nat) : List Nat → List Nat
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : Nat) : Bool := Nat.ble (Nat.mul 81 Pi) (Nat.mul 64 S)

def jumpFloor (S Pi : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul 64 S) (Nat.sub (Nat.mul 81 Pi) (Nat.mul 64 S))) 1

def ledgerLeftA (S : Nat) : Nat :=
  cond (Nat.beq (Nat.mod S 27) 0) 0
    (cond (Nat.beq (Nat.mod S 9) 0) 1
      (cond (Nat.beq (Nat.mod S 3) 0) 2 3))

def mersenneTail (PN : Nat) : Nat × Nat :=
  (Nat.mul 2 PN, Nat.sub (Nat.mul 2 PN) 4)

def minChildRoot (N PN led kadv : Nat) (F : List Nat)
    (e : Nat × Nat) (gtAsc : List (Nat × Nat)) : Nat :=
  maxN N (2 * e.1 - 1)

def minP23 (N PN led kadv : Nat) (F : List Nat) : Nat := N

def mulOpens (N PN led kadv : Nat) (F : List Nat) : List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Bool
  | [], _, num, den =>
    cond (Nat.beq led 0)
      (Nat.blt num den)
      (let q := minP23 N PN led kadv F
       Nat.blt (Nat.mul num (Nat.pow (Nat.succ q) led))
         (Nat.mul den (Nat.pow (Nat.sub q 1) led)))
  | e :: t, prevAsc, num, den =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    mulOpens N PN led kadv F t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1))

def rootDead (S : Nat) (OQ : List (Nat × Nat)) : Bool :=
  and (Nat.beq (Nat.mod S 27) 0) (!(OQ.any (fun e => Nat.beq (Nat.mod e.1 3) 2)))

def lowOkMode (mode : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S Pi N PN : Nat) : Bool :=
  or (rootDead S OQ) (cond (Nat.blt N 5) false
    (let led := ledgerLeftA S
     let kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
     match mersenneTail PN with
     | (mt1, mt2) =>
       mulOpens N PN led kadv F OQ [] (Nat.mul (Nat.mul BASE_NUM S) mt1) (Nat.mul (Nat.mul BASE_DEN Pi) mt2)))

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := Nat × Nat × Nat × List Nat × List (Nat × Nat)

def isHole : List Hole → Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | [], _, _, _, _, _ => false
  | h :: t, Pi, N, S, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S)
        (and (eqL h.2.2.2.1 F) (eqP h.2.2.2.2 OQ)))))
      (isHole t Pi N S F OQ)

def search (holes : List Hole) :
    Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat) → Nat → Nat → Option (List Nat) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, _, _, F, OQ, S, Pi, none =>
    forceNat N fun N =>
    forceNat S fun S =>
    forceNat Pi fun Pi =>
    cond (upOkA Pi S) true
      (let N1 := maxN N (jumpFloor S Pi)
       forceNat N1 fun N1 =>
       let F1 := keepGe N1 F
       cond (isHole holes Pi N1 S F1 OQ) true
         (cond (Nat.blt N1 18446744073709551616)
           (let PN1 := pow2Le N1
            forceNat PN1 fun PN1 =>
            cond (lowOkMode 0 F1 OQ S Pi N1 PN1) true
              (let W1 := Nat.sub (Nat.mul 2 N1) 1
               let l := genZ N1 F1 OQ S 4 1 (Nat.mul 2 PN1) []
               search holes f N1 PN1 W1 F1 OQ S Pi (some l)))
           false))
  | Nat.succ f, _, _, W, F, OQ, S, Pi, some [] =>
    forceNat W fun W =>
    search holes f W 1 W (keepGe W F) OQ S Pi none
  | Nat.succ f, _, PN, W, F, OQ, S, Pi, some (y :: r) =>
    forceNat y fun y =>
    forceNat PN fun PN =>
    forceNat W fun W =>
    forceNat S fun S =>
    forceNat Pi fun Pi =>
    let PNy := cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN
    cond (lowOkMode 0 F OQ S Pi y PNy) true
      (and (search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
        (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none)
        (search holes f (Nat.succ y) PN W (keepGe (Nat.succ y) F) OQ S Pi (some r)))

theorem beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : Nat} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

theorem maxN_eq (a b : Nat) : maxN a b = max a b := by
  unfold maxN
  cases hb : Nat.ble a b
  · rw [cond_false, max_eq_left (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, max_eq_right (Nat.le_of_ble_eq_true hb)]

theorem minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN
  cases hb : Nat.ble a b
  · rw [cond_false, min_eq_right (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, min_eq_left (Nat.le_of_ble_eq_true hb)]

theorem stepP_eq (N cw pc pw : Nat) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl

theorem memB_iff (v : Nat) : ∀ l : List Nat, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    have h0 : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
    rw [h0, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem mem_keepO (y1 : Nat) : ∀ (t : List (Nat × Nat)) (e : Nat × Nat), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem keepO_sublist (y1 : Nat) : ∀ t : List (Nat × Nat), (keepO y1 t).Sublist t
  | [] => List.Sublist.slnil
  | a :: t => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases Nat.beq (y1 % a.1) 0
    · exact List.Sublist.cons_cons a (keepO_sublist y1 t)
    · exact List.Sublist.cons a (keepO_sublist y1 t)

theorem mem_keepGe (N : Nat) : ∀ (t : List Nat) (x : Nat), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    have h0 : keepGe N (a :: t) = cond (Nat.ble N a) (a :: keepGe N t) (keepGe N t) := rfl
    rw [h0]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List Nat), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (Nat × Nat)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S : Nat) (F : List Nat) (OQ : List (Nat × Nat)),
    isHole hs Pi N S F OQ = true → (Pi, N, S, F, OQ) ∈ hs
  | [], Pi, N, S, F, OQ, h => by
    have h0 : isHole [] Pi N S F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5) :: t, Pi, N, S, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5) :: t) Pi N S F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (eqL a4 F && eqP a5 OQ)))) ||
          isHole t Pi N S F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        eqL_eq _ _ h4, eqP_eq _ _ h5]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ h)

theorem stepPow_pow2 {n s p : Nat} (hs : ∃ d, s = 2 ^ d) (hp : ∃ k, p = 2 ^ k) :
    ∃ k', stepPow n s p = 2 ^ k' := by
  obtain ⟨d, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := hp
  unfold stepPow
  cases Nat.ble (Nat.mul (2 ^ k) (2 ^ d)) n
  · exact ⟨k, rfl⟩
  · exact ⟨k + d, by rw [pow_add]; rfl⟩

theorem stepPow_le {n s p : Nat} (hp : p ≤ n) : stepPow n s p ≤ n := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p s) n
  · exact hp
  · exact Nat.le_of_ble_eq_true hb

theorem stepPow_lt {n d p : Nat} (hlt : n < p * 2 ^ (2 * d)) :
    n < stepPow n (2 ^ d) p * 2 ^ d := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p (2 ^ d)) n
  · exact ble_false.mp hb
  · have e : Nat.mul p (2 ^ d) * 2 ^ d = p * 2 ^ (2 * d) := by
      change p * 2 ^ d * 2 ^ d = p * 2 ^ (2 * d); rw [mul_assoc, ← pow_add, two_mul]
    rw [cond_true, e]; exact hlt

theorem pow2Le_pow2 (n : Nat) : ∃ k, pow2Le n = 2 ^ k := by
  unfold pow2Le
  exact stepPow_pow2 ⟨1, by norm_num⟩ (stepPow_pow2 ⟨2, by norm_num⟩ (stepPow_pow2 ⟨4, by norm_num⟩
    (stepPow_pow2 ⟨8, by norm_num⟩ (stepPow_pow2 ⟨16, by norm_num⟩ (stepPow_pow2 ⟨32, by norm_num⟩
      (stepPow_pow2 ⟨64, by norm_num⟩ ⟨0, rfl⟩))))))

theorem pow2Le_le {n : Nat} (hn : 1 ≤ n) : pow2Le n ≤ n := by
  unfold pow2Le
  exact stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le hn))))))

theorem pow2Le_lt {n : Nat} (hn : n < 2 ^ 128) : n < 2 * pow2Le n := by
  unfold pow2Le
  have e64 : (18446744073709551616 : Nat) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : Nat) = 2 ^ 32 := by norm_num
  have e16 : (65536 : Nat) = 2 ^ 16 := by norm_num
  have e8 : (256 : Nat) = 2 ^ 8 := by norm_num
  have e4 : (16 : Nat) = 2 ^ 4 := by norm_num
  have e2 : (4 : Nat) = 2 ^ 2 := by norm_num
  have e1 : (2 : Nat) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  have h1 := stepPow_lt (n := n) (d := 64) (p := 1) (by simpa using hn)
  have h2 := stepPow_lt (n := n) (d := 32) (p := _) h1
  have h3 := stepPow_lt (n := n) (d := 16) (p := _) h2
  have h4 := stepPow_lt (n := n) (d := 8) (p := _) h3
  have h5 := stepPow_lt (n := n) (d := 4) (p := _) h4
  have h6 := stepPow_lt (n := n) (d := 2) (p := _) h5
  have h7 := stepPow_lt (n := n) (d := 1) (p := _) h6
  rw [pow_one, mul_comm] at h7
  exact h7

theorem not_proper_gcd {p M : Nat} (hp : p.Prime) :
    (and (Nat.blt 1 (Nat.gcd p M)) (Nat.blt (Nat.gcd p M) p)) = false := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p M) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl]; simp

theorem not_oldComp {p : Nat} (hp : p.Prime) : oldComp p = false := by
  unfold oldComp
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p ALL_PRIMES) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl, cond_false]
    cases Nat.blt 1 p
    · rfl
    · unfold compCol
      dsimp only
      simp only [not_proper_gcd hp, cond_false, cond_true]

theorem not_comp {p : Nat} (hp : p.Prime) : comp p = false := by
  simp only [comp, forceNat_eq, rawComp, not_oldComp hp, not_proper_gcd hp, Bool.false_or]

theorem mem_insertOrd (v : Nat) : ∀ (l : List Nat) (u : Nat), u ∈ insertOrd v l ↔ u = v ∨ u ∈ l
  | [], u => by simp [insertOrd]
  | a :: t, u => by
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false, List.mem_cons, List.mem_cons, mem_insertOrd v t u]; tauto
      · have hva : v = a := Nat.eq_of_beq_eq_true heq
        subst hva; rw [cond_false, cond_true, List.mem_cons]; tauto
    · rw [cond_true, List.mem_cons]

theorem pairwise_insertOrd (v : Nat) : ∀ (l : List Nat), l.Pairwise (· < ·) → (insertOrd v l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false]
        have hav : a < v := by
          have h1 := blt_false.mp hlt
          have h2 := beq_false_iff.mp heq
          omega
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, pairwise_insertOrd v t ht⟩
        rcases (mem_insertOrd v t u).mp hu with rfl | hu
        · exact hav
        · exact ha u hu
      · rw [cond_false, cond_true]; exact h
    · rw [cond_true]
      have hva : v < a := Nat.blt_eq.mp hlt
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hva
      · exact lt_trans hva (ha u hu)

-- Section 3. Setting and invariants.

def succProd (X : List Nat) : Nat := (X.map (fun x => x + 1)).prod

def opens (X : List Nat) : List Nat :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset Nat) (m : Nat) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  allowed : ∀ p ∈ P, p ∉ ([7,17,67,83,331,661,53] : List Nat)
  seed : ∃ q ∈ P, q % 3 = 2 ∧ ∀ r ∈ P, ¬ q ∣ r + 1
  up : 64 * (∏ p ∈ P, (p + 1)) < 81 * (∏ p ∈ P, p)
  low : (2 ^ 400 - 1) * 81 * (∏ p ∈ P, p) ≤ 2 ^ 400 * 64 * (∏ p ∈ P, (p + 1))
  s1 : ∀ c : Nat, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : Nat, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : Nat, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 7 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)

structure Base (P : Finset Nat) (X : List Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S Pi : Nat) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_desc : OQ.Pairwise (fun a b => b.1 < a.1)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X

structure Inv (P : Finset Nat) (X : List Nat) (N : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S Pi : Nat) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset Nat) (X : List Nat) (N PN W : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S Pi : Nat)
    (l : List Nat) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  hNW : N ≤ W
  hPN : ∃ k, PN = 2 ^ k
  hPN_l : ∀ v ∈ l, PN ≤ v ∧ v < 4 * PN
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cov : ∀ p ∈ P, p < W → p ∈ X ∨ p ∈ l
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  lnotX : ∀ v ∈ l, v ∉ X
  lb : ∀ v ∈ l, N ≤ v ∧ v < W
  lsort : l.Pairwise (· < ·)

-- Section 4. Elementary lemmas on primes, opens, and the 3-adic ledger.

theorem dvd_of_primes {d D : Nat} (hsq : ∀ c : Nat, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : Nat, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : Nat} : isClosed c = false ↔ c ≠ 7 ∧ c ≠ 17 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List Nat} {c : Nat} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : Nat) (X : List Nat) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List Nat} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List Nat} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset Nat} {X : List Nat} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset Nat} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))


theorem root_kill {m : Nat} {P : Finset Nat} (C : Ctx P m)
    {X F : List Nat} {OQ : List (Nat × Nat)} {S Pi : Nat}
    (b : Base P X F OQ S Pi) (h : rootDead S OQ = true) : False := by
  unfold rootDead at h
  rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
  have h27 : 27 ∣ S := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1)
  obtain ⟨q, hq, hqm, unused⟩ := C.seed
  have hqX : q ∈ X := by
    by_contra hn
    have hd3 : 3 ∣ q + 1 := by omega
    have hd81 : 3 ^ 4 ∣ (q + 1) * S := by
      simpa [show (3 : Nat) ^ 4 = 3 * 27 by decide] using Nat.mul_dvd_mul hd3 h27
    have hprod := prod_mul_dvd b.xP b.nd
      (T := {q}) (Finset.singleton_subset_iff.mpr hq)
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hn)
    rw [Finset.prod_singleton, ← b.hS] at hprod
    exact C.led (hd81.trans hprod)
  have hopen : q ∈ opens X := mem_opens_iff.mpr
    ⟨hqX, isClosed_false.mpr
      ⟨fun he => C.allowed q hq (by simp [he]),
       fun he => C.allowed q hq (by simp [he])⟩,
      fun r hr => unused r (b.xP r hr)⟩
  obtain ⟨e, he, heq⟩ := b.op q hopen
  apply h.2 e he
  change Nat.beq (e.1 % 3) 2 = true
  rw [heq, hqm, Nat.beq_refl]

theorem ledger_spec {S c : Nat} (h : ¬ 3 ^ 4 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  unfold ledgerLeftA
  by_contra hlt
  apply h
  have hstep : ∀ k t : Nat, k ≤ c → 3 ^ t ∣ S → k + t = 4 → 3 ^ 4 ∣ 3 ^ c * S := fun k t hkc hts hkt => by
    have h1 : 3 ^ (k + t) ∣ 3 ^ k * S := by rw [pow_add]; exact Nat.mul_dvd_mul_left _ hts
    rw [hkt] at h1
    exact h1.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hkc) S)
  cases h0 : Nat.beq (Nat.mod S 27) 0
  · rw [h0, cond_false] at hlt
    cases h1 : Nat.beq (Nat.mod S 9) 0
    · rw [h1, cond_false] at hlt
      cases h2 : Nat.beq (Nat.mod S 3) 0
      · rw [h2, cond_false] at hlt
        exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S
      · rw [h2, cond_true] at hlt
        exact hstep 3 1 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)) rfl
    · rw [h1, cond_true] at hlt
      exact hstep 2 2 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1)) rfl
  · rw [h0, cond_true] at hlt
    exact hstep 1 3 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)) rfl

theorem pow_unique {N w a i : Nat} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : Nat} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : Nat) (F : List Nat) : ∀ (t : List (Nat × Nat)) (w pw : Nat) (acc : List Nat) (v : Nat),
    v ∈ acc → v ∈ gen N F t w pw acc
  | [], w, pw, acc, v, h => by
    unfold gen; dsimp only
    cases (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact h
    · cases dead F (Nat.sub (Nat.mul pw w) 1)
      · exact (mem_insertOrd _ _ _).mpr (Or.inr h)
      · exact h
  | e :: t, w, pw, acc, v, h => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact acc_sub_gen N F t w pw acc v h
    · exact acc_sub_gen N F t _ _ _ v (acc_sub_gen N F t w pw acc v h)

theorem gen_props (N : Nat) (F : List Nat) : ∀ (t : List (Nat × Nat)) (w pw : Nat) (acc : List Nat),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (gen N F t w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ gen N F t w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | [], w, pw, acc, hs, hb => by
    unfold gen; dsimp only
    cases hwin : (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact ⟨hs, hb⟩
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hwin
      change N < pw * w ∧ pw * w < 2 * N at hwin
      cases hd : dead F (Nat.sub (Nat.mul pw w) 1)
      · refine ⟨pairwise_insertOrd _ acc hs, fun v hv => ?_⟩
        rcases (mem_insertOrd _ acc v).mp hv with rfl | hv
        · exact ⟨by change N ≤ pw * w - 1; omega, by change pw * w - 1 < 2 * N - 1; omega, hd⟩
        · exact hb v hv
      · exact ⟨hs, hb⟩
  | e :: t, w, pw, acc, hs, hb => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact gen_props N F t w pw acc hs hb
    · have h1 := gen_props N F t w pw acc hs hb
      exact gen_props N F t _ _ _ h1.1 h1.2

theorem mem_gen (N : Nat) (F : List Nat) : ∀ (t : List (Nat × Nat)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : Nat) (acc : List Nat), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : Nat, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : Nat), T = 2 ^ i * (d * w) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ gen N F t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hdead => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    unfold gen; dsimp only
    change T - 1 ∈ cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (dead F (pw * w - 1)) acc (insertOrd (pw * w - 1) acc)) acc
    rw [hEq, hg, cond_true, hdead, cond_false]
    exact (mem_insertOrd _ _ _).mpr (Or.inl rfl)
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hdead => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    unfold gen
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (Nat.mul e.1 w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N F t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hdead
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N F t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hdead
      cases hg : Nat.ble (Nat.mul e.1 w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N F t _ _ _ _ ih

theorem acc_sub_genZ (N : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S : Nat) :
    ∀ (k w pw : Nat) (acc : List Nat) (v : Nat), v ∈ acc → v ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 81) 0))
    · exact h
    · exact acc_sub_genZ N F OQ S k _ _ _ v (acc_sub_gen N F OQ w pw acc v h)

theorem genZ_props (N : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S : Nat) :
    ∀ (k w pw : Nat) (acc : List Nat),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (genZ N F OQ S k w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ genZ N F OQ S k w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | 0, _, _, _, hs, hb => ⟨hs, hb⟩
  | k + 1, w, pw, acc, hs, hb => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 81) 0))
    · exact ⟨hs, hb⟩
    · have h1 := gen_props N F OQ w pw acc hs hb
      exact genZ_props N F OQ S k _ _ _ h1.1 h1.2

theorem mem_genZ (N : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S : Nat)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : Nat) (acc : List Nat), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : Nat), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 4 ∣ 3 ^ j * w * S →
    ∀ (T i : Nat), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hdead => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := ((Nat.le_mul_of_pos_left w hzj).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 81) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      have h81 : (81 : Nat) = 3 ^ 4 := by norm_num
      rw [h81] at h0
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    unfold genZ
    change T - 1 ∈ cond (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 81) 0))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc)) acc
    rw [hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N F OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hdead
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N :=
        ((Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N F OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hdead
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : Nat} {P : Finset Nat} (C : Ctx P m) {X : List Nat} {N : Nat} {F : List Nat}
    {OQ : List (Nat × Nat)} {S Pi : Nat} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64)
    {p : Nat} (hp : p ∈ P) (hpN : ¬ p < N) (hpW : p < 2 * N - 1) (hpX : p ∉ X) :
    p ∈ genZ N F OQ S 4 1 (2 * pow2Le N) [] := by
  have b := i.base
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨k2, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ k2 * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : Nat, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : Nat, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := i.cl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ k2 * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ k2 := by
    by_contra hi
    have hi0 : k2 = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ k2 * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ k2 * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 4 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hdead : dead F p = false := by
    unfold dead
    simp only [Bool.or_eq_false_iff, beq_false_iff]
    refine ⟨fun e => C.hz (e ▸ hp), ?_, ?_, not_comp hpp⟩
    · by_contra hm
      rw [Bool.not_eq_false, memB_iff] at hm
      exact hpX (b.fX p hm)
    · by_contra hm
      rw [Bool.not_eq_false, memB_iff] at hm
      exact C.allowed p hp hm
  obtain ⟨kp, hkp⟩ := pow2Le_pow2 N
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  have hmem := mem_genZ N F OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 4 1 (2 * pow2Le N) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by omega) (by omega)
    j d hjL hdD hwN hled (p + 1) k2 hpw (by omega) (by omega) (by rwa [Nat.add_sub_cancel])
  rwa [Nat.add_sub_cancel] at hmem

-- Section 6. Upper bound, jump floor, Mersenne tail, minChildRoot bounds, and `low_kill`.

theorem up_kill_list {m : Nat} {P : Finset Nat} (C : Ctx P m) {X : List Nat}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hchk : upOkA X.prod (succProd X) = true) : False := by
  unfold upOkA at hchk
  rw [Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.up
  rw [← h1, ← h2] at E
  have key : 81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) ≤
      64 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by
    calc
      81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) =
          (∏ p ∈ P \ X.toFinset, p) * (81 * X.prod) := by ac_rfl
      _ ≤ (∏ p ∈ P \ X.toFinset, (p + 1)) * (64 * succProd X) := Nat.mul_le_mul hQ hchk
      _ = 64 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ac_rfl
  omega

theorem up_kill {m : Nat} {P : Finset Nat} (C : Ctx P m) {X F : List Nat}
    {OQ : List (Nat × Nat)} {S Pi : Nat} (b : Base P X F OQ S Pi) (hchk : upOkA Pi S = true) : False :=
  up_kill_list C b.xP b.nd (b.hS ▸ b.hPi ▸ hchk)

theorem jump_inv {m : Nat} {P : Finset Nat} (C : Ctx P m) {X : List Nat} {N : Nat} {F : List Nat}
    {OQ : List (Nat × Nat)} {S Pi : Nat} (i : Inv P X N F OQ S Pi) (hup : upOkA Pi S = false) :
    Inv P X (maxN N (jumpFloor S Pi)) (keepGe (maxN N (jumpFloor S Pi)) F) OQ S Pi := by
  have b := i.base
  rw [maxN_eq]
  have hlt : 64 * S < 81 * Pi := by
    unfold upOkA at hup
    exact ble_false.mp hup
  have hge : N ≤ max N (jumpFloor S Pi) := le_max_left _ _
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    le_trans i.hN hge, fun e he => lt_of_lt_of_le (i.oq_lt e he) hge,
    fun p hp hpM => ?_, fun x hx hxM => (mem_keepGe _ F x).mpr ⟨i.fge x hx (le_trans hge hxM), hxM⟩⟩
  by_cases hpN : p < N
  · exact i.cl p hp hpN
  · by_contra hpX
    have hpJ : p < jumpFloor S Pi := by omega
    unfold jumpFloor at hpJ
    have hple : p ≤ 64 * S / (81 * Pi - 64 * S) := by
      change p < 64 * S / (81 * Pi - 64 * S) + 1 at hpJ; omega
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 81 * Pi - 64 * S)).mp hple
    have hup' : upOkA (p :: X).prod (succProd (p :: X)) = true := by
      rw [List.prod_cons, succProd_cons, ← b.hPi, ← b.hS]
      unfold upOkA
      apply Nat.ble_eq_true_of_le
      change 81 * (p * Pi) ≤ 64 * ((p + 1) * S)
      have h1 : 81 * (p * Pi) = p * (81 * Pi - 64 * S) + p * (64 * S) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]; ring
      have h2 : 64 * ((p + 1) * S) = 64 * S + p * (64 * S) := by ring
      omega
    exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (b.xP x))
      (List.nodup_cons.mpr ⟨hpX, b.nd⟩) hup'

theorem mersenneTail_spec {N PN k : Nat} (hN5 : 5 ≤ N)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN) {T : Finset Nat}
    (hT : ∀ q ∈ T, q.Prime ∧ N ≤ q ∧ ∃ j, q + 1 = 2 ^ j) :
    0 < (mersenneTail PN).2 ∧
      ∏ q ∈ T, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
        ((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat) := by
  have hPN3 : 3 ≤ PN := by omega
  have hbase : ∀ q ∈ T, 2 * PN - 1 ≤ q := by
    intro q hq
    obtain ⟨_, hNq, j, hj⟩ := hT q hq
    have hkj : k < j := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp h)
      rw [← hPN, ← hj] at hpow
      omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkj)
    rw [pow_succ, ← hPN, ← hj] at hpow
    omega
  have h := tail_bound T.card T (2 * PN - 1) rfl (by omega) hbase (by
    intro q hq q' hq' hlt
    obtain ⟨_, _, j, hj⟩ := hT q hq
    obtain ⟨_, _, j', hj'⟩ := hT q' hq'
    have hjj' : j < j' := by
      by_contra h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp h)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hjj')
    rw [pow_succ] at this
    omega)
  refine ⟨by dsimp [mersenneTail]; omega, ?_⟩
  convert h using 1 <;>
    norm_num [mersenneTail, Nat.cast_sub (by omega : 1 ≤ 2 * PN),
      Nat.cast_sub (by omega : 4 ≤ 2 * PN)] <;> ring


-- Subset-product least-child lower bounds for R_A and R_B

theorem minChildRoot_ge_N (N PN led kadv : Nat) (F : List Nat)
    (e : Nat × Nat) (gtAsc : List (Nat × Nat)) :
    N ≤ minChildRoot N PN led kadv F e gtAsc := by
  unfold minChildRoot
  rw [maxN_eq]
  exact le_max_left _ _

theorem minChildRoot_le {m : Nat} {P : Finset Nat} (C : Ctx P m) {X F : List Nat} {OQ : List (Nat × Nat)}
    {S Pi N PN k : Nat} (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    {e : Nat × Nat} (heOQ : e ∈ OQ) {gtAsc : List (Nat × Nat)}
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt_sub : ∀ u ∈ gtAsc, u ∈ OQ)
    (hgt_all : ∀ u ∈ OQ, e.1 < u.1 → u ∈ gtAsc)
    {q : Nat} (hq : q ∈ P) (hqX : q ∉ X) (hNq : N ≤ q)
    (hcq : e.1 ∣ q + 1)
    (hmin : ∀ c' : Nat, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ q + 1 → e.1 ≤ c')
    (kadv : Nat) :
    minChildRoot N PN (ledgerLeftA S) kadv F e gtAsc ≤ q := by
  have hcP : e.1 ∈ P := b.xP e.1 (b.oq e heOQ).1
  have htwice : 2 * e.1 ≤ q + 1 :=
    two_mul_le (C.hP e.1 hcP).1 (C.hP e.1 hcP).2
      (C.hP q hq).1 (C.hP q hq).2 hcq
  unfold minChildRoot
  rw [maxN_eq]
  exact max_le hNq (by omega)

theorem minP23_ge_N (N PN led kadv : Nat) (F : List Nat) :
    N ≤ minP23 N PN led kadv F := Nat.le_refl N

theorem prevAsc_props {OQall prevAsc t : List (Nat × Nat)} {e : Nat × Nat}
    (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    (heq : OQall = prevAsc.reverse ++ e :: t) :
    prevAsc.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ u ∈ prevAsc, u ∈ OQall) ∧
    (∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc) := by
  rw [heq] at hdesc
  have h1 := List.pairwise_append.mp hdesc
  have hrev_asc : prevAsc.Pairwise (fun a b => a.1 < b.1) := by
    have hr := List.pairwise_reverse.mpr h1.1
    simpa only [List.reverse_reverse] using hr
  have hsub : ∀ u ∈ prevAsc, u ∈ OQall := fun u hu => by
    rw [heq]; exact List.mem_append_left _ (List.mem_reverse.mpr hu)
  have hall : ∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc := fun u hu heu => by
    rw [heq, List.mem_append] at hu
    rcases hu with hpre | ht
    · exact List.mem_reverse.mp hpre
    · rcases List.mem_cons.mp ht with rfl | ht'
      · omega
      · have hlt := (List.pairwise_cons.mp h1.2.1).1 u ht'
        omega
  exact ⟨hrev_asc, hsub, hall⟩

-- Compute the exact rational product produced by `mulOpens` on `(t, prevAsc)`:
noncomputable def mulOpensProd (N PN led kadv : Nat) (F : List Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Rat
  | [], _ => 1
  | e :: t, prevAsc =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    ((((mc : Nat) : Rat) + 1) / (((mc : Nat) : Rat) - 1)) * mulOpensProd N PN led kadv F t (e :: prevAsc)

theorem mulOpensProd_pos (N PN led kadv : Nat) (F : List Nat) (hN5 : 5 ≤ N) :
    ∀ t prevAsc, (1 : Rat) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _ => le_rfl
  | e :: t, prevAsc => by
    unfold mulOpensProd; dsimp only
    have hmc5 : 5 ≤ minChildRoot N PN led kadv F e prevAsc :=
      le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : Rat) ≤ minChildRoot N PN led kadv F e prevAsc := by exact_mod_cast hmc5
    have hf1 : (1 : Rat) ≤ (((minChildRoot N PN led kadv F e prevAsc : Nat) : Rat) + 1) /
        (((minChildRoot N PN led kadv F e prevAsc : Nat) : Rat) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact one_le_mul_of_one_le_of_one_le hf1 (mulOpensProd_pos N PN led kadv F hN5 t (e :: prevAsc))

theorem mulOpens_lt_one (N PN led kadv : Nat) (F : List Nat) (hN5 : 5 ≤ N) :
    ∀ (t prevAsc : List (Nat × Nat)) (num den : Nat),
      0 < den →
      mulOpens N PN led kadv F t prevAsc num den = true →
      ((num : Rat) / (den : Rat)) * mulOpensProd N PN led kadv F t prevAsc *
        (if led = 0 then 1
         else (((minP23 N PN led kadv F : Nat) : Rat) + 1) ^ led /
           (((minP23 N PN led kadv F : Nat) : Rat) - 1) ^ led) < 1
  | [], prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk
    unfold mulOpensProd
    rw [mul_one]
    have hdenQ : (0 : Rat) < den := by exact_mod_cast hden
    cases hl0 : Nat.beq led 0
    · rw [hl0, cond_false] at hchk; dsimp only at hchk
      have hne0 : led ≠ 0 := beq_false_iff.mp hl0
      rw [if_neg hne0]
      set q0 := minP23 N PN led kadv F
      have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN led kadv F)
      have hq0Q : (5 : Rat) ≤ q0 := by exact_mod_cast hq0_5
      have hlt_nat : num * (q0 + 1) ^ led < den * (q0 - 1) ^ led := Nat.blt_eq.mp hchk
      have hlt_q : (num : Rat) * ((q0 : Rat) + 1) ^ led < (den : Rat) * ((q0 : Rat) - 1) ^ led := by
        have h := (Nat.cast_lt (α := Rat)).mpr hlt_nat
        push_cast at h
        have hsub : ((q0 - 1 : Nat) : Rat) = (q0 : Rat) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub] at h; exact h
      have hpow_pos : (0 : Rat) < ((q0 : Rat) - 1) ^ led := pow_pos (by linarith) _
      rw [div_mul_div_comm, div_lt_one (mul_pos hdenQ hpow_pos)]
      exact hlt_q
    · rw [hl0, cond_true] at hchk
      have heq0 : led = 0 := Nat.eq_of_beq_eq_true hl0
      rw [if_pos heq0, mul_one, div_lt_one hdenQ]
      exact_mod_cast Nat.blt_eq.mp hchk
  | e :: t, prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk; dsimp only at hchk
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hden' : 0 < Nat.mul den (Nat.sub mc 1) := by change 0 < den * (mc - 1); exact Nat.mul_pos hden (by omega)
    have ih := mulOpens_lt_one N PN led kadv F hN5 t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1)) hden' hchk
    unfold mulOpensProd; dsimp only
    have hsub : ((Nat.sub mc 1 : Nat) : Rat) = (mc : Rat) - 1 := by
      change ((mc - 1 : Nat) : Rat) = (mc : Rat) - 1; rw [Nat.cast_sub (by omega)]; norm_num
    have hdenQ : (0 : Rat) < den := by exact_mod_cast hden
    have hmcQ : (5 : Rat) ≤ mc := by exact_mod_cast hmc5
    have hmc1 : (0 : Rat) < (mc : Rat) - 1 := by linarith
    have heq : ((Nat.mul num (Nat.succ mc) : Nat) : Rat) / ((Nat.mul den (Nat.sub mc 1) : Nat) : Rat) =
        ((num : Rat) / (den : Rat)) * (((mc : Rat) + 1) / ((mc : Rat) - 1)) := by
      change ((num * Nat.succ mc : Nat) : Rat) / ((den * Nat.sub mc 1 : Nat) : Rat) = _
      push_cast; rw [hsub]; field_simp
    rw [heq] at ih
    linarith

theorem prod_RA_le_mulOpensProd {N PN led kadv : Nat} {F : List Nat} {OQall : List (Nat × Nat)}
    (hN5 : 5 ≤ N) (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    {g : Nat → Nat} :
    ∀ (t prevAsc : List (Nat × Nat)) (S : Finset Nat),
      OQall = prevAsc.reverse ++ t →
      Set.InjOn g (S : Set Nat) →
      (∀ q ∈ S, 2 ≤ q) →
      (∀ q ∈ S, ∃ e ∈ t, g q = e.1 ∧
        ∀ gt, gt.Pairwise (fun a b => a.1 < b.1) →
          (∀ u ∈ gt, u ∈ OQall) → (∀ u ∈ OQall, e.1 < u.1 → u ∈ gt) →
          minChildRoot N PN led kadv F e gt ≤ q) →
      ∏ q ∈ S, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _, S, _, _, _, hS => by
    have hSe : S = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq; obtain ⟨_, he, _⟩ := hS q hq; exact List.not_mem_nil he
    rw [hSe, Finset.prod_empty]; exact le_rfl
  | e :: t, prevAsc, S, heq, hinj, hq2, hS => by
    classical
    unfold mulOpensProd; dsimp only
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : Rat) ≤ mc := by exact_mod_cast hmc5
    have hf1 : (1 : Rat) ≤ (((mc : Nat) : Rat) + 1) / (((mc : Nat) : Rat) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨h_asc, h_sub, h_all⟩ := prevAsc_props hdesc heq
    have heq' : OQall = (e :: prevAsc).reverse ++ t := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]; exact heq
    have hno_dup : ∀ u ∈ t, u.1 ≠ e.1 := fun u hu => by
      rw [heq] at hdesc
      have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hdesc).2.1).1 u hu
      omega
    set Se := S.filter (fun q => g q = e.1)
    set St := S.filter (fun q => ¬ g q = e.1)
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun q => g q = e.1)
      (fun q => ((q : Rat) + 1) / ((q : Rat) - 1))
    have hSt : ∏ q ∈ St, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤ mulOpensProd N PN led kadv F t (e :: prevAsc) := by
      refine prod_RA_le_mulOpensProd hN5 hdesc t (e :: prevAsc) St heq'
        (fun a ha b hb hab => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
        (fun q hq => hq2 q (Finset.mem_filter.mp hq).1)
        (fun q hq => ?_)
      obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨e', he', hge', hbd⟩ := hS q hqS
      rcases List.mem_cons.mp he' with rfl | het
      · exact absurd hge' hne
      · exact ⟨e', het, hge', hbd⟩
    have hSe : ∏ q ∈ Se, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤ (((mc : Nat) : Rat) + 1) / (((mc : Nat) : Rat) - 1) := by
      by_cases hne : Se.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hsing : Se = {q0} := by
          ext q; rw [Finset.mem_singleton]
          constructor
          · intro hq
            have h1 := (Finset.mem_filter.mp hq).2
            have h2 := (Finset.mem_filter.mp hq0).2
            exact hinj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq0).1 (h1.trans h2.symm)
          · rintro rfl; exact hq0
        rw [hsing, Finset.prod_singleton]
        obtain ⟨hq0S, hge0⟩ := Finset.mem_filter.mp hq0
        obtain ⟨e', he', hge', hbd⟩ := hS q0 hq0S
        rcases List.mem_cons.mp he' with rfl | het
        · exact B_anti (by omega) (hbd prevAsc h_asc h_sub h_all)
        · exact absurd (hge'.symm.trans hge0) (hno_dup e' het)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact hf1
    have hSt0 : (0 : Rat) ≤ ∏ q ∈ St, (((q : Rat) + 1) / ((q : Rat) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (by have := hq2 q (Finset.mem_filter.mp hq).1; omega)
    rw [← hsplit]
    exact mul_le_mul hSe hSt hSt0 (le_trans zero_le_one hf1)

theorem balance_q {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    1 ≤ ((BASE_NUM : Rat) / (BASE_DEN : Rat)) * ∏ p ∈ P, (1 + 1 / (p : Rat)) := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : Rat) < ∏ p ∈ P, (p : Rat) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((BASE_DEN : Nat) : Rat) * ∏ p ∈ P, (p : Rat) ≤
      ((BASE_NUM : Nat) : Rat) * ∏ p ∈ P, ((p : Rat) + 1) := by
    have hn : BASE_DEN * (∏ p ∈ P, p) ≤ BASE_NUM * (∏ p ∈ P, (p + 1)) := by
      have h := C.low
      norm_num [BASE_NUM, BASE_DEN] at h ⊢
      exact h
    have hc := (Nat.cast_le (α := Rat)).mpr hn
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hc
  have e : ∏ p ∈ P, (1 + 1 / (p : Rat)) = (∏ p ∈ P, ((p : Rat) + 1)) / ∏ p ∈ P, (p : Rat) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : Rat) < p := by exact_mod_cast hpos p hp
    field_simp
  rw [e, ← mul_div_assoc]
  have hBD : (0 : Rat) < BASE_DEN := by norm_num [BASE_DEN]
  apply (le_div_iff₀ hY).mpr
  rw [one_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ hBD).mpr
  simpa only [one_mul, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hcast

theorem weight_list : ∀ X : List Nat, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : Nat => 1 + 1 / (x : Rat))).prod = (succProd X : Rat) / (X.prod : Rat)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : Rat) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : Rat) < (t.prod : Rat) := by exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

set_option maxHeartbeats 1200000 in
theorem low_kill {m : Nat} {P : Finset Nat} (C : Ctx P m) {X F : List Nat}
    {OQ : List (Nat × Nat)} {S Pi N PN k mode : Nat}
    (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hchk : lowOkMode mode F OQ S Pi N PN = true) : False := by
  classical
  unfold lowOkMode at hchk
  rcases Bool.or_eq_true_iff.mp hchk with hroot | hchk
  · exact root_kill C b hroot
  · dsimp only at hchk
    cases hN5b : Nat.blt N 5
    · rw [hN5b, cond_false] at hchk
      have hN5 : 5 ≤ N := blt_false.mp hN5b
      set kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
      obtain ⟨g, hg⟩ := exists_child ({3} : Finset Nat)
      have hnz : ∀ {c : Nat}, c ∉ ({3} : Finset Nat) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
      have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
      have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
      have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
        by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
      have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
        fun p hp h1 => by
          obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
          exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
            two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
      have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
        fun q _ hgq h1 => by
          have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
      have hpath := path_bound g (fun q => ((q : Rat) + 1) / ((q : Rat) - 1)) (P.filter (fun p => p ∉ X)).card
        (P.filter (fun p => p ∉ X)) rfl
        (fun q hq => (C.hP q (hQP q hq)).1.pos)
        (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
        (fun q hq q' hq' hgq he => by
          obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
          exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
        (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
        (fun q hq hgq => by
          obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
          exact B_step hc.two_le h2)
      generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
      have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
        rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
      have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
        rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
      have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
      have hβ0 : ∀ q ∈ R, (0 : Rat) ≤ ((q : Rat) + 1) / ((q : Rat) - 1) := fun q hq =>
        B_nonneg (C.hP q (hRP q hq)).1.pos
      set RA := R.filter (fun q => g q ≠ 1)
      set R1 := R.filter (fun q => ¬ g q ≠ 1)
      set RB := R1.filter (fun q => 3 ∣ q + 1)
      set RC := R1.filter (fun q => ¬ 3 ∣ q + 1)
      have hinjA : Set.InjOn g (RA : Set Nat) := fun q hq q' hq' he => by
        obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
        exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
      have hprodA : ∏ q ∈ RA, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] := by
        refine prod_RA_le_mulOpensProd hN5 b.oq_desc OQ [] RA rfl hinjA
          (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le) fun q hq => ?_
        obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
        have hqP := hRP q hqR
        obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
        have hcX : g q ∈ X := by
          by_contra hcX; exact hRg q hqR (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
        have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX,
          isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
          fun x hx hcx => hQX q (hRQ q hqR) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
        obtain ⟨e, he, hec⟩ := b.op _ hop
        refine ⟨e, he, hec.symm, fun gt hasc hsub hall => ?_⟩
        exact minChildRoot_le C b hcl hPN hPN1 hPN2 he hasc hsub hall hqP (hQX q (hRQ q hqR))
          (hQN q (hRQ q hqR)) (hec.symm ▸ (hg q).1)
          (fun c' hc' hc'2 hc'3 hcd' => hec.symm ▸ (hg q).2.2.2 c' hc' hc'2 (by simpa using hc'3) hcd') kadv
      have hpowC : ∀ q ∈ RC, q.Prime ∧ N ≤ q ∧ ∃ k', q + 1 = 2 ^ k' := fun q hq => by
        obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
        refine ⟨(C.hP q (hRP q hqR)).1, hQN q (hRQ q hqR), two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_⟩
        have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
        rw [Finset.mem_singleton] at this
        exact hzq (this ▸ hcd)
      obtain ⟨hmt_pos, hprodC⟩ := mersenneTail_spec hN5 hPN hPN1 hPN2 hpowC
      have hcardB : RB.card ≤ ledgerLeftA S := by
        refine ledger_spec fun hd => ?_
        have hsub : ∀ q ∈ RB, q ∈ R := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have h1 := prod_mul_dvd b.xP b.nd (T := RB) (fun q hq => hRP q (hsub q hq))
          (fun q hq => hQX q (hRQ q (hsub q hq)))
        have h2 : 3 ^ RB.card ∣ ∏ q ∈ RB, (q + 1) := by
          rw [← Finset.prod_const]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
        rw [← b.hS] at h1
        exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 S).trans h1))
      have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
      have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
      have hden0 : 0 < Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail PN).2 :=
        Nat.mul_pos (Nat.mul_pos (by unfold BASE_DEN; norm_num) hPipos) hmt_pos
      have hbase_rat : (BASE_NUM : Rat) / (BASE_DEN : Rat) = ((BASE_NUM : Rat) / (BASE_DEN : Rat)) := by
        rfl
      have hlt_mul := mulOpens_lt_one N PN (ledgerLeftA S) kadv F hN5 OQ []
        (Nat.mul (Nat.mul BASE_NUM S) (mersenneTail PN).1)
        (Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail PN).2) hden0 hchk
      have hnum_rat : ((Nat.mul (Nat.mul BASE_NUM S) (mersenneTail PN).1 : Nat) : Rat) /
          ((Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail PN).2 : Nat) : Rat) =
          (((BASE_NUM : Rat) / (BASE_DEN : Rat))) * ((S : Rat) / (Pi : Rat)) *
            (((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat)) := by
        have hPiQ : (0 : Rat) < Pi := by exact_mod_cast hPipos
        have hmtQ : (0 : Rat) < (mersenneTail PN).2 := by exact_mod_cast hmt_pos
        have hBDQ : (0 : Rat) < BASE_DEN := by unfold BASE_DEN; norm_num
        change ((BASE_NUM * S * (mersenneTail PN).1 : Nat) : Rat) /
          ((BASE_DEN * Pi * (mersenneTail PN).2 : Nat) : Rat) = _
        rw [← hbase_rat]; push_cast; field_simp
      rw [hnum_rat] at hlt_mul
      have hprodB : ∏ q ∈ RB, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
          if ledgerLeftA S = 0 then 1
          else (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) + 1) ^ ledgerLeftA S /
            (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) - 1) ^ ledgerLeftA S := by
        by_cases hl0 : ledgerLeftA S = 0
        · rw [if_pos hl0]
          have hRB0 : RB = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hRB0, Finset.prod_empty]
        · rw [if_neg hl0]
          set q0 := minP23 N PN (ledgerLeftA S) kadv F
          have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN (ledgerLeftA S) kadv F)
          have hq0Q : (5 : Rat) ≤ q0 := by exact_mod_cast hq0_5
          have hB_q0_1 : (1 : Rat) ≤ ((q0 : Rat) + 1) / ((q0 : Rat) - 1) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          have hle_each : ∀ q ∈ RB, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤ ((q0 : Rat) + 1) / ((q0 : Rat) - 1) := by
            intro q hq
            apply B_anti (by omega)
            change N ≤ q
            exact hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
          have h1 : ∏ q ∈ RB, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
              (((q0 : Rat) + 1) / ((q0 : Rat) - 1)) ^ RB.card := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hle_each
          exact h1.trans (by rw [← div_pow]; exact pow_le_pow_right₀ hB_q0_1 hcardB)
      have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
        (fun q => ((q : Rat) + 1) / ((q : Rat) - 1))
      have hsplit2 := Finset.prod_filter_mul_prod_filter_not R1 (fun q => 3 ∣ q + 1)
        (fun q => ((q : Rat) + 1) / ((q : Rat) - 1))
      have hA0 : (0 : Rat) ≤ mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] :=
        le_trans zero_le_one (mulOpensProd_pos N PN (ledgerLeftA S) kadv F hN5 OQ [])
      have hB_prod0 : (0 : Rat) ≤ ∏ q ∈ RB, (((q : Rat) + 1) / ((q : Rat) - 1)) :=
        Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hC_prod0 : (0 : Rat) ≤ ∏ q ∈ RC, (((q : Rat) + 1) / ((q : Rat) - 1)) :=
        Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hRbound : ∏ q ∈ R, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
          (((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat)) *
            mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
            (if ledgerLeftA S = 0 then 1
             else (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) + 1) ^ ledgerLeftA S /
               (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) - 1) ^ ledgerLeftA S) := by
        have hBC : ∏ q ∈ R1, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
            (if ledgerLeftA S = 0 then 1
             else (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) + 1) ^ ledgerLeftA S /
               (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) - 1) ^ ledgerLeftA S) *
              (((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat)) := by
          rw [← hsplit2]
          exact mul_le_mul hprodB hprodC hC_prod0 (le_trans hB_prod0 hprodB)
        have h1 : ∏ q ∈ R, (((q : Rat) + 1) / ((q : Rat) - 1)) ≤
            mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
              ((if ledgerLeftA S = 0 then 1
                else (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) + 1) ^ ledgerLeftA S /
                  (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) - 1) ^ ledgerLeftA S) *
                (((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat))) := by
          rw [← hsplit1]
          exact mul_le_mul hprodA hBC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) hA0
        linarith
      have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
        ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
      have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : Rat))
      rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
      have hbal := balance_q C
      rw [← hsplitP] at hbal
      have hSq : (0 : Rat) ≤ (S : Rat) / (Pi : Rat) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hQle := hpath.trans hRbound
      have h2 : (S : Rat) / (Pi : Rat) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : Rat)) ≤
          (S : Rat) / (Pi : Rat) * ((((mersenneTail PN).1 : Rat) / ((mersenneTail PN).2 : Rat)) *
            mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
            (if ledgerLeftA S = 0 then 1
             else (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) + 1) ^ ledgerLeftA S /
               (((minP23 N PN (ledgerLeftA S) kadv F : Nat) : Rat) - 1) ^ ledgerLeftA S)) :=
        mul_le_mul_of_nonneg_left hQle hSq
      have hchain := mul_le_mul_of_nonneg_left h2 (by norm_num [BASE_NUM, BASE_DEN] : (0 : Rat) ≤ (BASE_NUM : Rat) / (BASE_DEN : Rat))
      linarith
    · rw [hN5b, cond_true] at hchk; exact absurd hchk (by simp)

-- Section 7. Search soundness.

theorem win_of_inv {m : Nat} {P : Finset Nat} (C : Ctx P m) {X F : List Nat} {N : Nat}
    {OQ : List (Nat × Nat)} {S Pi : Nat} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64) :
    Win P X N (pow2Le N) (2 * N - 1) F OQ S Pi (genZ N F OQ S 4 1 (2 * pow2Le N) []) := by
  have hgp := genZ_props N F OQ S 4 1 (2 * pow2Le N) [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil)
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  refine ⟨i.base, i.hN, by omega, pow2Le_pow2 N, fun v hv => ?_, i.oq_lt,
    fun p hp hpW => ?_, i.fge, fun v hv hvX => ?_,
    fun v hv => ⟨(hgp.2 v hv).1, (hgp.2 v hv).2.1⟩, hgp.1⟩
  · have hvb := hgp.2 v hv
    exact ⟨le_trans hple hvb.1, by omega⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i hNlt hp hpN hpW hpX)
  · have hd := (hgp.2 v hv).2.2
    have hvF : v ∈ F := i.fge v hvX (hgp.2 v hv).1
    unfold dead at hd
    rw [(memB_iff v F).mpr hvF, Bool.true_or, Bool.or_true] at hd
    exact absurd hd (by simp)

theorem win_cl_head {P : Finset Nat} {X F : List Nat} {N PN W y : Nat} {OQ : List (Nat × Nat)}
    {S Pi : Nat} {r : List Nat} (w : Win P X N PN W F OQ S Pi (y :: r)) :
    ∀ p ∈ P, p < y → p ∈ X := by
  intro p hp hpy
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  rcases w.cov p hp (lt_trans hpy hyW) with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := (List.pairwise_cons.mp w.lsort).1 p hr
      omega

theorem pny_spec {PN y k : Nat} (hPN : PN = 2 ^ k) (h1 : PN ≤ y) (h2 : y < 4 * PN) :
    ∃ k', cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN = 2 ^ k' ∧
      cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN ≤ y ∧
      y < 2 * cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN := by
  cases hb : Nat.ble (Nat.mul 2 PN) y
  · rw [cond_false]
    exact ⟨k, hPN, h1, ble_false.mp hb⟩
  · rw [cond_true]
    exact ⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring,
      Nat.le_of_ble_eq_true hb, by change y < 2 * (2 * PN); omega⟩

theorem inv_incl {P : Finset Nat} {X F : List Nat} {N PN W y : Nat}
    {OQ : List (Nat × Nat)} {S Pi : Nat} {r : List Nat}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∈ P) :
    Inv P (y :: X) (y + 1) (keepGe (y + 1) F) (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi) := by
  have b := w.base
  have hyX : y ∉ X := w.lnotX y List.mem_cons_self
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hcl_y := win_cl_head w
  obtain ⟨kPN, hkPN⟩ := w.hPN
  have hyPN := w.hPN_l y List.mem_cons_self
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hyP) (b.xP x)
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  have hPi' : y * Pi = (y :: X).prod := by rw [List.prod_cons, b.hPi]
  have hdesc_k : (keepO (y + 1) OQ).Pairwise (fun a c => c.1 < a.1) :=
    b.oq_desc.sublist (keepO_sublist (y + 1) OQ)
  refine ⟨⟨hXP', hnd', hS', hPi', fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x ((mem_keepGe _ F x).mp hx).1)⟩,
    by omega, fun e he => ?_, fun p hp hpy => ?_, fun x hx hxy => ?_⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        dsimp only
        exact pny_spec hkPN hyPN.1 hyPN.2
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · unfold consO
    cases isClosed y
    · rw [cond_false]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, hdesc_k⟩
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact lt_of_lt_of_le (w.oq_lt e h1) hyN
    · rw [cond_true]; exact hdesc_k
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    unfold consO
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; omega
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        have := w.oq_lt e h1; omega
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      have := w.oq_lt e h1; omega
  · by_cases hpy' : p = y
    · exact hpy' ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl_y p hp (by omega))
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩

theorem win_excl {P : Finset Nat} {X F : List Nat} {N PN W y : Nat} {OQ : List (Nat × Nat)}
    {S Pi : Nat} {r : List Nat}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∉ P) :
    Win P X (y + 1) PN W (keepGe (y + 1) F) OQ S Pi r := by
  have b := w.base
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  obtain ⟨hylt, hrsort⟩ := List.pairwise_cons.mp w.lsort
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    by omega, by omega, w.hPN, fun v hv => w.hPN_l v (List.mem_cons_of_mem _ hv),
    fun e he => by have := w.oq_lt e he; omega,
    fun p hp hpW => ?_,
    fun x hx hxy => (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩,
    fun v hv => w.lnotX v (List.mem_cons_of_mem _ hv),
    fun v hv => ⟨by have := hylt v hv; omega, (w.lb v (List.mem_cons_of_mem _ hv)).2⟩, hrsort⟩
  rcases w.cov p hp hpW with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | hr
    · exact absurd hp hyP
    · exact Or.inr hr

theorem sound {m : Nat} {P : Finset Nat} (C : Ctx P m)  (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False) :
    ∀ (f N PN W : Nat) (F : List Nat) (OQ : List (Nat × Nat)) (S Pi : Nat) (ol : Option (List Nat)) (X : List Nat),
      (match ol with | none => Inv P X N F OQ S Pi | some l => Win P X N PN W F OQ S Pi l) →
      search holes f N PN W F OQ S Pi ol = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, hs => by simp [search] at hs
  | f + 1, N, PN, W, F, OQ, S, Pi, none, X, hi, hs => by
    unfold search at hs; simp only [forceNat_eq] at hs
    cases hup : upOkA Pi S
    · rw [hup, cond_false] at hs
      have hi1 := jump_inv C hi hup
      set N1 := maxN N (jumpFloor S Pi)
      set F1 := keepGe N1 F
      cases hhole : isHole holes Pi N1 S F1 OQ
      · rw [hhole, cond_false] at hs
        cases hltb : Nat.blt N1 18446744073709551616
        · rw [hltb, cond_false] at hs; simp at hs
        · rw [hltb, cond_true] at hs
          have hlt : N1 < 2 ^ 64 := lt_of_lt_of_eq (Nat.blt_eq.mp hltb) (by norm_num)
          cases hlow : lowOkMode 0 F1 OQ S Pi N1 (pow2Le N1)
          · rw [hlow, cond_false] at hs
            exact sound C  holes hh f N1 (pow2Le N1) (2 * N1 - 1) F1 OQ S Pi (some _) X (win_of_inv C hi1 hlt) hs
          · obtain ⟨kp, hkp⟩ := pow2Le_pow2 N1
            exact low_kill C hi1.base hi1.cl hkp (pow2Le_le hi1.hN)
              (pow2Le_lt (lt_trans hlt (by norm_num : 2 ^ 64 < 2 ^ 128))) hlow
      · exact hh _ _ _ _ _ (isHole_mem holes _ _ _ _ _ hhole) X hi1
    · exact up_kill C hi.base hup
  | f + 1, N, PN, W, F, OQ, S, Pi, some [], X, hw, hs => by
    unfold search at hs
    simp only [forceNat_eq] at hs
    have hi : Inv P X W (keepGe W F) OQ S Pi :=
      ⟨⟨hw.base.xP, hw.base.nd, hw.base.hS, hw.base.hPi, hw.base.oq, hw.base.oq_desc, hw.base.op,
        fun x hx => hw.base.fX x ((mem_keepGe W F x).mp hx).1⟩,
       le_trans hw.hN hw.hNW, fun e he => lt_of_lt_of_le (hw.oq_lt e he) hw.hNW,
       fun p hp hpW => (hw.cov p hp hpW).resolve_right List.not_mem_nil,
       fun x hx hxW => (mem_keepGe W F x).mpr ⟨hw.fge x hx (le_trans hw.hNW hxW), hxW⟩⟩
    exact sound C  holes hh f W 1 W (keepGe W F) OQ S Pi none X hi hs
  | f + 1, N, PN, W, F, OQ, S, Pi, some (y :: r), X, hw, hs => by
    unfold search at hs; simp only [forceNat_eq] at hs
    cases hlow : lowOkMode 0 F OQ S Pi y
        (cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN)
    · rw [hlow, cond_false, Bool.and_eq_true] at hs
      by_cases hyP : y ∈ P
      · exact sound C  holes hh f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (y :: X)
          (inv_incl hw hyP) hs.1
      · exact sound C  holes hh f (y + 1) PN W _ _ _ _ (some r) X (win_excl hw hyP) hs.2
    · obtain ⟨kPN, hkPN⟩ := hw.hPN
      have hyPN := hw.hPN_l y List.mem_cons_self
      obtain ⟨k', hk', hk1, hk2⟩ := pny_spec hkPN hyPN.1 hyPN.2
      exact low_kill C hw.base (win_cl_head hw) hk' hk1 hk2 hlow

def Claim (P : Finset Nat) (s : Hole) : Prop :=
  ∀ X, Inv P X s.2.1 s.2.2.2.1 s.2.2.2.2 s.2.2.1 s.1 → False

theorem inv_root {P : Finset Nat} {X : List Nat}
    (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup) (hop : opens X = [])
    (hcl : ∀ p ∈ P, p < 3 → p ∈ X) :
    Inv P X 3 X [] (succProd X) X.prod :=
  ⟨⟨hXP, hn, rfl, rfl, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
    fun c hc => absurd (hop ▸ hc) List.not_mem_nil, fun _ hx => hx⟩,
   by norm_num, fun _ h => absurd h List.not_mem_nil, hcl, fun _ hx _ => hx⟩


def checks (children : List Hole) (s : Hole) : Bool :=
  search children 128 s.2.1 1 s.2.1 s.2.2.2.1 s.2.2.2.2 s.2.2.1 s.1 none

theorem closeChunk {P : Finset Nat} {m : Nat} (C : Ctx P m)
    (s : Hole) (children : List Hole) (numerical : checks children s = true)
    (previous : ∀ t ∈ children, Claim P t) : Claim P s := by
  obtain ⟨pi,n,succ,f,oq⟩ := s
  exact fun X i => sound C  children (fun pi n succ f oq h => previous (pi,n,succ,f,oq) h)
    128 n 1 n f oq succ pi none X i numerical

abbrev Node := Hole × List Nat

def selected (nodes : List Node) (indices : List Nat) : List Hole :=
  indices.filterMap fun i => (nodes.map Prod.fst)[i]?

def Valid : List Node → Prop
  | [] => True
  | (s, indices) :: nodes => checks (selected nodes indices) s = true ∧ Valid nodes

theorem graph_sound {P : Finset Nat} {m : Nat} (C : Ctx P m) :
    ∀ nodes : List Node, Valid nodes → ∀ e ∈ nodes, Claim P e.1
  | [], _, _, he => absurd he List.not_mem_nil
  | (s, indices) :: nodes, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · apply closeChunk C s (selected nodes indices) h.1
      intro t ht
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
      exact graph_sound C nodes h.2 e he
    · exact graph_sound C nodes h.2 e he

end SupportK2



-- The factorization budget is adapted from the Apache-2.0 licensed merged
-- main proof support_H3.lean, blob b1e0ddcd19222fdcfd2083c91ec3e5a53f53cec3.

namespace SupportSeed

lemma exists_prime_mod_three_two (n : Nat) (hn : n % 3 = 2) :
    ∃ q : Nat, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_rfl, hn⟩
    have hn2 : 2 ≤ n := by omega
    obtain ⟨a, ha, ha2, hal⟩ := (Nat.not_prime_iff_exists_dvd_lt hn2).mp hp
    let b := n / a
    have hb : b < n := Nat.div_lt_self (by omega) ha2
    have eqn : a * b = n := Nat.mul_div_cancel' ha
    have choice : a % 3 = 2 ∨ b % 3 = 2 := by
      have amod := Nat.mod_lt a (by decide : 0 < 3)
      have bmod := Nat.mod_lt b (by decide : 0 < 3)
      have he : (a % 3 * (b % 3)) % 3 = 2 := by
        simpa only [← Nat.mul_mod, eqn] using hn
      have aa : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have bb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases aa with ha3 | ha3 | ha3 <;> rcases bb with hb3 | hb3 | hb3 <;> simp_all
    rcases choice with h | h
    · obtain ⟨q, hq, hd, hm⟩ := ih a hal h
      exact ⟨q, hq, hd.trans ha, hm⟩
    · obtain ⟨q, hq, hd, hm⟩ := ih b hb h
      refine ⟨q, hq, hd.trans ?_, hm⟩
      rw [← eqn]
      exact dvd_mul_left _ _

lemma seed_residue (p : Nat) (pp : p.Prime) (hp : 400 < p) (hm : p % 3 = 2) :
    ((2 ^ p + 1) / 3) % 3 = 2 := by
  have oddp := pp.odd_of_ne_two (by omega)
  have pmod : p % 6 = 5 := by
    obtain ⟨a, ha⟩ := oddp
    omega
  have prep : p = 6 * (p / 6) + 5 := by omega
  have two6 : (2 : Nat) ^ 6 % 9 = 1 := by decide
  have hp9 : 2 ^ p % 9 = 5 := by
    rw [prep, pow_add, pow_mul, Nat.mul_mod]
    rw [Nat.pow_mod, two6]
    norm_num
  omega

lemma seed_support (p k : Nat) (T : Finset Nat)
    (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (eqn : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r))
    (q : Nat) (hq : q.Prime) (hq3 : 3 < q) (hd : q ∣ 2 ^ p + 1) :
    q ∈ T ∧ ∀ r ∈ T, ¬q ∣ r + 1 := by
  classical
  have prodQ : (∏ r ∈ T, r).factorization q = (if q ∈ T then 1 else 0) := by
    rw [Nat.factorization_prod_apply (fun r hr => (pr r hr).1.ne_zero)]
    calc
      (∑ r ∈ T, r.factorization q) = ∑ r ∈ T, (if r = q then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [(pr r hr).1.factorization]
        by_cases h : r = q <;> simp [h]
      _ = _ := by simp
  have two : (2 : Nat).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  have three : (3 : Nat).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)
  have h := congrArg (fun x : Nat => x.factorization q) eqn
  change ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))).factorization q =
    (2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)).factorization q at h
  rw [Nat.factorization_mul (by positivity) (Finset.prod_pos fun r _ => Nat.succ_pos r).ne',
    Nat.factorization_mul (by positivity) (Finset.prod_pos fun r hr => (pr r hr).1.pos).ne',
    Finsupp.add_apply, Finsupp.add_apply, prodQ,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)] at h
  simp only [show 9 = 3 ^ 2 by decide, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, two, three, mul_zero, add_zero, zero_add] at h
  change (2 ^ p + 1).factorization q + (∑ r ∈ T, (r + 1).factorization q) =
    (if q ∈ T then 1 else 0) at h
  have seedpos := hq.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  change 0 < (2 ^ p + 1).factorization q at seedpos
  have mem : q ∈ T := by
    by_contra hn
    rw [if_neg hn] at h
    omega
  rw [if_pos mem] at h
  refine ⟨mem, ?_⟩
  intro r hr hdvd
  have pos := hq.factorization_pos_of_dvd (Nat.succ_ne_zero r) hdvd
  change 0 < (r + 1).factorization q at pos
  have term := Finset.single_le_sum (f := fun j => (j + 1).factorization q)
    (fun j _ => Nat.zero_le _) hr
  omega

lemma exists_seed_root (p k : Nat) (T : Finset Nat)
    (pp : p.Prime) (hp : 400 < p) (hm : p % 3 = 2)
    (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (eqn : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∃ q ∈ T, q % 3 = 2 ∧ ∀ r ∈ T, ¬q ∣ r + 1 := by
  have hmod := seed_residue p pp hp hm
  obtain ⟨q, hq, hqd, hqm⟩ := exists_prime_mod_three_two _ hmod
  have three : 3 ∣ 2 ^ p + 1 := by
    have oddp := pp.odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := oddp
    rw [ha, pow_succ, pow_mul]
    have e : ((2 : Nat) ^ 2) ^ a % 3 = 1 := by norm_num [Nat.pow_mod]
    omega
  have hd : q ∣ 2 ^ p + 1 := hqd.trans (Nat.div_dvd_of_dvd three)
  have oddseed : (2 ^ p + 1) % 2 = 1 := by
    have p0 : p ≠ 0 := by omega
    norm_num [Nat.add_mod, Nat.pow_mod, p0]
  have q3 : 3 < q := by
    have q2 := hq.two_le
    have ne2 : q ≠ 2 := by
      intro he
      subst q
      have z := Nat.mod_eq_zero_of_dvd hd
      omega
    omega
  obtain ⟨mem, unused⟩ := seed_support p k T pr eqn q hq q3 hd
  exact ⟨q, mem, hqm, unused⟩

end SupportSeed



namespace SupportBridge
open Finset

theorem prime_product_valuation (U : Finset Nat)
    (pr : ∀ p ∈ U, p.Prime) (q : Nat) :
    (∏ p ∈ U, p).factorization q = if q ∈ U then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (pr p hp).ne_zero)]
  calc
    (∑ p ∈ U, p.factorization q) = ∑ p ∈ U, if p = q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(pr p hp).factorization]
      by_cases h : p = q <;> simp [h]
    _ = _ := by simp

theorem valuation_budget (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p)
    (q : Nat) :
    (∑ p ∈ U, (p + 1).factorization q) ≤
      a * (2 : Nat).factorization q + 3 * (3 : Nat).factorization q +
        (if q ∈ U then 1 else 0) := by
  have h := ((Nat.factorization_le_iff_dvd
    (Finset.prod_pos (fun p _ => Nat.succ_pos p)).ne'
    (show 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p) ≠ 0 by
      exact (Nat.mul_pos (by positivity) (Finset.prod_pos (fun p hp => (pr p hp).pos))).ne')).mpr hd) q
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) (Finset.prod_pos (fun p hp => (pr p hp).pos)).ne',
    Finsupp.add_apply, prime_product_valuation U pr q,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply] at h
  simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h

theorem odd_budget (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p)
    (q : Nat) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    (∑ p ∈ U, (p + 1).factorization q) ≤ (if q ∈ U then 1 else 0) := by
  have h := valuation_budget U a pr hd q
  simpa [Nat.prime_two.factorization, Nat.prime_three.factorization,
    hq2, hq3, Ne.symm hq2, Ne.symm hq3] using h

theorem shifted_closed (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p)
    (q : Nat) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (p : Nat) (hp : p ∈ U) (hqp : q ∣ p + 1) : q ∈ U := by
  have b := odd_budget U a pr hd q hq2 hq3
  have pos := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
  change 0 < (p + 1).factorization q at pos
  have term := Finset.single_le_sum (f := fun r => (r + 1).factorization q)
    (fun r _ => Nat.zero_le _) hp
  by_contra hn
  rw [if_neg hn] at b
  omega

theorem shifted_unique (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p)
    (q : Nat) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (p : Nat) (hp : p ∈ U) (r : Nat) (hr : r ∈ U)
    (hqp : q ∣ p + 1) (hqr : q ∣ r + 1) : p = r := by
  have b := odd_budget U a pr hd q hq2 hq3
  have posp := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
  have posr := hq.factorization_pos_of_dvd (Nat.succ_ne_zero r) hqr
  change 0 < (p + 1).factorization q at posp
  change 0 < (r + 1).factorization q at posr
  by_contra hpr
  have pair := Finset.add_le_sum (f := fun x => (x + 1).factorization q)
    (fun x _ => Nat.zero_le _) hp hr hpr
  split_ifs at b <;> omega

theorem shifted_squarefree (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p)
    (q : Nat) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (p : Nat) (hp : p ∈ U) : ¬ q * q ∣ p + 1 := by
  intro hs
  have powdvd : q ^ 2 ∣ p + 1 := by simpa [pow_two] using hs
  have large := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp powdvd
  change 2 ≤ (p + 1).factorization q at large
  have b := odd_budget U a pr hd q hq2 hq3
  have term := Finset.single_le_sum (f := fun r => (r + 1).factorization q)
    (fun r _ => Nat.zero_le _) hp
  split_ifs at b <;> omega

theorem ternary_budget (U : Finset Nat) (a : Nat)
    (pr : ∀ p ∈ U, p.Prime) (h3 : 3 ∉ U)
    (hd : (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * ∏ p ∈ U, p) :
    ¬ 3 ^ 4 ∣ ∏ p ∈ U, (p + 1) := by
  intro hs
  have b := valuation_budget U a pr hd 3
  have large := (Nat.prime_three.pow_dvd_iff_le_factorization
    (Finset.prod_pos (fun p _ => Nat.succ_pos p)).ne').mp hs
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at large
  change 4 ≤ ∑ p ∈ U, (p + 1).factorization 3 at large
  simp [Nat.prime_two.factorization, Nat.prime_three.factorization, h3] at b
  omega

end SupportBridge


namespace SupportK2.Certificate


def s0 : Hole := (1,4,1,[],[])

def s1 : Hole := (95,513,120,[],[(19,16)])

def s2 : Hole := (5,37,6,[],[(5,4)])

def s3 : Hole := (12245,112,15360,[],[(79,64),(31,16)])

def s4 : Hole := (7285,2260,9216,[],[(47,32),(31,16),(5,4)])

def s5 : Hole := (9455,191,11904,[],[(61,32),(5,4)])

def s6 : Hole := (1555115,931,1966080,[],[(127,64),(79,64),(31,16)])

def s7 : Hole := (1789937365,4868,2264924160,[],[(1151,1024),(127,64),(79,64),(31,16)])

def s8 : Hole := (2368440145,2395,2996305920,[],[(1523,1024),(79,64),(31,16)])

def s9 : Hole := (1472693905,54208,1863843840,[],[(947,512),(127,64),(31,16)])

def s10 : Hole := (9395602055215,6045,11889341890560,[],[(3967,2048),(1523,1024),(79,64)])

def s11 : Hole := (14426168923195,6092,18253495664640,[],[(6091,4096),(79,64),(31,16)])

def s12 : Hole := (75851968336399326443408965,63488,95998555390241911634657280,[],[(63487,32768),(10111,8192),(8191,4096),(6091,4096)])

def s13 : Hole := (1937803864247516245217143507021240165,261516,2452523637568022967816594359498833920,[],[(194911,131072),(131071,65536),(63487,32768),(10111,8192),(8191,4096)])

def s14 : Hole := (9455,381,11904,[],[(61,32),(5,4)])

def s15 : Hole := (1763556055,1735,2230714368,[],[(487,256),(383,256),(5,4)])

def s16 : Hole := (18131626753206145,2558,22929438387732480,[],[(2557,2048),(1531,1024),(61,32)])

def s17 : Hole := (13834495031484235,1952,17497366588293120,[],[(1951,1024),(1531,1024),(1279,1024)])

def s18 : Hole := (557977534595693503639677353562854695,21094,706156839225691970416100717950402560,[],[(16381,8192),(12241,8192),(2557,2048),(61,32)])

def s19 : Hole := (113992675012610714103153906086641438844605,345798,144271562099407564484240302561015030087680,[],[(131071,65536),(40903,32768),(12241,8192),(61,32)])

def s20 : Hole := (259208369852495622453535,6122,327998005212310331719680,[],[(6121,4096),(1951,1024),(1279,1024)])

def s21 : Hole := (3172969655364398914453721935,12242,4015351579809103080912322560,[],[(12241,8192),(1951,1024),(1279,1024)])

def s22 : Hole := (34779742082981608912450423835485,130252,44017773128811051861866887249920,[],[(16381,8192),(6121,4096),(1951,1024),(1279,1024)])

def s23 : Hole := (4558615574558482461763789502540854435,20827680,5769497559539522189638616645621514240,[],[(131071,65536),(16381,8192),(6121,4096),(1951,1024),(1279,1024)])

def s24 : Hole := (5509934555794477761523045675009000502844035663816066257156165,693811689,6973510912126372036519164634830364868057947459824618747985920,[],[(536866807,268435456),(33548287,16777216),(6121,4096),(1951,1024),(1279,1024)])

def s25 : Hole := (17372985868435444136798775465839378665,524288,21987624932070043300178129313847050240,[],[(524287,262144),(15607,8192),(8191,4096),(6121,4096),(1279,1024)])

def s26 : Hole := (180871371806418030820135,10613,228893760729814338109440,[],[(5113,4096),(1951,1024),(1531,1024)])

def s27 : Hole := (1763556055,3469,2230714368,[],[(487,256),(383,256),(5,4)])

def s28 : Hole := (118282480314740305,499712,149700707144957952,[],[(499711,262144),(131071,65536),(191,128),(5,4)])

def s29 : Hole := (28899595,5253,36569088,[],[(3967,2048),(47,32),(5,4)])

def s30 : Hole := (44751755,6144,56623104,[],[(6143,4096),(47,32),(31,16),(5,4)])

def s31 : Hole := (236716582645,14645,299573968896,[],[(8191,4096),(3967,2048),(47,32),(5,4)])

def s32 : Hole := (4272024166994315,77688,5406710990635008,[],[(18047,16384),(8191,4096),(3967,2048),(5,4)])

def s33 : Hole := (3877654340307745,138181,4907620758454272,[],[(16381,8192),(3967,2048),(47,32),(5,4)])

def s34 : Hole := (4847718895986955,51409,6135274882990080,[],[(20479,16384),(8191,4096),(3967,2048),(47,32)])

def s35 : Hole := (536382401986553604935,95204,678848276487909408768,[],[(95203,65536),(8191,4096),(47,32),(5,4)])

def s36 : Hole := (615383979813272028565,126944,778836334746292715520,[],[(126943,65536),(20479,16384),(8191,4096),(47,32)])

def s37 : Hole := (44337210895253097693034529410892640235,1048448,56114221714286604239376643099522498560,[],[(1048447,524288),(524287,262144),(131071,65536),(126943,65536),(20479,16384),(47,32)])

def s38 : Hole := (14605,352,18432,[],[(127,64),(23,16),(5,4)])

def s39 : Hole := (5593715,4271,7077888,[],[(383,256),(127,64),(23,16),(5,4)])

def graph : List Node := [(s0,[0,37,3,4,2,1]),(s1,[]),(s2,[]),(s3,[2]),(s4,[24,25]),(s5,[22,8]),(s6,[2,0,1]),(s7,[]),(s8,[1,2]),(s9,[]),(s10,[]),(s11,[0]),(s12,[0]),(s13,[]),(s14,[0,2,1]),(s15,[11]),(s16,[2,1]),(s17,[8,2]),(s18,[]),(s19,[]),(s20,[4,1,0]),(s21,[]),(s22,[0]),(s23,[0]),(s24,[]),(s25,[]),(s26,[]),(s27,[]),(s28,[]),(s29,[1]),(s30,[]),(s31,[1,0,2,3]),(s32,[]),(s33,[]),(s34,[1]),(s35,[]),(s36,[0]),(s37,[]),(s38,[0]),(s39,[])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c0 : checks (selected (graph.drop 1) [0,37,3,4,2,1]) s0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c1 : checks (selected (graph.drop 2) []) s1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c2 : checks (selected (graph.drop 3) []) s2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c3 : checks (selected (graph.drop 4) [2]) s3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c4 : checks (selected (graph.drop 5) [24,25]) s4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c5 : checks (selected (graph.drop 6) [22,8]) s5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c6 : checks (selected (graph.drop 7) [2,0,1]) s6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c7 : checks (selected (graph.drop 8) []) s7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c8 : checks (selected (graph.drop 9) [1,2]) s8 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c9 : checks (selected (graph.drop 10) []) s9 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c10 : checks (selected (graph.drop 11) []) s10 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c11 : checks (selected (graph.drop 12) [0]) s11 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c12 : checks (selected (graph.drop 13) [0]) s12 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c13 : checks (selected (graph.drop 14) []) s13 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c14 : checks (selected (graph.drop 15) [0,2,1]) s14 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c15 : checks (selected (graph.drop 16) [11]) s15 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c16 : checks (selected (graph.drop 17) [2,1]) s16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c17 : checks (selected (graph.drop 18) [8,2]) s17 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c18 : checks (selected (graph.drop 19) []) s18 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c19 : checks (selected (graph.drop 20) []) s19 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c20 : checks (selected (graph.drop 21) [4,1,0]) s20 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c21 : checks (selected (graph.drop 22) []) s21 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c22 : checks (selected (graph.drop 23) [0]) s22 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c23 : checks (selected (graph.drop 24) [0]) s23 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c24 : checks (selected (graph.drop 25) []) s24 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c25 : checks (selected (graph.drop 26) []) s25 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c26 : checks (selected (graph.drop 27) []) s26 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c27 : checks (selected (graph.drop 28) []) s27 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c28 : checks (selected (graph.drop 29) []) s28 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c29 : checks (selected (graph.drop 30) [1]) s29 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c30 : checks (selected (graph.drop 31) []) s30 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c31 : checks (selected (graph.drop 32) [1,0,2,3]) s31 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c32 : checks (selected (graph.drop 33) []) s32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c33 : checks (selected (graph.drop 34) []) s33 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c34 : checks (selected (graph.drop 35) [1]) s34 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c35 : checks (selected (graph.drop 36) []) s35 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c36 : checks (selected (graph.drop 37) [0]) s36 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c37 : checks (selected (graph.drop 38) []) s37 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c38 : checks (selected (graph.drop 39) [0]) s38 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
private theorem c39 : checks (selected (graph.drop 40) []) s39 = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem closed {P : Finset Nat} {m : Nat} (C : Ctx P m) : Claim P s0 :=
  graph_sound C graph ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,True.intro⟩ (s0,[0,37,3,4,2,1]) (by simp only [graph, List.mem_cons, true_or, or_true])
end SupportK2.Certificate


namespace SupportBridge
open Finset

lemma ledger_divisibility (p : Nat) (T : Finset Nat) (pp : p.Prime) (hp : 400 < p)
    (eqn : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 6) * 81 * (∏ r ∈ T, r)) :
    (∏ r ∈ T, (r + 1)) ∣ 2 ^ (p - 6) * 3 ^ 3 * (∏ r ∈ T, r) := by
  have hd3 : 3 ∣ 2 ^ p + 1 := by
    obtain ⟨a, ha⟩ := pp.odd_of_ne_two (by omega)
    rw [ha, pow_succ, pow_mul]
    have hpow : ((2 : Nat) ^ 2) ^ a % 3 = 1 := by norm_num [Nat.pow_mod]
    omega
  obtain ⟨d, hd⟩ := hd3
  have cancel : d * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 6) * 3 ^ 3 * (∏ r ∈ T, r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3 * (d * ∏ r ∈ T, (r + 1)) = (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) := by rw [hd]; ac_rfl
      _ = 2 ^ (p - 6) * 81 * (∏ r ∈ T, r) := eqn
      _ = 3 * (2 ^ (p - 6) * 3 ^ 3 * (∏ r ∈ T, r)) := by
        rw [show (81 : Nat) = 3 * 3 ^ 3 by decide]
        ac_rfl
  exact ⟨d, by rw [← cancel]; ac_rfl⟩

lemma ratio_bounds (p : Nat) (T : Finset Nat) (hp : 400 < p)
    (_pr : ∀ r ∈ T, r.Prime)
    (eqn : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p - 6) * 81 * (∏ r ∈ T, r)) :
    64 * (∏ r ∈ T, (r + 1)) < 81 * (∏ r ∈ T, r) ∧
      (2 ^ 400 - 1) * 81 * (∏ r ∈ T, r) ≤
      2 ^ 400 * 64 * (∏ r ∈ T, (r + 1)) := by
  let S := ∏ r ∈ T, (r + 1)
  let P := ∏ r ∈ T, r
  have spos : 0 < S := Finset.prod_pos fun r _ => Nat.succ_pos r
  have tpos : 0 < 2 ^ (p - 6) := by positivity
  have exp : 2 ^ p = 64 * 2 ^ (p - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_add]
    congr 1
    omega
  change (2 ^ p + 1) * S = 2 ^ (p - 6) * 81 * P at eqn
  have upper : 64 * S < 81 * P := by
    apply (Nat.mul_lt_mul_left tpos).mp
    calc
      2 ^ (p - 6) * (64 * S) = (64 * 2 ^ (p - 6)) * S := by ac_rfl
      _ < (64 * 2 ^ (p - 6) + 1) * S :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) spos
      _ = 2 ^ (p - 6) * (81 * P) := by
        rw [← exp, eqn]
        ac_rfl
  refine ⟨upper, ?_⟩
  have balance : 2 ^ p * (81 * P) = (2 ^ p + 1) * (64 * S) := by
    calc
      2 ^ p * (81 * P) = 64 * (2 ^ (p - 6) * 81 * P) := by rw [exp]; ac_rfl
      _ = 64 * ((2 ^ p + 1) * S) := by rw [eqn]
      _ = (2 ^ p + 1) * (64 * S) := by ac_rfl
  have power : 2 ^ 400 ≤ 2 ^ p := Nat.pow_le_pow_right (n := 2) (i := 400) (j := p) (by decide : 0 < 2) hp.le
  have arith : (2 ^ 400 - 1) * (2 ^ p + 1) ≤ 2 ^ 400 * 2 ^ p := by
    calc
      (2 ^ 400 - 1) * (2 ^ p + 1) =
          (2 ^ 400 - 1) * 2 ^ p + (2 ^ 400 - 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (2 ^ 400 - 1) * 2 ^ p + 2 ^ p :=
        Nat.add_le_add_left ((Nat.sub_le _ _).trans power) _
      _ = 2 ^ 400 * 2 ^ p := by
        conv_rhs => rw [← Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 400)]
        rw [Nat.add_mul, Nat.one_mul]
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2 ^ p)).mp
  calc
    2 ^ p * ((2 ^ 400 - 1) * 81 * P) = (2 ^ 400 - 1) * (2 ^ p * (81 * P)) := by ac_rfl
    _ = ((2 ^ 400 - 1) * (2 ^ p + 1)) * (64 * S) := by rw [balance]; ac_rfl
    _ ≤ (2 ^ 400 * 2 ^ p) * (64 * S) := Nat.mul_le_mul_right _ arith
    _ = 2 ^ p * (2 ^ 400 * 64 * S) := by ac_rfl

end SupportBridge

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro p pp hp hm T allowed eqn _small no53 _count
  have primes : ∀ r ∈ T, r.Prime := fun r hr => (allowed r hr).1
  have pairs : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(allowed r hr).1, (allowed r hr).2.1⟩
  have no3 : 3 ∉ T := by
    intro h
    have := (allowed 3 h).2.1
    omega
  have shifted := SupportBridge.ledger_divisibility p T pp hp eqn
  have bounds := SupportBridge.ratio_bounds p T hp primes eqn
  have fullAllowed : ∀ r ∈ T, r ∉ ([7,17,67,83,331,661,53] : List Nat) := by
    intro r hr hb
    have hforbid := (allowed r hr).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact no53 hr | exact hforbid (by simp)
  let C : SupportK2.Ctx T 0 := {
    hP := fun r hr => ⟨primes r hr, by have := (allowed r hr).2.1; omega⟩
    hz := no3
    allowed := fullAllowed
    seed := SupportSeed.exists_seed_root p 2 T pp hp hm pairs (by simpa using eqn)
    up := bounds.1
    low := bounds.2
    s1 := SupportBridge.shifted_closed T (p - 6) primes shifted
    s3 := SupportBridge.shifted_unique T (p - 6) primes shifted
    s6 := SupportBridge.shifted_squarefree T (p - 6) primes shifted
    hc547 := by
      intro r hr hd
      have mem := SupportBridge.shifted_closed T (p - 6) primes shifted 7
        (by decide) (by decide) (by decide) r hr hd
      exact fullAllowed 7 mem (by simp)
    hc257 := by
      intro r hr hd
      have mem := SupportBridge.shifted_closed T (p - 6) primes shifted 17
        (by decide) (by decide) (by decide) r hr hd
      exact fullAllowed 17 mem (by simp)
    led := SupportBridge.ternary_budget T (p - 6) primes no3 shifted
  }
  have initial3 : SupportK2.Inv T [] 3 [] [] 1 1 := by
    apply SupportK2.inv_root
    · simp
    · simp
    · rfl
    · intro r hr hlt
      have := (allowed r hr).2.1
      omega
  have initial : SupportK2.Inv T [] 4 [] [] 1 1 :=
    SupportK2.jump_inv C initial3 (by decide)
  exact False.elim (SupportK2.Certificate.closed C [] initial)

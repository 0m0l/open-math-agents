import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-
# The branch with 6007 but without 43 or 61

We use the split of @PastaPastaPasta. Two further primes are forced by
successor divisibility. Removing the five specified primes leaves only
7, 11, 37 and 6007 as possible factors greater than three outside the
remaining set. At most one further factor of three is available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FivePrimes

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p &&
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61].contains p)) &&
  screen 1932603526239887549803994252391864289109339509128715096521154760097473322842713334880537815621382780261040198067534903364696684339711938315195632698145096064969588505799768762724904312676552850165721609726773891603219669146142123289312012443921389738982482865496658631998771481304132146095020195646650274610366083702290507295476761899862386423318264784139987708046193436548781179392411066673712166029644367503341888297086707656646646458671367370767003651954680981941910008660448896990851378521123234258806531540999513098920250891284284735277974478357901791238983735460252399327390846344670713769890544445083196345200836763296344313338764311958931313353578664539573662688826391112625510639524922249129877371670017322386603296151159969553701960082600469178305702970209382473938498289071112683654944367090236413913208833208638815808182203454269575771756202884961274143459934259814819213586364072657320603043123819715310179199714630243599310911257133770799783355575677408475738073686085578150320075974926325965165081996805300333506687594961309074860720467158250855618509828519127366463956564368486078043058065660205911599869100164846573231545638826832450971012347650037529462980590882752192076527618034154794828909786928596310064275300313703640706683802601437543145611391418671455661638686714180128806486454905384661239985311070148402480945791527814114438018348501118169390041303529603611635648599299928983120392142144923481867712062494568723562533035948090366518533537172725615747953276674537961346357646089339970844793211007408832071973172510427171265917038168522582631178674414796435036994314199391982209800450362406981103218526994103056771206593181306680756064867121703062006131190714949859311322566076614537894424859090049379665761316755954399692622647321840115576842090020864505671475241777664903786691180593042660518648190461172283296068978319532190160083788107310793663204378163998575664407670478617100050543941910271508862528715967201859397030211997539922346795466042267427631549636690121263985121422785444344386414502547846876695363791627616372064627468622416726474624697591996675801506206997689089300879001866841833108807126848229904752768218958894996248220758740322134128702887467580857977547234311925567951264455395901913600988476076083136814748088179734162142632642268747640870681968650661557653699653594719660423954554933949984360098054234659475537679712414763368438579550072101558329945136362097959488320216595152571803082116368316362141466952326533988905755901617698318890267808977878951211398227749969666413461927327564820015821782443521203938275656448125569536044599733617317730791773035879682059882335534909019819994548951732118733292947851178649997745207419708730116725525162271997125987001909855689513896788081542722461624744046059576643064187959287799610337786915098771555804476734850683085017651907655385051585777724834126729877339791458282024230697637218212699462180901832000026804911773629896306163513861126983004638902375951502890800565866395276785671727522600310038013678868720672160807663012256681992964791745138622754944363853131523498784504633997809006164832180924753927892133327089757101317765116614157017107501189165075212082877504358246082321055677523594748458227066428792558969571227836722770481797265298330536976200997505316144208290139477578899240344431088003161527965788631010482254917054366584044876092875025925009921041475590871254067355732960088803100518351025172434463122978539537548371118931529971476648300042519014067122612195485191263835708918669630253048625751919900437414963605265963800832595096376931366742980849638505873375105580752638501868914300512010805067539829816834329598393015827590337120954323949224556072003327421399758492433427128347577025744692629715874880045482937775440637467496735272247622980997107707294012562433168637458101999974064988125230393273810614484831508537119930701748327540701473688181458924389812290602388839435162024551937943921217709641447087877432608449565834405804139000167134707760848647731983095432601341388172334379367668448585857463728989656721439926976519212692306409929772599548214252794837951384558708897119085869227071147119332786701947367056578755525716857736576502130658609338603747653200542103860570316098812716190640222063246958565306521427827351415333409687230461125832381113199863552679048525456153357376070268373509558527586254072705197762073719529164557039999710900217701693418374931992227806472162136876100840867425556096994002983830715808209804192996009189865198403264139981190541452777264352298669233755470238874546830165314574286179150961193523769926934236491582104561893270471153017632714025262290603971209580865643917974856317233685026714470344877751218964791491298818183416306562567409896983711430503938937889746737981895730129175676676881394025007865916341782514352224618814489420695647471055281031664106578472758931535943874085841026737749866290266175749071281723305105020631496064543895558687604620798355093739043758311533224840086043097261776034746976038678318909651196322298323366768761507973784727473307776224841981822794362492277981849313326489118276085072878072846291451539787633192904946449865795928919206200084942637332002334430137337538693653982985845266287700105432485152862343931648438726794557539256257205035021139606231317567040492822682757644366054579861332016989291048101421671667131253869289463072925062105795207775123817852232881771611745300514455730300506633868288756727393332559089 p &&
  screen 711307397794864299071451844689168343528758608329322299981523845099592712970994681572298561347167253937146962698644136306017100005 p &&
  screen 289205159883277 p

private def mult (j p : ℕ) : ℕ :=
  cond (keep (2*p-1)) 2 <| cond (keep (4*p-1)) 4 <| cond (j == 0)
    (cond (keep (8*p-1)) 8 10) 6

private def fee (j u n : ℕ) : ℕ :=
  forceNat (mult j (n-1)) fun k =>
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], v, l => emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l))))))
  | h :: H, v, l =>
    walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l)

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble y x) (x :: y :: ys) (y :: place x ys)

private def decreasing : List ℕ → List ℕ
  | [] => []
  | x :: xs => place x (decreasing xs)

private def discard (j u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | g, n :: ns => forceNat (fee j u n) fun d =>
    cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      · exact le_trans (ge z mem) le
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      refine List.pairwise_cons.mpr ⟨?_,ih sorted⟩
      intro z hz
      rcases (mem_place _ _ _).mp hz with rfl|mem
      · exact le_of_not_ge le
      · exact ge z mem

private lemma sorted_decreasing (l : List ℕ) : (decreasing l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [decreasing]
  | cons x l ih => exact place_sorted x ih

private lemma discard_mem {n j u g : ℕ} {l : List ℕ} (order : l.Pairwise (· ≥ ·)) (mem : n ∈ l)
    (ge : g ≤ ((l.filter (fun x => n ≤ x)).map (fee j u)).sum) : n ∈ discard j u g l := by
  induction l generalizing g with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp order
    have nx : n ≤ x := (List.mem_cons.mp mem).elim (fun e => e.le) (bound n)
    rw [discard,forceNat_eq]
    by_cases done : g ≤ fee j u x
    · rw [Nat.ble_eq.mpr done,cond_true]
      exact mem
    rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp done),cond_false]
    simp [nx] at ge
    apply ih sorted _ (by omega)
    by_contra no
    have e := (List.mem_cons.mp mem).resolve_right no
    have empty : (l.filter fun y => n ≤ y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,le⟩ := List.mem_filter.mp hy
      have yn := bound y my
      have : n = y := le_antisymm (of_decide_eq_true le) (e.symm ▸ yn)
      exact no (this.symm ▸ my)
    simp [empty] at ge
    exact done ge

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen,forceNat_eq] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61] : List ℕ).contains p = false := by simpa using out
  simp only [keep,forceNat_eq,screen_ok _ hp,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit,forceNat_eq,cond_eq_ite]
  split_ifs <;> (repeat' apply layer_old h) <;> exact h

set_option maxHeartbeats 1500000 in
private lemma emit_new {x i v lo u : ℕ} (l : List ℕ)
    (e : x = 2^i * v) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) : x ∈ emit lo u v l := by
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  let r := cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0
  have rv : r ≤ i := by
    unfold r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true]
      exact (Nat.log2_lt (Nat.div_pos le pos).ne').mpr ((Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      omega
  let n := v <<< r
  have high : lo < n := by
    unfold n r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true,Nat.shiftLeft_eq,mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.log2_lt (Nat.div_pos le pos).ne').mp (by omega))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false,Nat.shiftLeft_zero]
      omega
  have rep : x = 2^(i-r) * n := by
    rw [show n = v <<< r from rfl,Nat.shiftLeft_eq,mul_comm v,← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  have cap : i-r ≤ 5 := by
    by_contra! bad
    have : 2^6*n ≤ x := by rw [rep]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    omega
  rw [emit,forceNat_eq,forceNat_eq]
  generalize hn : v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0) = y
  change n = y at hn
  subst y
  simp only [cond_eq_ite,beq_iff_eq]
  split_ifs <;> simp only [mem_layer,allowed,and_true] <;>
    interval_cases i-r <;> norm_num at rep <;> omega

private lemma walk_old {x : ℕ} {l : List ℕ} (mem : x ∈ l) (j lo u : ℕ) (H : List ℕ) (v : ℕ) :
    x ∈ walk j lo u H v l := by
  induction H generalizing v l with
  | nil =>
    rw [walk]
    apply emit_old
    cases (j == 0) <;> simp only [cond_true,cond_false]
    · apply emit_old
      cases (j == 1) <;> simp only [cond_true,cond_false]
      · apply emit_old
        cases (j == 2) <;> simp only [cond_true,cond_false]
        · exact emit_old mem _ _ _
        · exact mem
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 3)
    (good : ∀ h ∈ H, Nat.Prime h) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) (l : List ℕ) {b v i : ℕ}
    (rep : x = 2^i * (b*v)) (dv : v ∣ 3^j * H.prod) : x ∈ walk j lo u H b l := by
  induction H generalizing v b l with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨k,le',rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    rw [walk]
    by_cases zero : k = 0
    · apply emit_new _ (i := i) _ lt le small allowed res
      simpa [zero] using rep
    · rw [show (j == 0) = false by simp; omega,cond_false]
      apply emit_old
      by_cases one : k = 1
      · apply emit_new _ (i := i) _ lt le small allowed res
        simpa [one,mul_comm b] using rep
      · rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        by_cases two : k = 2
        · apply emit_new _ (i := i) _ lt le small allowed res
          rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
          exact rep
        · have three : k = 3 := by omega
          rw [show (j == 2) = false by simp; omega,cond_false]
          apply emit_old
          apply emit_new _ (i := i) _ lt le small allowed res
          rw [three,show (3:ℕ)^3 = 27 by decide,mul_comm b] at rep
          exact rep
  | cons h H ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ H, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * H.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    rw [walk]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {j n : ℕ} {H : List ℕ}
    (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) :
    ∃ v, v ∣ 3^j * H.prod ∧ ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ 3^j * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp.2 p hp (dvd_trans pi dv) with rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small := ((hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)).trans supp.1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ))
    (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (small : u < 64 * (lo+1)) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part (by omega) even supp
  have res : (p+1)%3 ≠ 1 := by
    intro h
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  exact walk_new cap good lt le small (by simpa using keep_ok hp out) res [] e hv

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  high : ∀ h, h ∈ P ∨ h ∈ H → 3 < h
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {j lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State (left j (p+1)) (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · have := s.cap
    unfold left
    split_ifs <;> omega
  · have t := s.ternary
    rw [← add_sum_erase P _ hp] at t
    have := s.cap
    unfold left
    split_ifs with full nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero full
      have ge := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero nine
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero three
      have ge := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1 ≠ 0) div
      omega
    · omega
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · intro h hh
    apply s.high
    rcases hh with x | y
    · exact Or.inl (mem_of_mem_erase x)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at y
      rcases y with rfl | ⟨mem,_⟩
      · exact Or.inl hp
      · exact Or.inr mem
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported j H (p+1) := by
  refine ⟨(single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans s.ternary,?_⟩
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma mult_ge (j p : ℕ) : 2 ≤ mult j p := by
  simp only [mult,cond_eq_ite]
  split_ifs <;> decide

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ))
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : keep (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    exact keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 5 → v = 1 ∨ v = 2 ∨ v = 4 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 3) : ¬t ∣ v := by
      intro dv
      have dp : t ∣ p+1 := eq.symm ▸ dvd_mul_of_dvd_right dv _
      rcases s.support p hp t pr dp with rfl | rfl | ⟨h,_⟩
      · omega
      · have := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans s.ternary
        have := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
        omega
      · have := s.high t h; omega
    have h3 := miss 3 (by decide) (by decide) (by decide)
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4
  · rcases h with rfl|rfl|rfl <;> norm_num at live <;>
      simp only [mult,cond_eq_ite,live] <;> split_ifs <;> omega
  · simp only [mult,cond_eq_ite,beq_iff_eq]
    split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  let k : ℚ := mult j (n-1)
  (k+2)/(k*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have big : (2 : ℚ) ≤ mult j (n-1) := by exact_mod_cast mult_ge _ _
  have kp : (0 : ℚ) < mult j (n-1) := by linarith
  simp only [loss,W]
  field_simp
  linarith

private lemma weight_pos (j p : ℕ) (hp : 2 ≤ p) : 0 < 1 - loss j (p+1) := by
  have small := le_W j (p+1) (by omega)
  have h : W (p+1) < 1 := by
    rw [W,div_lt_one (by positivity)]
    exact_mod_cast show 2 < p+1 by omega
  linarith

private lemma le_weight (j p : ℕ) (hp : 2 ≤ p) : A p ≤ weight j p := by
  have pos : 0 < p := by omega
  rw [weight,le_inv_comm₀ (by unfold A; positivity) (weight_pos j p hp)]
  have eq : (A p)⁻¹ = 1 - 1 / ((p : ℚ)+1) := by unfold A; field_simp; ring
  rw [eq]
  have kp : (0 : ℚ) < mult j p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c) (step : mult j c * c ≤ p+1) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have kp : (0 : ℚ) < mult j c := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - 2 / ((mult j c : ℚ) * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  refine sub_le_sub_left ((le_W j (p+1) (by omega)).trans ?_) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast step)

private lemma path_loss (j : ℕ) (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, loss j (q+1)) ≤ (∏ q ∈ Q, weight j q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp := high p (mem_insert_self p Q)
    have eq : (weight j p)⁻¹ = 1 - loss j (p+1) := inv_inv _
    have pos := (weight_pos j p hp).le
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; dsimp only; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; dsimp only; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ)) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, loss j n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, weight j q := by
    refine path_bound f (weight j) P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => le_weight j p (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact weight_step (high p hp) (high _ h) (s.successor hp h (out p hp) ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss j Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, weight j q := by
      apply prod_pos
      intro q hq
      exact inv_pos.mpr (weight_pos j q (high q (mem_filter.mp hq).1))
    have loss : (∏ q ∈ Q, weight j q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * v) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private def debit (u n : ℕ) : ℚ :=
  if n = 1 <<< n.log2 then (if u < n then W n else 0) else 2 / (u : ℚ)

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ (2*((H.length : ℚ)+j) + 4) / (u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have ok : ∀ n ∈ F, ∃ h ∈ H, h ∣ n := fun _ hn => (mem_filter.mp hn).2
    choose! f mem dv using ok
    refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
    · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
    · intro x hx y hy e
      obtain ⟨p,hp,px,_⟩ := prop x (sub (mem_filter.mp hx).1)
      obtain ⟨q,hq,qy,_⟩ := prop y (sub (mem_filter.mp hy).1)
      subst x y
      exact congrArg (· + 1) (s.unique p hp q hq (f _) (Or.inr (mem _ hx)) (dv _ hx) (e.symm ▸ dv _ hy))
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc d
        rcases supp.2 c pc d with h | rfl | ⟨h,_⟩
        · exact Or.inl h
        · exact (fail d).elim
        · exact (no ⟨c,h,d⟩).elim
      obtain ⟨v,hv,i,eq⟩ := odd_part (by omega) (s.even hp) pure
      simp at hv
      subst v
      rw [mul_one,← pow_succ] at eq
      have bad := (mem_filter.mp mem).2
      exact bad (by rw [eq,Nat.shiftLeft_eq,one_mul,Nat.log2_two_pow])
    let D := P.filter fun p => 3 ∣ p+1
    have card : G.card ≤ D.card := by
      refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
      · intro n hn
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        simpa using (show p ∈ D from mem_filter.mpr ⟨hp,div _ hn⟩)
      · intro n hn m hm e
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        obtain ⟨q,hq,rfl,_⟩ := prop m (sub (mem_filter.mp hm).1)
        simpa using congrArg Nat.succ e
    refine card.trans (le_trans ?_ s.ternary)
    calc D.card = ∑ _p ∈ D, 1 := by simp
         _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
           exact sum_le_sum fun p hp => (by decide : Nat.Prime 3).factorization_pos_of_dvd
             (by omega) (mem_filter.mp hp).2
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have len : X.card ≤ H.length+j := by
    have eq : F.card + G.card = X.card := card_filter_add_card_filter_not _
    omega
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2),add_div]
  apply add_le_add
  · change ∑ n ∈ X, debit u n ≤ _
    calc ∑ n ∈ X, debit u n = ∑ _n ∈ X, 2/(u : ℚ) := by
           exact sum_congr rfl fun n hn => if_neg (mem_filter.mp hn).2
         _ = 2*(X.card : ℚ)/u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr; exact_mod_cast len
  · simp only [not_ne_iff]
    let Y := T.filter fun n => n = 1 <<< n.log2
    calc ∑ n ∈ Y, debit u n = ∑ n ∈ Y, if u < n then W n else 0 := by
           exact sum_congr rfl fun n hn => if_pos (mem_filter.mp hn).2
         _ ≤ _ := by
           rw [← sum_filter]
           apply dyad_sum (v := 1) hu _ (fun n hn => (mem_filter.mp hn).2.le)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := mult j (n-1)
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  have raw : loss j n * (M : ℚ) ≤ (↑((k+2)*M/(k*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (k+2)*M) (mul_pos kp hn))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,forceNat_eq,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,forceNat_eq,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (k+2)*M/(k*n)+1 ≤ (k+2)*M/(k*n)+1 - 2*M/u + 2*M/u by omega)

private lemma list_cost (j : ℕ) {u : ℕ} (hu : 0 < u) (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n ∧ n ≤ u) :
    (∑ n ∈ X, (loss j n - debit u n)) * (M : ℚ) ≤ ((l.map fun n => fee j u n).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X (fun n => loss j n - debit u n) h,add_mul]
      refine add_le_add ?_ key
      exact short_bound j hu (pos n h).1 (pos n h).2
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ))
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss out
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  let V := fun n => loss j n - debit u n
  have ht := credit_sum s prop hu
  have decomp : (a : ℚ) / b ≤ 1 / (M : ℚ) + (∑ n ∈ T, debit u n) + ∑ n ∈ T.filter (fun n => ¬u < n), V n := by
    refine hLoss.trans ?_
    rw [add_assoc,add_le_add_iff_left]
    have eq : (∑ n ∈ T, loss j n) = (∑ n ∈ T, debit u n) + ∑ n ∈ T, V n := by
      simp [V,sum_sub_distrib]
    rw [eq,add_le_add_iff_left,← sum_filter_add_sum_filter_not T (fun n => u < n)]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    apply sub_nonpos.mpr
    refine le_trans (le_W j n (by omega)) ?_
    unfold debit
    split
    · simp
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast big.le)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), V n) * (M : ℚ) ≤
      ((l.map fun n => fee j u n).sum : ℕ) := by
    apply list_cost j hu
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      exact ⟨by omega,le_of_not_gt (mem_filter.mp hn).2⟩
  have tf : ((2*((H.length : ℚ)+j) + 4) / u) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := (2*(H.length+j)+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  have hl := mul_le_mul_of_nonneg_right decomp (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 e.2.2.1 X →
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at check
    obtain ⟨⟨hu,_⟩,low⟩ := check
    have small : u < 64 * (max lo (b/a)+1) := by
      have pos := s.pos.1
      have high : b < (max lo (b/a)+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [mul_assoc]
      omega
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le small

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold out hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp : p ∈ P := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported j H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have retained : p+1 ∈ discard j u (a*M/b-tail j u H) (decreasing l) := by
      apply discard_mem (sorted_decreasing l) ((mem_decreasing _ _).mpr mem)
      have lb := s.threshold out hu ((decreasing l).filter (fun n => p+1 ≤ n)) (by
        intro r hr sp le
        exact List.mem_filter.mpr ⟨(mem_decreasing _ _).mpr (inside r hr sp le),
          decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩)
      exact Nat.sub_le_iff_le_add'.mpr lb
    have branch := List.all_eq_true.mp branches (p+1) retained
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,19,37,47,751,6007,43,61} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass
private def e0 : Entry := (13184,24002146510407118770366060558147,2003842872054733920354597243046459203,0,[13183,9343,8447,8191,3967,127,6007])
private def e1 : Entry := (131072,389147300424486380546076102177804368182873,25610694859509065475910047846716466497725365849,1,[131071,52321,9343,8191,7933,11,6007])
private def e2 : Entry := (4194272,7854673124763527728177557540616405918039002569136821166723611523807591,238645998109767168349779893898879931502282944777958685382356875612221297654119,0,[4194271,2306671,1048573,1015423,16381,9343,127,103,11])
private def e3 : Entry := (210944,436185727351501527599286191990013404675035,64654165929747286755730846645495562957016300507,1,[210943,131071,16381,9343,7933,127,11,6007])
private def e4 : Entry := (144168,201082451990507182832158856950773678811299,44187278741621561700143872839303313334996510883,0,[144167,131071,16381,9343,7933,127,103,11])
private def e5 : Entry := (720764,3624987741590445029133813479801856458823685265,56079864290003005294840635661272522763467905208538257,1,[720763,524287,63463,9343,127,103,6007])
private def e6 : Entry := (524288,112979054357573214047170868020582488512611,77806247393391455020361250038185260291479869539,1,[524287,63463,16381,9343,127,103,11,6007])
private def e7 : Entry := (131072,3520775059317634251334721083012455461,306500646761197511914265212144966000090149,1,[131071,16381,9343,7933,127,103,11,6007])
private def e8 : Entry := (1048574,535583094801341694522108477684595135861281144101,1084708055784790154769549176453027839727529726363974949,1,[1048573,1048447,13183,9343,7933,127,11,6007])
private def e9 : Entry := (1048448,485947143991152369761469687219249429035821136951,1050415667892611170921395013414862759292531294753618999,1,[1048447,1015423,524287,13183,9343,127,11,6007])
private def e10 : Entry := (896928,1138333840084024123185691362646521162968361,884962384089002953143919459764818803784740187433,0,[896927,524287,13183,8191,7933,127,11,6007])
private def e11 : Entry := (1015424,1419073566833917711481531684002686955085641,1001877699008734987005919243809999703649808998217,1,[1015423,524287,13183,9343,8191,127,11,6007])
private def e12 : Entry := (786432,876547646060966450923866725961984171291081,775940352650214210792991764839620411336972808649,0,[786431,524287,13183,9343,8191,7933,127,11,6007])
private def e13 : Entry := (524288,2369191590854489504251960583953600055,986660435117911438884011139997813427162679,1,[524287,13183,9343,8191,7933,127,11,6007])
private def e14 : Entry := (16382,44702203814422101411306917553115,2338432199046299424848099214509433819,1,[16381,9343,7933,127,103,11,6007])
private def e15 : Entry := (13184,8108330940787169169282090381769,1881909021428933845172608018123305417,1,[13183,9343,8191,7933,127,11,6007])
private def e16 : Entry := (26162,156612171514281275059525432167175,3734553736600344255750633267247500039,1,[26161,9343,8191,7933,11,6007])
private def e17 : Entry := (52322,2026653175509691032086526426239371815,176657017594656413348809127280827360512551,0,[52321,8447,8191,7933,73,6007])
private def e18 : Entry := (16382,16415560052128279755452079022683,2114174974349148158160322601408668251,0,[16381,8447,7933,127,103,73,6007])
private def e19 : Entry := (9888,12998460881569541093988428247,151064548634628871927928219167191,0,[9887,8191,7933,127,73,11,6007])
private def e20 : Entry := (9344,11442736983625682377118457527,142752713451333827290647653654199,1,[9343,8191,7933,127,103,11,6007])
private def e21 : Entry := (8448,8880368210541679784626741047,129062631972965518476303192809271,0,[8447,8191,7933,127,103,73,6007])
private def e22 : Entry := (4194272,16605227152186615836776479320511989329569322080450017114621,72932786167546223656272030144684456348676492136020353838970190333,0,[4194271,2031103,524287,26161,24571,16381,73,11,6007])
private def e23 : Entry := (1048574,42780620904221578129382373016815086746910085866217,8977037517247458392188851967462419977778528720947245212393,0,[1048573,131071,26161,24571,16381,3967,73,11,6007])
private def e24 : Entry := (524288,82281550941963812641215401638425829095354404583,25227426528597637650973137037112382763187378293575399,0,[524287,131071,126943,18541,13183,8191,6143,11,6007])
private def e25 : Entry := (24572,129962055934031338575962424934095,3832464743452639212474218710035267279,0,[24571,13183,8191,3967,127,73,11,6007])
private def e26 : Entry := (524288,1182186510895443965922841723047206961,1424030707083897797565604778518579596714033,0,[524287,24571,9343,8191,3967,127,103,11,6007])
private def e27 : Entry := (24572,7435445239521690988024487256015,2716128202842904358806540651434385359,0,[24571,9343,8191,3967,127,103,11,6007])
private def e28 : Entry := (16382,17329322803889198673619480887,193812371034112735350385895698743,0,[16381,6143,3967,127,103,73,11,6007])
private def e29 : Entry := (1048574,74311141810043592058176549643216839215567203329007549406657122929,141074810994389955788550577831648177681507529926194305935320737740231281,0,[1048573,1015423,524221,149503,131071,6143,127,103,11,6007])
private def e30 : Entry := (524222,1105025537083261618305942535931054717923710508293,252717153284293073621818518351866293082058774872104197,0,[524221,149503,131071,7933,6143,127,103,11,6007])
private def e31 : Entry := (2096894,37242901826865790599090298928787262091473303470337711098792671280693999,476143307745914287470776278799853372948111532593592328132142374222222639563503,0,[2096893,1048573,1015423,210943,149503,131071,6143,127,11,6007])
private def e32 : Entry := (290048,3546249808541431623814118129227999029826761,533461936070324144437370642286994161929080870089,0,[290047,149503,131071,8191,7933,6143,127,6007])
private def e33 : Entry := (210944,2077483723651420917746934506653487504077257,387971815535007726334188167420953878163904836041,0,[210943,149503,131071,8191,7933,6143,127,11,6007])
private def e34 : Entry := (4194272,347531516290248513522163601611501153772383024347263985,2037363104463892799306138010588752111483700845179251166983153,0,[4194271,1015423,524287,74167,8191,6143,103,11,6007])
private def e35 : Entry := (1048574,220774113383584925851745796756230258684178235149,501607040906522779130068254388289968320692622562983693,0,[1048573,131071,74167,8191,7933,6143,103,11,6007])
private def e36 : Entry := (524288,666758124705961459065465202113197541064785,478371120471843905126365312084413739740287631441,0,[524287,131071,74167,8191,7933,6143,103,11,6007])
private def e37 : Entry := (25161728,373152858676272371026371820835786548808888399613251038240887,11321579084116399985567400682785569292355560119665431123320627814519,0,[25161727,1048573,524221,63463,127,103,73,11,6007])
private def e38 : Entry := (524288,440428476526898701053062123268776736339690366333,429109261241128768235916011333359947279068311493649789,0,[524287,524221,63463,6143,127,103,73,11,6007])
private def e39 : Entry := (16777184,5705671791269775528221044199126059635132436287,7833163202773395678788702063974781702105217968215527231,0,[16777183,149503,63463,8191,6143,127,103,11,6007])
private def e40 : Entry := (25161728,690650785763894828273759329406721800420569873119,20596464463038618886345543920092767393107576752387095263,0,[25161727,1048447,131071,63463,127,103,73,11,6007])
private def e41 : Entry := (38273024,1477073389787060075250956280375103741592487168735,31328889233738197323472168202175496482020344888026827487,0,[38273023,1048447,131071,63463,6143,127,103,11,6007])
private def e42 : Entry := (1048448,59980539225349290182846680524059707077921,818563227517674716300099111642566004833753134369,0,[1048447,131071,63463,6143,127,103,73,11,6007])
private def e43 : Entry := (131072,801870302828992390557702147555187551,780738776035102123712595020675881570392927,0,[131071,63463,8191,6143,127,103,73,11,6007])
private def e44 : Entry := (210944,4920318989679873595696515314114892639,1256505097490463544813924754113667295613791,0,[210943,63463,8191,6143,127,73,11,6007])
private def e45 : Entry := (149504,1752281538256118822512812878299734879,890531004063262451659055728392293660828511,0,[149503,63463,8191,6143,127,103,11,6007])
private def e46 : Entry := (63464,51563109560933508678120156832929,5956609593541684458900863048850482337,0,[63463,8191,6143,127,103,73,11,6007])
private def e47 : Entry := (131072,206481428654672759711844948390345,12302267085311159631794825657089667529,0,[131071,8191,7933,6143,127,103,73,11,6007])
private def e48 : Entry := (8192,2291419936897101689648041527,93859565314304152953703150636599,0,[8191,7933,6143,127,103,73,11,6007])
private def e49 : Entry := (8192,1780054790126905419504195,11831534767969765908698241603,0,[8191,6143,3967,127,103,73,11,6007])
private def e50 : Entry := (4944,270813182154163284909,1162289336834710408457133,0,[4943,3967,127,73,11,6007])
private def e51 : Entry := (7934,576799300100449621559,1865353289320201834976823,1,[7933,127,103,73,11,6007])
private def e52 : Entry := (1048448,347387526242974054413633659976269681438912259,247213944778291538498921084434889065184337115377411,0,[1048447,524287,253951,131071,13183,2111,127,73,6007])
private def e53 : Entry := (253952,1918727168626167422942262774181251,449735731940543065083255648461911207299,0,[253951,131071,13183,8191,2111,127,73,6007])
private def e54 : Entry := (13184,213931793852805943741827,13511415635455678401422380419,0,[13183,8191,2111,127,73,31,6007])
private def e55 : Entry := (1488,1330173631996755,88139871106016420691,0,[1487,127,103,73,11,6007])
private def e56 : Entry := (2112,26744667218528259,125126609216409323523,0,[2111,127,103,73,31,6007])
private def e57 : Entry := (3968,102336494296416835,235138445647321547331,1,[3967,127,103,73,11,6007])
private def e58 : Entry := (128,5925003672763,575472026860731,1,[127,73,31,13,11,6007])
private def e59 : Entry := (4,19807759,154025487,1,[7,11,37,6007])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 [e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 [e3,e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 [e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 [e8,e10,e11,e12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, b10, b11, b12, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e6,e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, b7, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 [e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 [e1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 [e14,e15,e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, b15, b16, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 [e17,e18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b17, b18, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 [e26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 [e22,e23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, b23, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 [e29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 [e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 [e34,e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b34, b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 [e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 [e40,e41]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, b41, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 [e42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b42, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 [e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b39, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 [e38,e43,e44,e45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b38, b43, b44, b45, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 [e30,e32,e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b30, b32, b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 [e36,e46,e47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b36, b46, b47, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 [e27,e24,e25,e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b27, b24, b25, b28, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 [e19,e20,e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b19, b20, b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e52]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b52, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 [e53]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 [e54]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b54, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e48,e49,e0,e50,e51]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b48, b49, b0, b50, b51, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e59 := by
  apply exclude e59 [e55,e56,e57,e58]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b55, b56, b57, b58, by simp⟩

private def baseSet : Finset ℕ := {19,37,47,751,6007}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 7 (insert 11 baseSet))
    (odd : Odd a)
    (balance : (2^a + 1)*134217728*(∏ p ∈ X, (p+1)) = 2^a*154025487*(∏ p ∈ X, p)) :
    State 1 [7,11,37,6007] 4 19807759 154025487 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [7,11,37,6007] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*51341829 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*51341829*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*51341829*(∏ q ∈ X,q)) = 2^a*154025487*(∏ q ∈ X,q) by ring, ← balance]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left d3 _) dvd_rfl
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero nz (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul nz (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have value : Nat.factorization (2^a*51341829) c = if c = 3 then 1 else if c ∈ [7,11,37,6007] then 1 else 0 := by
      rw [show (51341829:ℕ) = 7*37*11*6007*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 7).factorization,(by norm_num : Nat.Prime 37).factorization,
        (by norm_num : Nat.Prime 11).factorization,(by norm_num : Nat.Prime 6007).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [7,11,37,6007] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*134217728*(∏ p ∈ X, A p) = 2^a*154025487 := by
    have h : ((2:ℚ)^a + 1)*134217728*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*154025487*(∏ p ∈ X,(p:ℚ)) := by
      have z := congrArg (Nat.cast : ℕ → ℚ) balance
      push_cast at z
      exact z
    have pp : (∏ p ∈ X, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast (prime p hp).1.ne_zero)
    apply mul_right_cancel₀ pp
    rw [mul_assoc,← prod_mul_distrib]
    refine Eq.trans ?_ h
    congr 1
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 1 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [7,11,37,6007] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    obtain ⟨pp,gt,_⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := supply c (by omega)
      by_contra h
      rw [if_neg h] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt,_⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
        rcases h with rfl|rfl|rfl|rfl <;> norm_num
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro p hp
    rcases hp with mem | mem
    · have := (prime p mem).2.1
      omega
    · simp at mem
      omega
  · decide
  · have hp : 0 < ∏ p ∈ X, A p := prod_pos (fun p _ => by unfold A; positivity)
    have eq : (2:ℚ)^a * (134217728 * ∏ p ∈ X, A p) < 2^a*154025487 := by
      rw [← cross]
      linarith
    have le := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp eq
    norm_num
    linarith
  · have big : (M:ℚ) ≤ (2:ℚ)^a := by
      calc
        _ ≤ (2:ℚ)^150 := by norm_num [M]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ∏ p ∈ X, A p := prod_nonneg (fun p _ => by unfold A; positivity)
    have mp : (0:ℚ) < M := by norm_num [M]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp
    have aux := mul_nonneg (sub_nonneg.mpr big) hp
    norm_num [M] at aux
    unfold M
    push_cast
    linarith only [aux,cross]

private lemma force_prime {R : Finset ℕ} {e p q : ℕ}
    (prime : ∀ x ∈ R, Nat.Prime x)
    (balance : (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x))
    (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬ q ∣ 10395) (div : q ∣ p+1) : q ∈ R := by
  have d : q ∣ 2^e*10395*(∏ x ∈ R, x) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hp)) _
  rcases pr.dvd_mul.mp d with left | right
  · rcases pr.dvd_mul.mp left with pow | bad
    · exact (high (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two |>.mp (pr.dvd_of_dvd_pow pow))).elim
    · exact (miss bad).elim
  · have nz : ∀ r ∈ R, r ≠ 0 := fun r hr => (prime r hr).ne_zero
    have pos := pr.factorization_pos_of_dvd (prod_ne_zero_iff.mpr nz) right
    rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply] at pos
    by_contra out
    have zero : (∑ x ∈ R, x.factorization q) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(prime x hx).factorization]
      simp [show x ≠ q from fun e => out (e ▸ hx)]
    exact (ne_of_gt pos) zero

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h43 h61 h6007
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h751 := f 6007 751 h6007 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := f 37 19 h37 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h19,h37,h47,h751,h6007]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*134217728*(∏ p ∈ X, (p+1)) =
      2^(e+13)*154025487*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 7 (insert 11 baseSet) := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 7 by omega,show p ≠ 11 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₃ : p ≠ 43 := fun e => h43 (e ▸ mem)
  have absent : p ≠ 61 := fun e => h61 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto

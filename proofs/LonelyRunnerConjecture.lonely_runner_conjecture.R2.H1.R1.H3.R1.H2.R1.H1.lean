import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H2_R1
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1
-- Credit: @Pampasgras

/-
Nine runners, primes 17, 19 (lifts mod 27p) and 23, 29, 41 (lifts mod 18p).

1. `cover` lists every multiset of 8 residues that has no common good time mod `p`. Scaling by units mod `p` leaves
   one representative per orbit (`nonc`, `all_win`: induction on the numeric key of the multiset).
2. For a representative, the residues of the speeds mod 27 (18) are found digit by digit: a number with 3^8 bits
   holds the digit vectors that are still without a good time, and each time removes the vectors for which it is good
   (`tloop`, `level`). `walk` lists the vectors that are left and refines them. After three levels nothing is left.
   One speed that is not a multiple of 3 is scaled to residue 1, and the divisor counts cut the start masks.
3. All checks are done by the kernel (`decide +kernel`), split by the key modulo a small number.
-/

namespace LR9H1

/-- mask of all `v < 3^8` whose `i`-th base-3 digit is `e` -/
def pat (i e : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pow 3 i)) 1) (Nat.pow 2 (Nat.mul e (Nat.pow 3 i))))
    (Nat.div (Nat.sub (Nat.pow 2 6561) 1) (Nat.sub (Nat.pow 2 (Nat.pow 3 (Nat.succ i))) 1))

/-- `1` if the residue of `x` mod `N` lies outside the window `[N/9, 8N/9]`, else `0` -/
def bn (N x : Nat) : Nat :=
  Nat.sub 1 (Nat.sub 1 (Nat.add (Nat.sub N (Nat.mul 9 (Nat.mod x N))) (Nat.sub (Nat.mul 9 (Nat.mod x N)) (Nat.mul 8 N))))

/-- speeds are coded `z = a + 64 * c`, times `t = u + 64 * q`; bit `e` says that digit `e` makes the speed bad at `t` -/
def dg (p m r t z : Nat) : Nat :=
  (fun N b d => Nat.add (bn N b) (Nat.add (Nat.mul 2 (bn N (Nat.add b d))) (Nat.mul 4 (bn N (Nat.add b (Nat.mul 2 d))))))
    (Nat.mul p (Nat.mul m r))
    (Nat.add (Nat.mul (Nat.mul m r) (Nat.mul (Nat.mod t 64) (Nat.mod z 64))) (Nat.mul p (Nat.mul (Nat.div t 64) (Nat.div z 64))))
    (Nat.mul p (Nat.mul (Nat.div t 64) m))

/-- vectors whose `i`-th digit is one of the bits of `w` -/
def pm (i w : Nat) : Nat :=
  Nat.lor (bif Nat.beq (Nat.mod w 2) 1 then pat i 0 else 0)
  (Nat.lor (bif Nat.beq (Nat.mod (Nat.div w 2) 2) 1 then pat i 1 else 0) (bif Nat.beq (Nat.mod (Nat.div w 4) 2) 1 then pat i 2 else 0))

/-- union over the speeds `z` (at position `i`) of the vectors whose `i`-th digit is a bit of `f z` -/
def orK (f : Nat → Nat) (zs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun z _ ih i => Nat.lor (Nat.rec (motive := fun _ => Nat) 0 (fun n _ => pm i (Nat.succ n)) (f z)) (ih (Nat.succ i))) zs

def tloop (p m r : Nat) (zs ts : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun S => S)
    (fun t _ ih S => bif Nat.beq S 0 then 0 else ih (Nat.land S (orK (dg p m r t) zs 0))) ts

def rev (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun a => a) (fun z _ ih a => ih (z :: a)) l

def walk (m : Nat) (k : List Nat → Bool) (zs : List Nat) : Nat → Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun _ S acc => bif Nat.beq S 0 then true else k (rev acc []))
    (fun z _ ih i S acc => bif Nat.beq S 0 then true else
      and (ih (Nat.succ i) (Nat.land S (pat i 0)) (z :: acc))
     (and (ih (Nat.succ i) (Nat.land S (pat i 1)) (Nat.add z (Nat.mul 64 m) :: acc))
          (ih (Nat.succ i) (Nat.land S (pat i 2)) (Nat.add z (Nat.mul 128 m) :: acc))))
    zs

/-- bits `e` with `(c + m e) % g = j` -/
def dv (g j m z : Nat) : Nat :=
  (fun f => Nat.add (f 0) (Nat.add (Nat.mul 2 (f 1)) (Nat.mul 4 (f 2))))
    (fun e => bif Nat.beq (Nat.mod (Nat.add (Nat.div z 64) (Nat.mul e m)) g) j then 1 else 0)

/-- digits allowed for the normalised speed (the first one with `3 ∤ c`): its new residue is `1` mod `g` -/
def ini (g m : Nat) (zs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun z _ ih i => bif Nat.beq (Nat.mod (Nat.div z 64) 3) 0 then ih (Nat.succ i) else pm i (dv g 1 m z)) zs

def cnt (d : Nat) (zs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun z _ ih => bif Nat.beq (Nat.mod (Nat.div z 64) d) 0 then Nat.succ ih else ih) zs

def rng (lo hi n : Nat) : Bool := and (Nat.ble lo n) (Nat.ble n hi)

def fold (p x : Nat) : Nat := Nat.sub (Nat.mod x p) (Nat.sub (Nat.mod x p) (Nat.sub p (Nat.mod x p)))
def pw (p u x : Nat) : Nat := Nat.pow 16 (fold p (Nat.mul u x))
def key (p u : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (pw p u x) ih) l
def inv (p x : Nat) : Nat := Nat.mod (Nat.pow x (Nat.sub p 2)) p
def nonc (p : Nat) (l0 l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => or (Nat.ble (Nat.succ (key p (inv p x) l0)) (key p 1 l0)) ih) l

/-- times `1..h` at which residue `x` is good -/
def GX (p h x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun t ih => Nat.lor (bif Nat.beq (bn p (Nat.mul (Nat.succ t) x)) 0 then Nat.pow 2 (Nat.succ t) else 0) ih) h
/-- residues `1..h` that are bad at time `t` -/
def KT (p h t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun x ih => Nat.lor (bif Nat.beq (bn p (Nat.mul t (Nat.succ x))) 0 then 0 else Nat.pow 2 (Nat.succ x)) ih) h

/-- killers of the largest uncovered time, or everything if all times are covered -/
def cand (p h U R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) R (fun t ih => bif Nat.testBit U (Nat.succ t) then Nat.land R (KT p h (Nat.succ t)) else ih) h

def cover (p h : Nat) (leaf : List Nat → Bool) (r : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun U _ acc => bif Nat.beq U 0 then leaf acc else true)
    (fun _ ih U R acc =>
      (fun C => Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
        (fun x jh R => bif Nat.testBit C (Nat.succ x) then
            and (ih (Nat.land U (GX p h (Nat.succ x))) R (Nat.succ x :: acc)) (jh (Nat.xor R (Nat.pow 2 (Nat.succ x))))
          else jh R) h R) (cand p h U R)) r

def sel (p J j : Nat) (lift : List Nat → Bool) (l : List Nat) : Bool :=
  bif Nat.beq (Nat.mod (key p 1 l) J) j then or (nonc p l l) (lift l) else true

def INIT : ℕ := 223608910245612177195033894885452185064642188495647795011443323557196483040877374800191499587534466099946078760846358714203032933565131898498239992136647586304250149395600460231687287680035060254873746201534152452566591053077506120281562480414636346572428387101888029040371790309395264158306289436323291105214281685621789861668614098600259996450631075156181196850622949739455201064301522732773308423356120625560442904936334703503266709003082432721101799663050100643316016683323730576566680394803290900505414015672306751740786300446437616199745227320882032846734173408593893406224678160656586691253784734246881845815533127696340654064257984122329944982503752846835042216487750353818118488760285769819900036578450433461018132750648059313515347320789301973849544991188379094464893242442737964957810472259209342735710849933423701042320625876954251452327074225773476386712344279713562207851608554263844627340387704250515885729707525614969106301380093095039087700980208648501768588641207752028640567237589559591058052989271250000437784867801055549914205335665476480376517165632361327559007674819638322293854802981373921982537335714639728491085827540387057663615207039897267265608709098047745057431688938249459166410119442130074114578203408990270419789111280471172569491985179195256320853194708414635526886604189389474238345663377856838470527407947174269061042859115020357862785509220040470862131749694205895436949313273398733917746348363685683698661261421076300819254274112261792884896685776280050456123396484822249180614091139792723611918423193561671794043870187731281686385217001792067644692174660199662339572938629541195636518571789097761714215747398278730024460105128597735118677274694537651175422219581497145700866367915864321323216482980750491179367451066625589564580206819672281996980285313392593239762272247559096776944005965694481133780943719338221212128511372872228174147771270134521152435876173888248275277507384630985826912257678565150970484877994427210395639726809088
def full2 : ℕ := 4040889426609794578597725497944437973853709184376588715401878372542401705136288577909043134451077309202306767090998974385410917479974365432184274655467685728676168025156578076213618205686225447896071143561290354641206737516664749988501448510145536295110692015903085112951546018718573480369501220298194805874806906973258268683239864748246368753197391833533922260098194378435367617465210466098006901195772713677146862957918307492919914772078363805246805802198200655072831898594808323973282473525788040808517929939718913475723814567358891939380034076467339344957847077606910322385964772560164678734081795005372936970552958083789559512156918243045821128096849236778906385518647108219168479365282249855341756384613598285723440214118211663739880172262859447295449079358620309395045800784145650472740948347237894107140180502577266363644256287125839857721193082286947698560332553979994590638041109990044127734833606664604894806255314058097361768784447187230163154304317311863753680000379823076891


def lift27 (p : Nat) (T0 T1 T2 : List Nat) (zs : List Nat) : Bool :=
  walk 1 (fun zs => walk 3 (fun zs => bif rng 1 4 (cnt 9 zs) then
      walk 9 (fun _ => false) zs 0 (tloop p 9 3 zs T2 (ini 27 9 zs 0)) []
    else true) zs 0 (tloop p 3 3 zs T1 (Nat.land (ini 9 3 zs 0) (orK (dv 9 0 3) zs 0))) [])
    zs 0 (tloop p 1 3 zs T0 INIT) []

def lift18 (p : Nat) (T0 T1 T2 : List Nat) (zs : List Nat) : Bool :=
  walk 1 (fun zs => walk 3 (fun zs => bif and (rng 1 6 (cnt 2 zs)) (Nat.ble 1 (cnt 6 zs)) then
      walk 6 (fun zs => not (rng 1 4 (cnt 9 zs))) zs 0 (tloop p 6 3 zs T2 (Nat.land (ini 9 6 zs 0) (orK (dv 9 0 6) zs 0))) []
    else true) zs 0 (tloop p 3 2 zs T1 (Nat.land full2 (orK (dv 2 1 3) zs 0))) [])
    zs 0 (tloop p 1 3 zs T0 INIT) []

theorem bn_zero (N x : ℕ) : bn N x = 0 ↔ N ≤ 9 * (x % N) ∧ 9 * (x % N) ≤ 8 * N := by
  have e : bn N x = 1 - (1 - ((N - 9 * (x % N)) + (9 * (x % N) - 8 * N))) := rfl
  rw [e]; omega

theorem bn_le (N x : ℕ) : bn N x ≤ 1 := by
  have e : bn N x = 1 - (1 - ((N - 9 * (x % N)) + (9 * (x % N) - 8 * N))) := rfl
  rw [e]; omega

theorem bn_congr {N x y : ℕ} (h : x ≡ y [MOD N]) : bn N x = bn N y := by
  have e : ∀ x, bn N x = 1 - (1 - ((N - 9 * (x % N)) + (9 * (x % N) - 8 * N))) := fun _ => rfl
  rw [e, e, show x % N = y % N from h]

theorem bn_scale {k : ℕ} (hk : 0 < k) (N x : ℕ) : bn (k * N) (k * x) = 0 ↔ bn N x = 0 := by
  rw [bn_zero, bn_zero, Nat.mul_mod_mul_left]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.le_of_mul_le_mul_left (by linarith) hk, Nat.le_of_mul_le_mul_left (by linarith) hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- opposite residues are good at the same times -/
theorem bn_neg {N x y : ℕ} (hN : 0 < N) (h : (x + y) % N = 0) : bn N x = 0 ↔ bn N y = 0 := by
  rw [bn_zero, bn_zero]
  have hx := Nat.mod_lt x hN
  have hy := Nat.mod_lt y hN
  rw [Nat.add_mod] at h
  have : x % N + y % N = 0 ∨ x % N + y % N = N := by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have : c < 2 := by
      by_contra hcc
      have : N * 2 ≤ N * c := Nat.mul_le_mul_left N (by omega)
      omega
    interval_cases c <;> omega
  omega

/-! ### digit vectors -/

/-- number with the given base-3 digits, lowest first -/
def enc : List ℕ → ℕ
  | [] => 0
  | e :: es => e + 3 * enc es

/-- the digits of `V` from position `i` on are `es` -/
def Dig (V : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, e :: es => V / 3 ^ i % 3 = e ∧ Dig V (i + 1) es

theorem dig_enc (V : ℕ) : ∀ (es : List ℕ) (i : ℕ), (∀ e ∈ es, e < 3) → V / 3 ^ i = enc es → Dig V i es
  | [], _, _, _ => trivial
  | e :: es, i, h, hV => by
    have he := h e (by simp)
    have hV' : V / 3 ^ i = e + 3 * enc es := hV
    refine ⟨by omega, dig_enc V es (i + 1) (fun x hx => h x (by simp [hx])) ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem enc_lt : ∀ (es : List ℕ), (∀ e ∈ es, e < 3) → enc es < 3 ^ es.length
  | [], _ => by simp [enc]
  | e :: es, h => by
    have he := h e (by simp)
    have := enc_lt es (fun x hx => h x (by simp [hx]))
    simp only [enc, List.length_cons, pow_succ]; omega

/-- check `f v` for all `v < n`, in two nested loops of `81` -/
def allB (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun a ih => and (Nat.rec (motive := fun _ => Bool) true
    (fun b jh => and (f (Nat.add (Nat.mul 81 a) b)) jh) 81) ih) 81

theorem rec_and {f : ℕ → Bool} : ∀ n, Nat.rec (motive := fun _ => Bool) true (fun a ih => and (f a) ih) n = true →
    ∀ a < n, f a = true
  | 0, _, a, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h, a, ha => by
    have h' : (f n && Nat.rec (motive := fun _ => Bool) true (fun a ih => and (f a) ih) n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | h1
    · exact rec_and n h'.2 a h1
    · exact h1 ▸ h'.1

theorem allB_spec {f : ℕ → Bool} (h : allB f = true) {v : ℕ} (hv : v < 6561) : f v = true := by
  have h1 := rec_and (f := fun a => Nat.rec (motive := fun _ => Bool) true
    (fun b jh => and (f (Nat.add (Nat.mul 81 a) b)) jh) 81) 81 h (v / 81) (by omega)
  have h2 := rec_and (f := fun b => f (Nat.add (Nat.mul 81 (v / 81)) b)) 81 h1 (v % 81) (Nat.mod_lt _ (by norm_num))
  have h3 : Nat.add (Nat.mul 81 (v / 81)) (v % 81) = v := Nat.div_add_mod v 81
  rwa [h3] at h2

def digs (v : ℕ) : List ℕ :=
  [v % 3, v / 3 % 3, v / 9 % 3, v / 27 % 3, v / 81 % 3, v / 243 % 3, v / 729 % 3, v / 2187 % 3]

theorem digs_enc {es : List ℕ} (h : ∀ e ∈ es, e < 3) (hl : es.length = 8) : digs (enc es) = es := by
  match es, hl with
  | [a, b, c, d, e, f, g, i], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [digs, enc, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem pat_check : ∀ i < 8, allB (fun v => Nat.testBit (pat i (Nat.mod (Nat.div v (Nat.pow 3 i)) 3)) v) = true := by
  decide +kernel

theorem pat_spec {i v : ℕ} (hi : i < 8) (hv : v < 6561) : (pat i (v / 3 ^ i % 3)).testBit v = true :=
  allB_spec (pat_check i hi) hv

theorem bif_beq {α : Type} (a b : ℕ) (x y : α) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have : Nat.beq a b = false := by
      cases h' : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [this, if_neg h]; rfl

theorem pm_spec {i v w : ℕ} (hi : i < 8) (hv : v < 6561) (h : w / 2 ^ (v / 3 ^ i % 3) % 2 = 1) :
    (pm i w).testBit v = true := by
  have e : pm i w = (if w % 2 = 1 then pat i 0 else 0) ||| ((if w / 2 % 2 = 1 then pat i 1 else 0) |||
      (if w / 4 % 2 = 1 then pat i 2 else 0)) := by
    simp only [← bif_beq]; rfl
  have hp := pat_spec hi hv
  have hd : v / 3 ^ i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [e]
  generalize v / 3 ^ i % 3 = d at h hp hd
  interval_cases d
  · simp only [pow_zero, Nat.div_one] at h; simp [h, hp]
  · simp only [pow_one] at h; simp [h, hp]
  · simp only [show 2 ^ 2 = 4 from rfl] at h; simp [h, hp]

theorem orK_cons (f : ℕ → ℕ) (z : ℕ) (zs : List ℕ) (i : ℕ) :
    orK f (z :: zs) i = pm i (f z) ||| orK f zs (i + 1) := by
  have h0 : ∀ w, Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => pm i (Nat.succ n)) w = pm i w := by
    intro w; cases w
    · change 0 = pm i 0
      have : pm i 0 = 0 ||| (0 ||| 0) := rfl
      rw [this]; rfl
    · rfl
  change Nat.lor (Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => pm i (Nat.succ n)) (f z)) (orK f zs (i + 1)) = _
  rw [h0]; rfl

/-- some speed whose digit is a bit of `f z` puts `v` in the union -/
theorem orK_spec {V : ℕ} (hV : V < 6561) (f : ℕ → ℕ) (δ : ℕ → ℕ) {R : ℕ → ℕ → Prop} :
    ∀ (zs ys : List ℕ) (i : ℕ), List.Forall₂ R zs ys → i + ys.length ≤ 8 → Dig V i (ys.map δ) →
      (∃ y ∈ ys, ∀ z, R z y → f z / 2 ^ δ y % 2 = 1) → (orK f zs i).testBit V = true
  | [], [], _, _, _, _, ⟨y, hy, _⟩ => absurd hy (by simp)
  | z :: zs, y :: ys, i, .cons hR hF, hl, hD, ⟨y', hy', h⟩ => by
    rw [orK_cons, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.length_cons] at hl
    simp only [List.map_cons, Dig] at hD
    rcases List.mem_cons.mp hy' with rfl | hm
    · left
      apply pm_spec (by omega) hV
      rw [hD.1]; exact h z hR
    · right
      exact orK_spec hV f δ zs ys (i + 1) hF (by omega) hD.2 ⟨y', hm, h⟩

/-! ### one level of the lift -/

/-- no time is good for all speeds -/
def NW (N : ℕ) (ys : List ℕ) : Prop := ∀ s, ∃ y ∈ ys, bn N (s * y) ≠ 0

/-- the code `z` records `y` mod `p` and `y` mod `m` -/
def St (p m z y : ℕ) : Prop := y % p = z % 64 ∧ y % m = z / 64

/-- next digit of `y`: from modulus `m` to `m * r` -/
def dl (m r y : ℕ) : ℕ := y / m % r

theorem dl_eq (m r y : ℕ) : y % (m * r) = y % m + m * dl m r y := Nat.mod_mul

theorem st_step {p m r z y : ℕ} (h : St p m z y) : St p (m * r) (z + 64 * (m * dl m r y)) y := by
  obtain ⟨h1, h2⟩ := h
  have := dl_eq m r y
  constructor
  · rw [h1]; omega
  · rw [this]; omega

theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ y ∈ l', ∃ x ∈ l, R x y
  | [], [], _, y, hy => absurd hy (by simp)
  | a :: l, b :: l', .cons h t, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, hR⟩ := forall₂_exists_right t y hy
      exact ⟨x, by simp [hx], hR⟩

theorem dg_eq (p m r t z : ℕ) : dg p m r t z =
    bn (p * (m * r)) (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64))) +
    (2 * bn (p * (m * r)) (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)) + p * (t / 64 * m)) +
     4 * bn (p * (m * r)) (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)) + 2 * (p * (t / 64 * m)))) := rfl

/-- if `y` is bad at the time coded by `t`, then the bit of its digit is set in `dg` -/
theorem dg_spec {p m r t z y : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (h : St p m z y)
    (hb : bn (p * (m * r)) ((m * r * (t % 64) + p * (t / 64)) * y) ≠ 0) :
    dg p m r t z / 2 ^ dl m r y % 2 = 1 := by
  obtain ⟨h1, h2⟩ := h
  have hd : dl m r y < 3 := lt_of_lt_of_le (Nat.mod_lt _ hr0) hr
  have key : (m * r * (t % 64) + p * (t / 64)) * y ≡
      m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)) + dl m r y * (p * (t / 64 * m)) [MOD p * (m * r)] := by
    have a1 : m * r * y ≡ m * r * (z % 64) [MOD m * r * p] :=
      Nat.ModEq.mul_left' _ (by rw [← h1]; exact (Nat.mod_modEq y p).symm)
    have a2 : p * y ≡ p * (z / 64 + m * dl m r y) [MOD p * (m * r)] :=
      Nat.ModEq.mul_left' _ (by rw [← h2, ← dl_eq]; exact (Nat.mod_modEq y (m * r)).symm)
    rw [mul_comm (m * r) p] at a1
    have := (a1.mul_left (t % 64)).add (a2.mul_left (t / 64))
    calc (m * r * (t % 64) + p * (t / 64)) * y = t % 64 * (m * r * y) + t / 64 * (p * y) := by ring
      _ ≡ _ [MOD p * (m * r)] := this
      _ = _ := by ring
  rw [bn_congr key] at hb
  have hle := fun x => bn_le (p * (m * r)) x
  rw [dg_eq]
  generalize dl m r y = d at hb hd
  have b0 := hle (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)))
  have b1 := hle (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)) + p * (t / 64 * m))
  have b2 := hle (m * r * (t % 64 * (z % 64)) + p * (t / 64 * (z / 64)) + 2 * (p * (t / 64 * m)))
  interval_cases d
  · simp only [zero_mul, add_zero] at hb; simp only [pow_zero, Nat.div_one]; omega
  · simp only [one_mul] at hb; simp only [pow_one]; omega
  · simp only [show 2 ^ 2 = 4 from rfl]; omega

theorem tloop_spec {V p m r : ℕ} {zs : List ℕ} : ∀ (ts : List ℕ) (S : ℕ), S.testBit V = true →
    (∀ t, (orK (dg p m r t) zs 0).testBit V = true) → (tloop p m r zs ts S).testBit V = true
  | [], S, h, _ => h
  | t :: ts, S, h, H => by
    have e : tloop p m r zs (t :: ts) S =
      (bif Nat.beq S 0 then 0 else tloop p m r zs ts (S &&& orK (dg p m r t) zs 0)) := rfl
    have hS : S ≠ 0 := by rintro rfl; simp at h
    rw [e, bif_beq, if_neg hS]
    exact tloop_spec ts _ (by rw [Nat.testBit_and, h, H t]; rfl) H

theorem rev_eq : ∀ (l a : List ℕ), rev l a = l.reverse ++ a
  | [], _ => rfl
  | z :: l, a => by
    have e : rev (z :: l) a = rev l (z :: a) := rfl
    rw [e, rev_eq l]; simp

/-- the codes after one more digit -/
def nxt (m r : ℕ) (zs ys : List ℕ) : List ℕ := List.zipWith (fun z y => z + 64 * (m * dl m r y)) zs ys

theorem nxt_st {p m r : ℕ} : ∀ {zs ys : List ℕ}, List.Forall₂ (St p m) zs ys →
    List.Forall₂ (St p (m * r)) (nxt m r zs ys) ys
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h t => .cons (st_step h) (nxt_st t)

theorem walk_spec {V m r : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (hV : V < 6561) (k : List ℕ → Bool) {R : ℕ → ℕ → Prop} :
    ∀ (zs ys : List ℕ) (i S : ℕ) (acc : List ℕ), List.Forall₂ R zs ys → i + ys.length ≤ 8 →
      Dig V i (ys.map (dl m r)) → S.testBit V = true → walk m k zs i S acc = true →
      k (acc.reverse ++ nxt m r zs ys) = true
  | [], [], i, S, acc, _, _, _, hS, h => by
    have e : walk m k [] i S acc = (bif Nat.beq S 0 then true else k (rev acc [])) := rfl
    have hS0 : S ≠ 0 := by rintro rfl; simp at hS
    rw [e, bif_beq, if_neg hS0, rev_eq] at h
    simpa [nxt] using h
  | z :: zs, y :: ys, i, S, acc, .cons _ hF, hl, hD, hS, h => by
    have e : walk m k (z :: zs) i S acc = (bif Nat.beq S 0 then true else
      (walk m k zs (i + 1) (S &&& pat i 0) (z :: acc) && (walk m k zs (i + 1) (S &&& pat i 1) ((z + 64 * m) :: acc) &&
        walk m k zs (i + 1) (S &&& pat i 2) ((z + 128 * m) :: acc)))) := rfl
    have hS0 : S ≠ 0 := by rintro rfl; simp at hS
    rw [e, bif_beq, if_neg hS0, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨w0, w1, w2⟩ := h
    simp only [List.length_cons] at hl
    simp only [List.map_cons, Dig] at hD
    have hp := pat_spec (i := i) (by omega) hV
    rw [hD.1] at hp
    have hd : dl m r y < 3 := lt_of_lt_of_le (Nat.mod_lt _ hr0) hr
    have fin : ∀ z', z' = z + 64 * (m * dl m r y) →
        walk m k zs (i + 1) (S &&& pat i (dl m r y)) (z' :: acc) = true →
        k (acc.reverse ++ nxt m r (z :: zs) (y :: ys)) = true := by
      intro z' hz hw
      have := walk_spec hr hr0 hV k zs ys (i + 1) _ _ hF (by omega) hD.2
        (by rw [Nat.testBit_and, hS, hp]; rfl) hw
      rw [List.reverse_cons, List.append_assoc] at this
      rw [hz] at this
      exact this
    generalize dl m r y = d at hd fin
    interval_cases d
    · exact fin z (by ring) w0
    · exact fin _ (by ring) w1
    · exact fin _ (by ring) w2

theorem digits_lt {m r : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (ys : List ℕ) : ∀ e ∈ ys.map (dl m r), e < 3 := by
  intro e he
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
  exact lt_of_lt_of_le (Nat.mod_lt _ hr0) hr

/-- the vector of next digits -/
def vec (m r : ℕ) (ys : List ℕ) : ℕ := enc (ys.map (dl m r))

theorem vec_lt {m r : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) {ys : List ℕ} (hl : ys.length = 8) : vec m r ys < 6561 := by
  have := enc_lt _ (digits_lt (m := m) hr hr0 ys)
  rwa [List.length_map, hl] at this

theorem vec_dig {m r : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (ys : List ℕ) : Dig (vec m r ys) 0 (ys.map (dl m r)) :=
  dig_enc _ _ 0 (digits_lt hr hr0 ys) (by simp [vec])

/-- one level: a check that succeeds on `zs` succeeds on the refined codes of every winless `ys` -/
theorem level {p m r L q : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (hq : 0 < q) (hL : L = q * (p * (m * r)))
    {zs ys ts : List ℕ} {k : List ℕ → Bool} {S : ℕ} (hF : List.Forall₂ (St p m) zs ys) (hl : ys.length = 8)
    (hNW : NW L ys) (hS : S.testBit (vec m r ys) = true)
    (h : walk m k zs 0 (tloop p m r zs ts S) [] = true) :
    ∃ zs', List.Forall₂ (St p (m * r)) zs' ys ∧ k zs' = true := by
  refine ⟨nxt m r zs ys, nxt_st hF, ?_⟩
  have hV := vec_lt (m := m) hr hr0 hl
  have hD := vec_dig (m := m) hr hr0 ys
  have := walk_spec hr hr0 hV k zs ys 0 _ [] hF (by omega) hD (tloop_spec ts S hS ?_) h
  · simpa using this
  · intro t
    obtain ⟨y, hy, hb⟩ := hNW (q * (m * r * (t % 64) + p * (t / 64)))
    refine orK_spec hV _ (dl m r) (R := St p m) zs ys 0 hF (by omega) hD ⟨y, hy, fun z hz => ?_⟩
    apply dg_spec hr hr0 hz
    rw [hL, mul_assoc, ne_eq, bn_scale hq] at hb
    exact hb

/-! ### start masks and counts -/

/-- number of entries divisible by `d` -/
def nd (d : ℕ) (l : List ℕ) : ℕ := l.countP (fun y => y % d = 0)

/-- the first entry not divisible by 3 is `1` mod `W` -/
def Fst (W : ℕ) : List ℕ → Prop
  | [] => False
  | y :: ys => if y % 3 = 0 then Fst W ys else y % W = 1

/-- the divisibility conditions of the statement; `L = 27` or `L = 18` -/
def Adm (L : ℕ) (ys : List ℕ) : Prop :=
  1 ≤ nd 3 ys ∧ nd 3 ys ≤ 5 ∧ 1 ≤ nd 9 ys ∧ nd 9 ys ≤ 4 ∧ (L = 18 → 1 ≤ nd 2 ys ∧ nd 2 ys ≤ 6 ∧ 1 ≤ nd 6 ys)

theorem cnt_spec {p m d : ℕ} (hd : d ∣ m) : ∀ {zs ys : List ℕ}, List.Forall₂ (St p m) zs ys → cnt d zs = nd d ys
  | [], [], _ => rfl
  | z :: zs, y :: ys, .cons h t => by
    have e : cnt d (z :: zs) = (bif Nat.beq (z / 64 % d) 0 then cnt d zs + 1 else cnt d zs) := rfl
    have h1 : z / 64 % d = y % d := by rw [← h.2, Nat.mod_mod_of_dvd _ hd]
    rw [e, bif_beq, h1, cnt_spec hd t, nd, nd, List.countP_cons]
    by_cases hy : y % d = 0 <;> simp [hy]

theorem rng_iff (a b n : ℕ) : rng a b n = true ↔ a ≤ n ∧ n ≤ b := by
  have e : rng a b n = (Nat.ble a n && Nat.ble n b) := rfl
  rw [e, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]

theorem dv_eq (g j m z : ℕ) : dv g j m z = (if (z / 64 + 0 * m) % g = j then 1 else 0) +
    (2 * (if (z / 64 + 1 * m) % g = j then 1 else 0) + 4 * (if (z / 64 + 2 * m) % g = j then 1 else 0)) := by
  simp only [← bif_beq]; rfl

theorem dv_spec {p m r g j z y : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (hg : g ∣ m * r) (h : St p m z y) (hy : y % g = j) :
    dv g j m z / 2 ^ dl m r y % 2 = 1 := by
  have hd : dl m r y < 3 := lt_of_lt_of_le (Nat.mod_lt _ hr0) hr
  have e : (z / 64 + dl m r y * m) % g = j := by
    rw [← hy, ← h.2, mul_comm, ← dl_eq, Nat.mod_mod_of_dvd _ hg]
  rw [dv_eq]
  generalize dl m r y = d at hd e
  interval_cases d
  · rw [if_pos e]; split_ifs <;> simp
  · rw [if_pos e]; split_ifs <;> simp
  · rw [if_pos e]; split_ifs <;> simp

theorem ini_spec {V p m r g W : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (h3 : 3 ∣ m) (hg : g ∣ m * r) (hgW : g ∣ W) (hg1 : 1 < g)
    (hV : V < 6561) : ∀ (zs ys : List ℕ) (i : ℕ), List.Forall₂ (St p m) zs ys → i + ys.length ≤ 8 →
      Dig V i (ys.map (dl m r)) → Fst W ys → (ini g m zs i).testBit V = true
  | [], [], _, _, _, _, h => absurd h (by simp [Fst])
  | z :: zs, y :: ys, i, .cons hz hF, hl, hD, h => by
    have e : ini g m (z :: zs) i = (bif Nat.beq (z / 64 % 3) 0 then ini g m zs (i + 1) else pm i (dv g 1 m z)) := rfl
    have h1 : z / 64 % 3 = y % 3 := by rw [← hz.2, Nat.mod_mod_of_dvd _ h3]
    simp only [List.length_cons] at hl
    simp only [List.map_cons, Dig] at hD
    rw [e, bif_beq, h1]
    unfold Fst at h
    split_ifs at h ⊢ with hy
    · exact ini_spec hr hr0 h3 hg hgW hg1 hV zs ys (i + 1) hF (by omega) hD.2 h
    · apply pm_spec (by omega) hV
      rw [hD.1]
      apply dv_spec hr hr0 hg hz
      rw [← Nat.mod_mod_of_dvd y hgW, h, Nat.mod_eq_of_lt hg1]

theorem orK_dv {V p m r g j : ℕ} (hr : r ≤ 3) (hr0 : 0 < r) (hg : g ∣ m * r) (hV : V < 6561) {zs ys : List ℕ}
    (hF : List.Forall₂ (St p m) zs ys) (hl : ys.length = 8) (hD : Dig V 0 (ys.map (dl m r))) (h : ∃ y ∈ ys, y % g = j) :
    (orK (dv g j m) zs 0).testBit V = true := by
  obtain ⟨y, hy, hj⟩ := h
  exact orK_spec hV _ (dl m r) zs ys 0 hF (by omega) hD ⟨y, hy, fun z hz => dv_spec hr hr0 hg hz hj⟩

theorem exists_of_nd {d : ℕ} {ys : List ℕ} (h : 1 ≤ nd d ys) : ∃ y ∈ ys, y % d = 0 := by
  obtain ⟨y, hy, h'⟩ := List.countP_pos_iff.mp h
  exact ⟨y, hy, by simpa using h'⟩

/-- the start vectors of the first level: between 1 and 5 zeros, the first nonzero digit is 1 -/
def okd (l : List ℕ) : Bool := rng 1 5 (cnt 3 (l.map (fun e => 64 * e))) && fst1 l
where fst1 : List ℕ → Bool
  | [] => false
  | e :: es => bif Nat.beq e 0 then fst1 es else Nat.beq e 1

theorem INIT_check : allB (fun v => or (not (okd (digs v))) (Nat.testBit INIT v)) = true := by decide +kernel
theorem full2_check : allB (fun v => or (not ((digs v).all (fun e => Nat.ble e 1))) (Nat.testBit full2 v)) = true := by
  decide +kernel

theorem fst1_spec {W : ℕ} (hW : 3 ∣ W) : ∀ (ys : List ℕ), Fst W ys → okd.fst1 (ys.map (dl 1 3)) = true
  | [], h => absurd h (by simp [Fst])
  | y :: ys, h => by
    have e : dl 1 3 y = y % 3 := by simp [dl]
    simp only [List.map_cons, okd.fst1, bif_beq, e]
    unfold Fst at h
    split_ifs at h ⊢ with hy
    · exact fst1_spec hW ys h
    · have : y % 3 = 1 := by rw [← Nat.mod_mod_of_dvd y hW, h]
      rw [this]; rfl

theorem init_spec {W : ℕ} (hW : 3 ∣ W) {ys : List ℕ} (hl : ys.length = 8) (h1 : 1 ≤ nd 3 ys) (h5 : nd 3 ys ≤ 5)
    (hf : Fst W ys) : INIT.testBit (vec 1 3 ys) = true := by
  have hlt := digits_lt (m := 1) (r := 3) (le_refl _) (by norm_num) ys
  have hc := allB_spec INIT_check (vec_lt (m := 1) (r := 3) (le_refl _) (by norm_num) hl)
  rw [vec, digs_enc hlt (by simpa using hl)] at hc
  have hok : okd (ys.map (dl 1 3)) = true := by
    rw [okd, Bool.and_eq_true, rng_iff]
    refine ⟨?_, fst1_spec hW ys hf⟩
    have : cnt 3 ((ys.map (dl 1 3)).map (fun e => 64 * e)) = nd 3 ys := by
      clear * -
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        have e : ∀ z zs, cnt 3 (z :: zs) = (bif Nat.beq (z / 64 % 3) 0 then cnt 3 zs + 1 else cnt 3 zs) := fun _ _ => rfl
        have e2 : 64 * dl 1 3 y / 64 % 3 = y % 3 := by simp [dl]
        rw [List.map_cons, List.map_cons, e, bif_beq, e2, ih, nd, nd, List.countP_cons]
        by_cases hy : y % 3 = 0 <;> simp [hy]
    rw [this]; exact ⟨h1, h5⟩
  rw [hok] at hc
  simpa [vec] using hc

theorem full2_spec {m : ℕ} {ys : List ℕ} (hl : ys.length = 8) : full2.testBit (vec m 2 ys) = true := by
  have hlt := digits_lt (m := m) (r := 2) (by norm_num) (by norm_num) ys
  have hc := allB_spec full2_check (vec_lt (m := m) (r := 2) (by norm_num) (by norm_num) hl)
  rw [vec, digs_enc hlt (by simpa using hl)] at hc
  have hok : (ys.map (dl m 2)).all (fun e => Nat.ble e 1) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
    rw [Nat.ble_eq]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
  rw [hok] at hc
  simpa [vec] using hc

/-! ### the two lifts -/

theorem lift27_sound {p : ℕ} {T0 T1 T2 zs ys : List ℕ} (hF : List.Forall₂ (St p 1) zs ys) (hl : ys.length = 8)
    (hA : Adm 27 ys) (hf : Fst 27 ys) (h : lift27 p T0 T1 T2 zs = true) : ¬ NW (p * 27) ys := by
  intro hNW
  obtain ⟨a1, a2, a3, a4, -⟩ := hA
  obtain ⟨z1, h1, k1⟩ := level (q := 9) (le_refl 3) (by norm_num) (by norm_num) (by ring) hF hl hNW
    (init_spec (by norm_num) hl a1 a2 hf) h
  obtain ⟨z2, h2, k2⟩ := level (q := 3) (m := 3) (le_refl 3) (by norm_num) (by norm_num) (by ring) h1 hl hNW
    (by
      rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Bool.and_eq_true]
      have hV := vec_lt (m := 3) (r := 3) (le_refl _) (by norm_num) hl
      have hD := vec_dig (m := 3) (r := 3) (le_refl _) (by norm_num) ys
      exact ⟨ini_spec (le_refl _) (by norm_num) (by norm_num) (by norm_num) (W := 27) (by norm_num) (by norm_num) hV
        _ _ 0 h1 (by omega) hD hf, orK_dv (le_refl _) (by norm_num) (by norm_num) hV h1 hl hD (exists_of_nd a3)⟩) k1
  have hc : rng 1 4 (cnt 9 z2) = true := by rw [rng_iff, cnt_spec (by norm_num) h2]; exact ⟨a3, a4⟩
  rw [hc, cond_true] at k2
  obtain ⟨z3, -, k3⟩ := level (q := 1) (m := 9) (le_refl 3) (by norm_num) (by norm_num) (by ring) h2 hl hNW
    (ini_spec (le_refl _) (by norm_num) (by norm_num) (by norm_num) (W := 27) (by norm_num) (by norm_num)
      (vec_lt (le_refl _) (by norm_num) hl) _ _ 0 h2 (by omega) (vec_dig (le_refl _) (by norm_num) ys) hf) k2
  exact absurd k3 (by simp)

theorem lift18_sound {p : ℕ} {T0 T1 T2 zs ys : List ℕ} (hF : List.Forall₂ (St p 1) zs ys) (hl : ys.length = 8)
    (hA : Adm 18 ys) (hf : Fst 9 ys) (h : lift18 p T0 T1 T2 zs = true) : ¬ NW (p * 18) ys := by
  intro hNW
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  obtain ⟨a5, a6, a7⟩ := a5 rfl
  obtain ⟨z1, h1, k1⟩ := level (q := 6) (le_refl 3) (by norm_num) (by norm_num) (by ring) hF hl hNW
    (init_spec (by norm_num) hl a1 a2 hf) h
  obtain ⟨z2, h2, k2⟩ := level (q := 3) (m := 3) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by ring)
    h1 hl hNW
    (by
      rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨full2_spec hl, orK_dv (by norm_num) (by norm_num) (by norm_num) (vec_lt (by norm_num) (by norm_num) hl) h1 hl
        (vec_dig (by norm_num) (by norm_num) ys) ?_⟩
      by_contra hc
      push Not at hc
      have : nd 2 ys = ys.length := by
        rw [nd, List.countP_eq_length]
        intro y hy
        have := hc y hy
        simp; omega
      omega) k1
  have hc : (rng 1 6 (cnt 2 z2) && Nat.ble 1 (cnt 6 z2)) = true := by
    rw [Bool.and_eq_true, rng_iff, Nat.ble_eq, cnt_spec (by norm_num) h2, cnt_spec (by norm_num) h2]
    exact ⟨⟨a5, a6⟩, a7⟩
  rw [show ∀ a b, and a b = (a && b) from fun _ _ => rfl, hc, cond_true] at k2
  obtain ⟨z3, h3, k3⟩ := level (q := 1) (m := 6) (le_refl 3) (by norm_num) (by norm_num) (by ring) h2 hl hNW
    (by
      rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Bool.and_eq_true]
      have hV := vec_lt (m := 6) (r := 3) (le_refl _) (by norm_num) hl
      have hD := vec_dig (m := 6) (r := 3) (le_refl _) (by norm_num) ys
      exact ⟨ini_spec (le_refl _) (by norm_num) (by norm_num) (by norm_num) (W := 9) (by norm_num) (by norm_num) hV
        _ _ 0 h2 (by omega) hD hf, orK_dv (le_refl _) (by norm_num) (by norm_num) hV h2 hl hD (exists_of_nd a3)⟩) k2
  have : rng 1 4 (cnt 9 z3) = true := by rw [rng_iff, cnt_spec (by norm_num) h3]; exact ⟨a3, a4⟩
  rw [this] at k3
  exact absurd k3 (by simp)

/-! ### symmetries -/

theorem NW_mul {N Λ : ℕ} {ys : List ℕ} (h : NW N ys) : NW N (ys.map (fun y => Λ * y)) := fun s => by
  obtain ⟨y, hy, hb⟩ := h (s * Λ)
  exact ⟨Λ * y, List.mem_map.mpr ⟨y, hy, rfl⟩, by rwa [← mul_assoc]⟩

/-- `y` and `y'` have the same divisibility by the divisors of `L` -/
def Sim (L y y' : ℕ) : Prop := ∀ d, d ∣ L → (y % d = 0 ↔ y' % d = 0)

theorem sim_mul {L Λ : ℕ} (h : Nat.Coprime Λ L) (y : ℕ) : Sim L y (Λ * y) := fun d hd => by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  exact (Nat.Coprime.dvd_mul_left (h.symm.coprime_dvd_left hd)).symm

theorem nd_congr {L d : ℕ} (hd : d ∣ L) : ∀ {ys ys' : List ℕ}, List.Forall₂ (Sim L) ys ys' → nd d ys = nd d ys'
  | [], [], _ => rfl
  | y :: ys, y' :: ys', .cons h t => by
    have := nd_congr hd t
    unfold nd at this ⊢
    rw [List.countP_cons, List.countP_cons, this]
    simp only [h d hd]

theorem adm_congr {L : ℕ} (h9 : 9 ∣ L) {ys ys' : List ℕ} (h : List.Forall₂ (Sim L) ys ys') (hA : Adm L ys) : Adm L ys' := by
  unfold Adm at hA ⊢
  rw [← nd_congr (dvd_trans (by norm_num) h9) h, ← nd_congr h9 h]
  refine ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, fun e => ?_⟩
  have := hA.2.2.2.2 e
  subst e
  rwa [← nd_congr (d := 2) (by norm_num) h, ← nd_congr (d := 6) (by norm_num) h]

theorem forall₂_map_right' {R : ℕ → ℕ → Prop} (f : ℕ → ℕ) (h : ∀ y, R y (f y)) : ∀ ys : List ℕ, List.Forall₂ R ys (ys.map f)
  | [] => .nil
  | y :: ys => .cons (h y) (forall₂_map_right' f h ys)

theorem forall₂_and {P : ℕ → Prop} {R : ℕ → ℕ → Prop} : ∀ {l ys : List ℕ}, (∀ a ∈ l, P a) → List.Forall₂ R l ys →
    List.Forall₂ (fun a y => P a ∧ R a y) l ys
  | [], [], _, _ => .nil
  | a :: _, _ :: _, h, .cons h1 t => .cons ⟨h a (by simp), h1⟩ (forall₂_and (fun b hb => h b (by simp [hb])) t)

/-- `y` is `a` or `-a` mod `p` -/
def Sg (p a y : ℕ) : Prop := y % p = a ∨ (y + a) % p = 0

theorem NW_congr {N : ℕ} {ys ys' : List ℕ} (h : List.Forall₂ (fun y y' => ∀ s, bn N (s * y') = 0 → bn N (s * y) = 0) ys ys')
    (hN : NW N ys) : NW N ys' := fun s => by
  obtain ⟨y, hy, hb⟩ := hN s
  obtain ⟨y', hy', hR⟩ := forall₂_exists_right h.flip y hy
  exact ⟨y', hy', fun h0 => hb (hR s h0)⟩

/-- signs can be removed -/
theorem unsign {p L : ℕ} (hp : 0 < p) (hL : 1 < L) : ∀ {l ys : List ℕ}, (∀ a ∈ l, a < p) → List.Forall₂ (Sg p) l ys →
    ∃ ys', List.Forall₂ (fun a y => y % p = a) l ys' ∧ List.Forall₂ (Sim L) ys ys' ∧
      List.Forall₂ (fun y y' => ∀ s, bn (p * L) (s * y') = 0 → bn (p * L) (s * y) = 0) ys ys'
  | [], [], _, _ => ⟨[], .nil, .nil, .nil⟩
  | a :: l, y :: ys, hl, .cons h t => by
    obtain ⟨ys', h1, h2, h3⟩ := unsign hp hL (fun b hb => hl b (by simp [hb])) t
    have hN : 0 < p * L := by positivity
    have ha : a < p := hl a (by simp)
    rcases h with h | h
    · exact ⟨y :: ys', .cons h h1, .cons (fun _ _ => Iff.rfl) h2, .cons (fun _ => id) h3⟩
    · have hs : (p * L - 1) * y + y = p * L * y := by
        have : p * L - 1 + 1 = p * L := by omega
        calc (p * L - 1) * y + y = (p * L - 1 + 1) * y := by ring
          _ = _ := by rw [this]
      refine ⟨(p * L - 1) * y :: ys', .cons ?_ h1, .cons (sim_mul ?_ y) h2, .cons (fun s => ?_) h3⟩
      · have : (p * L - 1) * y + y ≡ a + y [MOD p] := by
          rw [hs, add_comm a y]
          exact (Nat.modEq_zero_iff_dvd.mpr ⟨L * y, by ring⟩).trans (Nat.ModEq.symm h)
        have := Nat.ModEq.add_right_cancel' y this
        exact (show _ = a % p from this).trans (Nat.mod_eq_of_lt ha)
      · have h1 : Nat.Coprime (p * L - 1) (p * L) := by
          have := (Nat.coprime_self_add_right (m := p * L - 1) (n := 1)).mpr (Nat.coprime_one_right _)
          rwa [show p * L - 1 + 1 = p * L by omega] at this
        exact Nat.Coprime.coprime_dvd_right ⟨p, by ring⟩ h1
      · apply (bn_neg hN _).mp
        rw [← mul_add, hs]
        exact Nat.mod_eq_zero_of_dvd ⟨s * y, by ring⟩

theorem fst_scale {W : ℕ} : ∀ ys : List ℕ, (∃ y ∈ ys, y % 3 ≠ 0) → ∃ y0, y0 % 3 ≠ 0 ∧
    ∀ Λ, Nat.Coprime Λ 3 → Λ * y0 % W = 1 → Fst W (ys.map (fun y => Λ * y))
  | [], ⟨y, hy, _⟩ => absurd hy (by simp)
  | y :: ys, h => by
    by_cases hy : y % 3 = 0
    · obtain ⟨y0, h0, H⟩ := fst_scale (W := W) ys (by
        obtain ⟨x, hx, hx3⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hy hx3
        · exact ⟨x, hx, hx3⟩)
      refine ⟨y0, h0, fun Λ hc h1 => ?_⟩
      simp only [List.map_cons, Fst]
      rw [if_pos ((sim_mul hc y 3 (dvd_refl 3)).mp hy)]
      exact H Λ hc h1
    · refine ⟨y, hy, fun Λ hc h1 => ?_⟩
      simp only [List.map_cons, Fst]
      rw [if_neg (fun h => hy ((sim_mul hc y 3 (dvd_refl 3)).mpr h))]
      exact h1

/-- every speed vector over `l` (up to signs) has a good time -/
def Win (p L : ℕ) (l : List ℕ) : Prop := ∀ ys, List.Forall₂ (Sg p) l ys → Adm L ys → ¬ NW (p * L) ys

theorem inv27 : ∀ r < 27, r % 3 ≠ 0 → ∃ c < 27, Nat.Coprime c 27 ∧ c * r % 27 = 1 := by decide +kernel
theorem inv18 : ∀ r < 9, r % 3 ≠ 0 → ∃ c < 18, Nat.Coprime c 18 ∧ c * r % 9 = 1 := by decide +kernel

theorem win_of_lift {p L W : ℕ} (hLW : L = 27 ∧ W = 27 ∨ L = 18 ∧ W = 9) (hp : 0 < p) (hp64 : p ≤ 64)
    (hco : Nat.Coprime p L) {lift : List ℕ → Bool}
    (hs : ∀ zs ys, List.Forall₂ (St p 1) zs ys → ys.length = 8 → Adm L ys → Fst W ys → lift zs = true → ¬ NW (p * L) ys)
    {l : List ℕ} (hl : l.length = 8) (hlt : ∀ a ∈ l, a < p) (h : lift l = true) : Win p L l := by
  intro ys hF hA hNW
  have h9 : 9 ∣ L := by rcases hLW with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have h3 : 3 ∣ L := dvd_trans (by norm_num) h9
  have hWL : W ∣ L := by rcases hLW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have h3W : 3 ∣ W := by rcases hLW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  obtain ⟨ys1, f1, s1, n1⟩ := unsign (L := L) hp (by rcases hLW with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num) hlt hF
  have hA1 := adm_congr h9 s1 hA
  have hl1 : ys1.length = 8 := by rw [← f1.length_eq, hl]
  obtain ⟨y0, h0, H⟩ := fst_scale (W := W) ys1 (by
    by_contra hc
    push Not at hc
    have : nd 3 ys1 = ys1.length := by
      rw [nd, List.countP_eq_length]; intro y hy; simpa using hc y hy
    have := hA1.2.1
    omega)
  obtain ⟨c, hcL, hc1⟩ : ∃ c, Nat.Coprime c L ∧ c * (y0 % W) % W = 1 := by
    have h0' : y0 % W % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ h3W]
    rcases hLW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨c, _, h1, h2⟩ := inv27 _ (Nat.mod_lt y0 (by norm_num)) h0'; exact ⟨c, h1, h2⟩
    · obtain ⟨c, _, h1, h2⟩ := inv18 _ (Nat.mod_lt y0 (by norm_num)) h0'; exact ⟨c, h1, h2⟩
  obtain ⟨Λ, k1, k2⟩ := Nat.chineseRemainder hco 1 c
  have hΛ : Nat.Coprime Λ L := by rw [Nat.Coprime, k2.gcd_eq]; exact hcL
  have hF' : List.Forall₂ (St p 1) l (ys1.map (fun y => Λ * y)) := by
    rw [List.forall₂_map_right_iff]
    refine List.Forall₂.imp ?_ (forall₂_and hlt f1)
    rintro a y ⟨ha, hy⟩
    have e : Λ * y % p = a := by
      have := k1.mul_right y
      rw [one_mul] at this
      rw [← hy]; exact this
    exact ⟨by rw [e, Nat.mod_eq_of_lt (by omega)], by rw [Nat.mod_one, Nat.div_eq_of_lt (by omega)]⟩
  refine hs l _ hF' (by simpa using hl1) (adm_congr h9 (forall₂_map_right' _ (sim_mul hΛ) ys1) hA1) ?_ h (NW_mul (NW_congr n1 hNW))
  apply H Λ (Nat.Coprime.coprime_dvd_right h3 hΛ)
  have e1 : Λ * y0 ≡ c * (y0 % W) [MOD W] := (k2.of_dvd hWL).mul (Nat.mod_modEq y0 W).symm
  rw [show Λ * y0 % W = _ from e1, hc1]

theorem win_perm {p L : ℕ} {l l' : List ℕ} (h : l.Perm l') (hw : Win p L l) : Win p L l' := by
  intro ys hF hA hNW
  obtain ⟨ys', h1, h2⟩ := List.perm_comp_forall₂ h hF
  refine hw ys' h1 ?_ (fun s => ?_)
  · unfold Adm nd at hA ⊢
    simp only [h2.countP_eq]; exact hA
  · obtain ⟨y, hy, hb⟩ := hNW s
    exact ⟨y, h2.mem_iff.mpr hy, hb⟩

theorem fold_eq (p x : ℕ) : fold p x = x % p - (x % p - (p - x % p)) := rfl

theorem sg_iff {p f y : ℕ} (hp : 0 < p) (hf : f < p) : Sg p f y ↔ y % p = f ∨ y % p + f = p ∨ (y % p = 0 ∧ f = 0) := by
  have hy := Nat.mod_lt y hp
  unfold Sg
  have : (y + f) % p = 0 ↔ y % p + f = p ∨ (y % p = 0 ∧ f = 0) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hf]
    constructor
    · intro h
      by_cases h1 : y % p + f < p
      · rw [Nat.mod_eq_of_lt h1] at h; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · rintro (h | ⟨h1, h2⟩)
      · rw [h, Nat.mod_self]
      · rw [h1, h2]; simp
  rw [this]

theorem win_scale {p L u : ℕ} (h9 : 9 ∣ L) (hp : 1 < p) (hco : Nat.Coprime p L) {l : List ℕ} (hlt : ∀ a ∈ l, a < p)
    (hw : Win p L (l.map (fun x => fold p (u * x)))) : Win p L l := by
  intro ys hF hA hNW
  obtain ⟨Λ, k1, k2⟩ := Nat.chineseRemainder hco u 1
  have hΛ : Nat.Coprime Λ L := by rw [Nat.Coprime, k2.gcd_eq]; exact Nat.coprime_one_left L
  refine hw (ys.map (fun y => Λ * y)) ?_ (adm_congr h9 (forall₂_map_right' _ (sim_mul hΛ) ys) hA) (NW_mul hNW)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.Forall₂.imp ?_ (forall₂_and hlt hF)
  rintro a y ⟨ha, hy⟩
  have hp0 : 0 < p := by omega
  have hB := Nat.mod_lt (u * a) hp0
  have hC := Nat.mod_lt (Λ * y) hp0
  rw [sg_iff hp0 (by rw [fold_eq]; omega), fold_eq]
  rcases hy with hy | hy
  · have : Λ * y % p = u * a % p := by
      have := k1.mul (Nat.mod_modEq y p).symm
      rw [hy] at this; exact this
    omega
  · have : (Λ * y + u * a) % p = 0 := by
      have h1 : Λ * y + u * a ≡ u * y + u * a [MOD p] := (k1.mul_right y).add_right _
      rw [show (Λ * y + u * a) % p = _ from h1, ← mul_add, Nat.mul_mod, hy]; simp
    have h2 := (sg_iff hp0 hB (y := Λ * y)).mp (Or.inr (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this))
    omega

theorem win_time {p L t : ℕ} (hp : 0 < p) (hL : 0 < L) {l : List ℕ} (h : ∀ x ∈ l, bn p (t * x) = 0) : Win p L l := by
  intro ys hF _ hNW
  obtain ⟨y, hy, hb⟩ := hNW (L * t)
  obtain ⟨x, hx, hs⟩ := forall₂_exists_right hF y hy
  apply hb
  rw [mul_comm p L, mul_assoc, bn_scale hL]
  rcases hs with hs | hs
  · rw [bn_congr (Nat.ModEq.mul_left t (show y ≡ x [MOD p] from ?_))]
    · exact h x hx
    · rw [← hs]; exact (Nat.mod_modEq y p).symm
  · refine (bn_neg hp ?_).mpr (h x hx)
    rw [← mul_add, Nat.mul_mod, hs]; simp

/-! ### the search over residues -/

theorem testBit_bif_pow (c : Bool) (n x : ℕ) : (bif c then 2 ^ n else 0).testBit x = (c && decide (n = x)) := by
  cases c <;> simp [Nat.testBit_two_pow]

theorem GX_spec {p x t : ℕ} : ∀ h, (GX p h x).testBit t = true → bn p (t * x) = 0
  | 0, H => by
    have : GX p 0 x = 0 := rfl
    rw [this] at H; simp at H
  | h + 1, H => by
    have e : GX p (h + 1) x = (bif Nat.beq (bn p ((h + 1) * x)) 0 then 2 ^ (h + 1) else 0) ||| GX p h x := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, testBit_bif_pow, Bool.and_eq_true, decide_eq_true_eq] at H
    rcases H with ⟨h1, rfl⟩ | H
    · exact Nat.eq_of_beq_eq_true h1
    · exact GX_spec h H

theorem KT_spec {p t x : ℕ} (h1 : 1 ≤ x) (hb : bn p (t * x) ≠ 0) : ∀ h, x ≤ h → (KT p h t).testBit x = true
  | 0, h => by omega
  | h + 1, hx => by
    have e : KT p (h + 1) t = (bif Nat.beq (bn p (t * (h + 1))) 0 then 0 else 2 ^ (h + 1)) ||| KT p h t := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le hx with h2 | rfl
    · exact Or.inr (KT_spec h1 hb h (by omega))
    · left; rw [bif_beq, if_neg hb]; simp

theorem cand_spec (p h U R : ℕ) : cand p h U R = R ∨ ∃ t, U.testBit t = true ∧ cand p h U R = R &&& KT p h t := by
  have : ∀ n, (Nat.rec (motive := fun _ => ℕ) R (fun t ih => bif Nat.testBit U (Nat.succ t) then Nat.land R (KT p h (Nat.succ t)) else ih) n : ℕ) = R ∨
      ∃ t, U.testBit t = true ∧ (Nat.rec (motive := fun _ => ℕ) R (fun t ih => bif Nat.testBit U (Nat.succ t) then Nat.land R (KT p h (Nat.succ t)) else ih) n : ℕ) = R &&& KT p h t := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      by_cases hU : U.testBit (n + 1) = true
      · right; refine ⟨n + 1, hU, ?_⟩
        change (bif Nat.testBit U (n + 1) then _ else _) = _
        rw [hU]; rfl
      · change (bif Nat.testBit U (n + 1) then _ else _) = R ∨ ∃ t, _ ∧ (bif Nat.testBit U (n + 1) then _ else _) = _
        rw [Bool.not_eq_true] at hU
        rw [hU]; exact ih
  exact this h

/-- conclusion of the search: a leaf that was checked, or a good time -/
def Con (p : ℕ) (leaf : List ℕ → Bool) (l : List ℕ) : Prop :=
  (∃ l', l'.Perm l ∧ leaf l' = true) ∨ ∃ t, ∀ x ∈ l, bn p (t * x) = 0

theorem con_perm {p : ℕ} {leaf : List ℕ → Bool} {l l' : List ℕ} (h : l.Perm l') : Con p leaf l → Con p leaf l'
  | .inl ⟨m, h1, h2⟩ => .inl ⟨m, h1.trans h, h2⟩
  | .inr ⟨t, ht⟩ => .inr ⟨t, fun x hx => ht x (h.mem_iff.mpr hx)⟩

theorem cover_spec {p h : ℕ} {leaf : List ℕ → Bool} : ∀ (r U R : ℕ) (acc : List ℕ), cover p h leaf r U R acc = true →
    (∀ t, U.testBit t = true → ∀ x ∈ acc, bn p (t * x) = 0) →
    ∀ l : List ℕ, l.length = r → (∀ x ∈ l, 1 ≤ x ∧ x ≤ h ∧ R.testBit x = true) → Con p leaf (l ++ acc)
  | 0, U, R, acc, H, hU, l, hl, _ => by
    have e : cover p h leaf 0 U R acc = (bif Nat.beq U 0 then leaf acc else true) := rfl
    rw [List.length_eq_zero_iff.mp hl, List.nil_append]
    by_cases h0 : U = 0
    · rw [e, bif_beq, if_pos h0] at H; exact .inl ⟨acc, List.Perm.refl _, H⟩
    · obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero h0
      exact .inr ⟨t, hU t ht⟩
  | r + 1, U, R, acc, H, hU, l, hl, hR => by
    have ih := cover_spec (p := p) (h := h) (leaf := leaf) r
    -- the loop over the next residue
    have loop : ∀ (C n R : ℕ), Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun x jh R => bif Nat.testBit C (Nat.succ x) then
            and (cover p h leaf r (Nat.land U (GX p h (Nat.succ x))) R (Nat.succ x :: acc)) (jh (Nat.xor R (Nat.pow 2 (Nat.succ x))))
          else jh R) n R = true →
        ∀ l : List ℕ, l.length = r + 1 → (∀ x ∈ l, 1 ≤ x ∧ x ≤ h ∧ R.testBit x = true) →
          (∃ x ∈ l, C.testBit x = true ∧ x ≤ n) → Con p leaf (l ++ acc) := by
      intro C n
      induction n with
      | zero =>
        intro R _ l _ hR ⟨x, hx, _, h0⟩
        have := (hR x hx).1; omega
      | succ n jh =>
        intro R H l hl hR ⟨x, hx, hC, hn⟩
        by_cases hc : C.testBit (n + 1) = true
        · change (bif Nat.testBit C (n + 1) then _ else _) = true at H
          rw [hc, cond_true, Bool.and_eq_true] at H
          by_cases hm : n + 1 ∈ l
          · have hp := List.perm_cons_erase hm
            have := ih _ _ _ H.1 (by
              intro t ht y hy
              rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Bool.and_eq_true] at ht
              rcases List.mem_cons.mp hy with rfl | hy
              · exact GX_spec h ht.2
              · exact hU t ht.1 y hy) (l.erase (n + 1)) (by rw [List.length_erase_of_mem hm, hl]; rfl)
              (fun y hy => hR y (List.mem_of_mem_erase hy))
            refine con_perm ?_ this
            exact List.perm_middle.trans (hp.symm.append_right acc)
          · refine jh _ H.2 l hl (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1, ?_⟩) ⟨x, hx, hC, ?_⟩
            · have hne : n + 1 ≠ y := fun e => hm (e ▸ hy)
              have : (R ^^^ 2 ^ (n + 1)).testBit y = true := by
                rw [Nat.testBit_xor, (hR y hy).2.2, Nat.testBit_two_pow]; simp [hne]
              exact this
            · have hne : x ≠ n + 1 := fun e => hm (e ▸ hx)
              omega
        · rw [Bool.not_eq_true] at hc
          change (bif Nat.testBit C (n + 1) then _ else _) = true at H
          rw [hc, cond_false] at H
          have hne : x ≠ n + 1 := by rintro rfl; rw [hC] at hc; exact absurd hc (by simp)
          exact jh R H l hl hR ⟨x, hx, hC, by omega⟩
    have H' := loop (cand p h U R) h R H l hl hR
    have hne : ∃ x, x ∈ l := List.exists_mem_of_length_pos (by omega)
    rcases cand_spec p h U R with hc | ⟨t, ht, hc⟩
    · obtain ⟨x, hx⟩ := hne
      exact H' ⟨x, hx, by rw [hc]; exact (hR x hx).2.2, (hR x hx).2.1⟩
    · by_cases hg : ∀ x ∈ l, bn p (t * x) = 0
      · right; refine ⟨t, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hg x hx
        · exact hU t ht x hx
      · push Not at hg
        obtain ⟨x, hx, hb⟩ := hg
        exact H' ⟨x, hx, by rw [hc, Nat.testBit_and, (hR x hx).2.2, KT_spec (hR x hx).1 hb h (hR x hx).2.1]; rfl, (hR x hx).2.1⟩

/-! ### orbits under scaling -/

theorem key_eq (p u : ℕ) : ∀ l, key p u l = (l.map (fun x => 16 ^ fold p (u * x))).sum
  | [] => rfl
  | x :: l => by
    have e : key p u (x :: l) = 16 ^ fold p (u * x) + key p u l := rfl
    rw [e, key_eq p u l]; rfl

theorem key_perm {p u : ℕ} {l l' : List ℕ} (h : l.Perm l') : key p u l = key p u l' := by
  rw [key_eq, key_eq]; exact (h.map _).sum_eq

theorem nonc_spec {p : ℕ} {l0 : List ℕ} : ∀ l, nonc p l0 l = true → ∃ x ∈ l, key p (inv p x) l0 < key p 1 l0
  | [], h => absurd h (by simp [nonc])
  | x :: l, h => by
    have e : nonc p l0 (x :: l) = (Nat.ble (key p (inv p x) l0 + 1) (key p 1 l0) || nonc p l0 l) := rfl
    rw [e, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, hy, h'⟩ := nonc_spec l h
      exact ⟨y, by simp [hy], h'⟩

theorem all_win {p L h J R0 : ℕ} {lift : List ℕ → Bool} (hp : p.Prime) (hp2 : 2 < p) (hh : h = p / 2) (h9 : 9 ∣ L)
    (hco : Nat.Coprime p L) (hinv : ∀ x < h + 1, 1 ≤ x → inv p x * x % p = 1)
    (hlift : ∀ l : List ℕ, l.length = 8 → (∀ a ∈ l, a < p) → lift l = true → Win p L l) (hJ : 0 < J)
    (hR0 : ∀ x < h + 1, 1 ≤ x → R0.testBit x = true)
    (hchk : ∀ j < J, cover p h (sel p J j lift) 7 (GX p h 1) R0 [1] = true) :
    ∀ (n : ℕ) (l : List ℕ), key p 1 l = n → l.length = 8 → 1 ∈ l → (∀ x ∈ l, 1 ≤ x ∧ x ≤ h) → Win p L l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl h1 hr
    have hp0 : 0 < p := hp.pos
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with rfl | h
      · rw [Nat.coprime_zero_right] at hco; omega
      · exact h
    have hpm := List.perm_cons_erase h1
    have hcon := cover_spec 7 _ _ _ (hchk (key p 1 l % J) (Nat.mod_lt _ hJ)) (by
      intro t ht x hx
      rw [List.mem_singleton.mp hx]; exact GX_spec h ht) (l.erase 1) (by rw [List.length_erase_of_mem h1, hl])
      (fun x hx => by
        have := hr x (List.mem_of_mem_erase hx)
        exact ⟨this.1, this.2, hR0 x (by omega) this.1⟩)
    have hcon := con_perm (List.perm_append_comm.trans hpm.symm) hcon
    rcases hcon with ⟨l', hl', hs⟩ | ⟨t, ht⟩
    · apply win_perm hl'
      have hlen : l'.length = 8 := by rw [hl'.length_eq, hl]
      have hr' : ∀ x ∈ l', 1 ≤ x ∧ x ≤ h := fun x hx => hr x (hl'.mem_iff.mp hx)
      have hlt : ∀ x ∈ l', x < p := fun x hx => by have := hr' x hx; omega
      have e : sel p J (key p 1 l % J) lift l' =
        (bif Nat.beq (key p 1 l' % J) (key p 1 l % J) then (nonc p l' l' || lift l') else true) := rfl
      rw [e, bif_beq, if_pos (by rw [key_perm hl']), Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · obtain ⟨x0, hx0, hlt'⟩ := nonc_spec l' hs
        have hi := hinv x0 (by have := hr' x0 hx0; omega) (hr' x0 hx0).1
        generalize inv p x0 = u at hlt' hi
        apply win_scale h9 (by omega) hco hlt (u := u)
        have hfold : ∀ x ∈ l', 1 ≤ fold p (u * x) ∧ fold p (u * x) ≤ h := by
          intro x hx
          have h2 := hr' x hx
          have : u * x % p ≠ 0 := by
            intro h0
            rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h0) with h3 | h3
            · rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right h3 x0)] at hi; omega
            · have := Nat.le_of_dvd (by omega) h3; omega
          have := Nat.mod_lt (u * x) hp0
          rw [fold_eq]; omega
        have hff : ∀ x ∈ l', fold p (1 * fold p (u * x)) = fold p (u * x) := by
          intro x hx
          have := hfold x hx
          rw [one_mul, fold_eq p (fold p (u * x)), Nat.mod_eq_of_lt (by omega)]; omega
        refine ih (key p u l') (by rw [← hn, ← key_perm hl']; exact hlt') _ ?_ (by simpa using hlen) ?_ ?_
        · rw [key_eq, key_eq, List.map_map]
          congr 1
          exact List.map_congr_left (fun x hx => by simp only [Function.comp, hff x hx])
        · refine List.mem_map.mpr ⟨x0, hx0, ?_⟩
          rw [fold_eq, hi]; omega
        · intro z hz
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          exact hfold x hx
      · exact hlift l' hlen hlt hs
    · exact win_time hp0 hL ht

/-! ### back to functions on `Fin 8` -/

theorem nd_ofFn (d : ℕ) (y : Fin 8 → ℕ) :
    nd d (List.ofFn y) = (Finset.univ.filter (fun i : Fin 8 => d ∣ y i)).card := by
  rw [Finset.card_filter, Fin.sum_univ_eight]
  simp only [nd, List.ofFn_succ, List.ofFn_zero, List.countP_cons, List.countP_nil, Nat.dvd_iff_mod_eq_zero,
    decide_eq_true_eq]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.reduceSucc]
  omega

theorem finish {p L : ℕ} (hW : ∀ (n : ℕ) (l : List ℕ), key p 1 l = n → l.length = 8 → 1 ∈ l →
    (∀ x ∈ l, 1 ≤ x ∧ x ≤ p / 2) → Win p L l) (a : Fin 8 → ℕ) (h0 : a 0 = 1) (hm : Monotone a) (h7 : a 7 ≤ p / 2)
    (y : Fin 8 → ℕ) (hy : ∀ i, y i % p = a i) (hA : Adm L (List.ofFn y)) :
    ∃ s : ℕ, ∀ i : Fin 8, p * L ≤ 9 * ((s * y i) % (p * L)) ∧ 9 * ((s * y i) % (p * L)) ≤ 8 * (p * L) := by
  have hF : List.Forall₂ (Sg p) (List.ofFn a) (List.ofFn y) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i _ => Or.inl (hy i)
  have := hW _ (List.ofFn a) rfl (by simp) (List.mem_ofFn.mpr ⟨0, h0⟩) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨h0 ▸ hm (Fin.zero_le i), (hm (Fin.le_last i)).trans h7⟩) _ hF hA
  unfold NW at this
  push Not at this
  obtain ⟨s, hs⟩ := this
  exact ⟨s, fun i => (bn_zero _ _).mp (hs (y i) (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

theorem case27 {p J R0 : ℕ} {T0 T1 T2 : List ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp64 : p ≤ 64) (hco : Nat.Coprime p 27)
    (hinv : ∀ x < p / 2 + 1, 1 ≤ x → inv p x * x % p = 1) (hJ : 0 < J) (hR0 : ∀ x < p / 2 + 1, 1 ≤ x → R0.testBit x = true)
    (hchk : ∀ j < J, cover p (p / 2) (sel p J j (lift27 p T0 T1 T2)) 7 (GX p (p / 2) 1) R0 [1] = true)
    (a : Fin 8 → ℕ) (h0 : a 0 = 1) (hm : Monotone a) (h7 : a 7 ≤ p / 2) (y : Fin 8 → ℕ) (hy : ∀ i, y i % p = a i)
    (h1 : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card)
    (h2 : (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card ≤ 5)
    (h3 : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card)
    (h4 : (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card ≤ 4) :
    ∃ s : ℕ, ∀ i : Fin 8, 3 * p ≤ (s * y i) % (27 * p) ∧ (s * y i) % (27 * p) ≤ 24 * p := by
  obtain ⟨s, hs⟩ := finish (all_win hp hp2 rfl (by norm_num) hco hinv
    (fun l hl hlt h => win_of_lift (.inl ⟨rfl, rfl⟩) hp.pos hp64 hco
      (fun _ _ f1 f2 f3 f4 f5 => lift27_sound f1 f2 f3 f4 f5) hl hlt h) hJ hR0 hchk) a h0 hm h7 y hy
    (by unfold Adm; rw [nd_ofFn, nd_ofFn]; exact ⟨h1, h2, h3, h4, fun h => absurd h (by norm_num)⟩)
  refine ⟨s, fun i => ?_⟩
  have := hs i
  rw [mul_comm p 27] at this
  omega

theorem case18 {p J R0 : ℕ} {T0 T1 T2 : List ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp64 : p ≤ 64) (hco : Nat.Coprime p 18)
    (hinv : ∀ x < p / 2 + 1, 1 ≤ x → inv p x * x % p = 1) (hJ : 0 < J) (hR0 : ∀ x < p / 2 + 1, 1 ≤ x → R0.testBit x = true)
    (hchk : ∀ j < J, cover p (p / 2) (sel p J j (lift18 p T0 T1 T2)) 7 (GX p (p / 2) 1) R0 [1] = true)
    (a : Fin 8 → ℕ) (h0 : a 0 = 1) (hm : Monotone a) (h7 : a 7 ≤ p / 2) (y : Fin 8 → ℕ) (hy : ∀ i, y i % p = a i)
    (h5 : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card)
    (h6 : (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card ≤ 6)
    (h1 : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card)
    (h2 : (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card ≤ 5)
    (h3 : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card)
    (h4 : (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card ≤ 4) (h8 : ∃ i : Fin 8, 6 ∣ y i) :
    ∃ s : ℕ, ∀ i : Fin 8, 2 * p ≤ (s * y i) % (18 * p) ∧ (s * y i) % (18 * p) ≤ 16 * p := by
  obtain ⟨s, hs⟩ := finish (all_win hp hp2 rfl (by norm_num) hco hinv
    (fun l hl hlt h => win_of_lift (.inr ⟨rfl, rfl⟩) hp.pos hp64 hco
      (fun _ _ f1 f2 f3 f4 f5 => lift18_sound f1 f2 f3 f4 f5) hl hlt h) hJ hR0 hchk) a h0 hm h7 y hy
    (by
      unfold Adm; rw [nd_ofFn, nd_ofFn, nd_ofFn, nd_ofFn]
      refine ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6, ?_⟩⟩
      obtain ⟨i, hi⟩ := h8
      exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩)
  refine ⟨s, fun i => ?_⟩
  have := hs i
  rw [mul_comm p 18] at this
  omega

/-! ### kernel checks -/

def T17_0 : List ℕ :=
  [71, 68, 70, 69, 72, 66, 67, 65, 73, 78, 79, 80, 76, 77, 75, 74, 64]
def T17_1 : List ℕ :=
  [73, 259, 67, 271, 130, 131, 136, 139, 258, 270, 71, 257, 269, 262, 70, 76, 133, 268, 65, 144, 77, 66, 263, 74, 
   142, 138, 260, 79, 135, 143, 69, 265, 68, 272, 64, 128, 256, 261, 266, 72, 264, 141, 129, 134, 75, 267, 80, 132, 
   137, 78, 140]
def T17_2 : List ℕ :=
  [141, 452, 717, 518, 75, 834, 320, 709, 72, 833, 463, 648, 838, 832, 522, 521, 515, 513, 138, 257, 70, 78, 130, 266, 
   327, 137, 69, 711, 323, 64, 128, 256, 448, 512, 640, 704, 133, 261, 325, 453, 517, 645, 837, 74, 330, 458, 650, 714, 
   842, 79, 143, 271, 335, 527, 655, 719, 847, 67, 131, 259, 451, 643, 707, 835, 136, 264, 328, 456, 520, 712, 840, 77, 
   269, 333, 461, 525, 653, 845, 65, 129, 321, 449, 641, 705, 134, 262, 326, 454, 646, 710, 139, 267, 331, 459, 523, 651, 
   715, 843, 80, 144, 272, 336, 464, 528, 656, 720, 848, 68, 132, 260, 324, 516, 644, 708, 836, 73, 265, 329, 457, 649, 
   713, 841, 142, 270, 334, 462, 526, 654, 718, 846, 66, 258, 322, 450, 514, 642, 706, 71, 135, 263, 455, 519, 647, 839, 
   76, 140, 268, 332, 460, 524, 652, 716, 844]
/-- all orbits with key `j` mod 1 for the prime 17 -/
def chk17 (j : ℕ) : Bool :=
  cover 17 (17 / 2) (sel 17 1 j (lift27 17 T17_0 T17_1 T17_2)) 7 (GX 17 (17 / 2) 1) 510 [1]
set_option maxHeartbeats 0 in
def c17_0 : PLift (chk17 0 = true) := ⟨by decide +kernel⟩

def T19_0 : List ℕ :=
  [71, 67, 69, 80, 68, 79, 65, 82, 76, 73, 74, 81, 72, 66, 78, 70, 75, 77, 64]
def T19_1 : List ℕ :=
  [68, 132, 74, 272, 76, 271, 135, 137, 65, 134, 131, 257, 259, 140, 260, 69, 71, 258, 73, 273, 67, 66, 269, 133, 
   263, 139, 78, 144, 143, 145, 70, 80, 75, 138, 64, 128, 256, 261, 266, 79, 129, 262, 267, 130, 268, 81, 72, 136, 
   264, 77, 141, 82, 146, 274, 265, 142, 270]
def T19_2 : List ℕ :=
  [512, 835, 519, 711, 513, 719, 330, 713, 528, 71, 707, 258, 836, 133, 720, 708, 323, 322, 327, 140, 69, 66, 705, 640, 
   649, 130, 324, 80, 644, 263, 67, 270, 847, 131, 64, 128, 256, 320, 448, 704, 832, 261, 325, 453, 517, 645, 709, 837, 
   74, 138, 266, 458, 522, 650, 714, 842, 79, 143, 271, 335, 463, 527, 655, 65, 129, 257, 321, 449, 641, 833, 70, 134, 
   262, 326, 454, 518, 646, 710, 838, 75, 139, 267, 331, 459, 523, 651, 715, 843, 144, 272, 336, 464, 656, 848, 450, 514, 
   642, 706, 834, 135, 455, 647, 839, 76, 268, 332, 460, 524, 652, 716, 844, 81, 145, 273, 337, 465, 529, 657, 721, 849, 
   259, 451, 515, 643, 72, 136, 264, 328, 456, 520, 648, 712, 840, 77, 141, 269, 333, 461, 525, 653, 717, 845, 82, 146, 
   274, 338, 466, 530, 658, 722, 850, 68, 132, 260, 452, 516, 73, 137, 265, 329, 457, 521, 841, 78, 142, 334, 462, 526, 
   654, 718, 846]
/-- all orbits with key `j` mod 19 for the prime 19 -/
def chk19 (j : ℕ) : Bool :=
  cover 19 (19 / 2) (sel 19 19 j (lift27 19 T19_0 T19_1 T19_2)) 7 (GX 19 (19 / 2) 1) 1022 [1]
set_option maxHeartbeats 0 in
def c19_0 : PLift (chk19 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_1 : PLift (chk19 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_2 : PLift (chk19 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_3 : PLift (chk19 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_4 : PLift (chk19 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_5 : PLift (chk19 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_6 : PLift (chk19 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_7 : PLift (chk19 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_8 : PLift (chk19 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_9 : PLift (chk19 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_10 : PLift (chk19 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_11 : PLift (chk19 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_12 : PLift (chk19 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_13 : PLift (chk19 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_14 : PLift (chk19 14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_15 : PLift (chk19 15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_16 : PLift (chk19 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_17 : PLift (chk19 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19_18 : PLift (chk19 18 = true) := ⟨by decide +kernel⟩

def T23_0 : List ℕ :=
  [71, 68, 83, 69, 70, 67, 65, 82, 86, 84, 75, 76, 80, 73, 74, 81, 85, 66, 78, 77, 72, 79, 64]
def T23_1 : List ℕ :=
  [68, 214, 77, 197, 86, 75, 78, 80, 65, 76, 82, 66, 199, 84, 70, 67, 196, 71, 69, 81, 83, 202, 74, 79, 
   73, 72, 201, 209, 85, 207, 212, 204, 194, 64, 192, 206, 211, 193, 198, 203, 208, 213, 195, 200, 205, 210]
def T23_2 : List ℕ :=
  [532, 132, 140, 260, 530, 320, 340, 455, 516, 515, 263, 261, 519, 270, 268, 259, 528, 133, 262, 257, 278, 136, 518, 83, 
   267, 269, 144, 331, 448, 466, 277, 134, 513, 264, 64, 128, 256, 512, 69, 325, 453, 517, 74, 330, 458, 138, 266, 522, 
   79, 335, 463, 143, 271, 527, 84, 468, 148, 276, 66, 322, 450, 130, 258, 514, 71, 327, 135, 76, 332, 460, 524, 81, 
   337, 465, 145, 273, 529, 86, 342, 470, 150, 534, 68, 324, 452, 73, 329, 457, 137, 265, 521, 78, 334, 462, 142, 526, 
   339, 467, 147, 275, 531, 65, 321, 449, 129, 70, 326, 454, 75, 459, 139, 523, 80, 336, 464, 272, 85, 341, 469, 149, 
   533, 67, 323, 451, 131, 72, 328, 456, 520, 77, 333, 461, 141, 525, 82, 338, 146, 274]
/-- all orbits with key `j` mod 7 for the prime 23 -/
def chk23 (j : ℕ) : Bool :=
  cover 23 (23 / 2) (sel 23 7 j (lift18 23 T23_0 T23_1 T23_2)) 7 (GX 23 (23 / 2) 1) 4094 [1]
set_option maxHeartbeats 0 in
def c23_0 : PLift (chk23 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_1 : PLift (chk23 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_2 : PLift (chk23 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_3 : PLift (chk23 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_4 : PLift (chk23 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_5 : PLift (chk23 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23_6 : PLift (chk23 6 = true) := ⟨by decide +kernel⟩

def T29_0 : List ℕ :=
  [73, 69, 71, 72, 80, 78, 91, 87, 88, 70, 66, 76, 68, 77, 79, 84, 75, 89, 86, 92, 90, 67, 85, 82, 
   65, 74, 81, 83, 64]
def T29_1 : List ℕ :=
  [197, 193, 69, 203, 212, 66, 78, 68, 202, 81, 82, 73, 213, 70, 92, 88, 84, 86, 77, 79, 194, 217, 204, 198, 
   199, 83, 91, 75, 89, 67, 72, 208, 65, 80, 64, 192, 74, 207, 85, 90, 218, 71, 76, 209, 214, 219, 195, 200, 
   205, 210, 87, 215, 220, 196, 201, 206, 211, 216]
def T29_2 : List ℕ :=
  [345, 457, 269, 271, 258, 268, 130, 137, 265, 141, 143, 139, 524, 135, 145, 68, 88, 538, 459, 275, 132, 515, 534, 540, 
   134, 261, 537, 533, 129, 281, 535, 266, 514, 264, 64, 320, 448, 128, 256, 512, 69, 325, 453, 133, 517, 74, 330, 458, 
   138, 522, 79, 335, 463, 527, 84, 340, 468, 148, 276, 532, 89, 473, 153, 65, 321, 449, 257, 513, 70, 326, 454, 262, 
   518, 75, 331, 267, 523, 80, 336, 464, 144, 272, 528, 85, 341, 469, 149, 277, 90, 346, 474, 154, 282, 66, 322, 450, 
   71, 327, 455, 263, 519, 76, 332, 460, 140, 81, 337, 465, 273, 529, 86, 342, 470, 150, 278, 91, 347, 475, 155, 283, 
   539, 67, 323, 451, 131, 259, 72, 328, 456, 136, 520, 77, 333, 461, 525, 82, 338, 466, 146, 274, 530, 87, 343, 471, 
   151, 279, 92, 348, 476, 156, 284, 324, 452, 260, 516, 73, 329, 521, 78, 334, 462, 142, 270, 526, 83, 339, 467, 147, 
   531, 344, 472, 152, 280, 536]
/-- all orbits with key `j` mod 7 for the prime 29 -/
def chk29 (j : ℕ) : Bool :=
  cover 29 (29 / 2) (sel 29 7 j (lift18 29 T29_0 T29_1 T29_2)) 7 (GX 29 (29 / 2) 1) 32766 [1]
set_option maxHeartbeats 0 in
def c29_0 : PLift (chk29 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_1 : PLift (chk29 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_2 : PLift (chk29 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_3 : PLift (chk29 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_4 : PLift (chk29 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_5 : PLift (chk29 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29_6 : PLift (chk29 6 = true) := ⟨by decide +kernel⟩

def T41_0 : List ℕ :=
  [77, 75, 71, 76, 73, 74, 98, 82, 97, 70, 79, 72, 65, 100, 84, 86, 69, 104, 83, 99, 96, 90, 80, 81, 
   93, 101, 67, 95, 68, 85, 94, 92, 102, 89, 64, 78, 88, 103, 87, 66, 91]
def T41_1 : List ℕ :=
  [232, 226, 200, 69, 227, 71, 222, 93, 217, 100, 89, 83, 98, 75, 90, 70, 65, 86, 103, 73, 88, 68, 76, 97, 
   207, 92, 78, 99, 67, 85, 74, 72, 104, 87, 64, 192, 197, 202, 79, 84, 212, 94, 196, 201, 206, 211, 216, 221, 
   231, 195, 77, 205, 82, 210, 215, 220, 225, 102, 230, 66, 194, 199, 204, 81, 209, 214, 91, 219, 96, 224, 101, 229, 
   193, 198, 203, 80, 208, 213, 218, 95, 223, 228]
def T41_2 : List ℕ :=
  [136, 520, 77, 274, 524, 462, 518, 335, 90, 134, 461, 356, 551, 328, 481, 265, 544, 137, 482, 515, 293, 348, 275, 516, 
   259, 281, 329, 325, 513, 64, 320, 448, 128, 256, 512, 69, 453, 133, 261, 517, 74, 330, 458, 138, 266, 522, 79, 463, 
   143, 271, 527, 84, 340, 468, 148, 276, 532, 89, 345, 473, 153, 537, 94, 350, 478, 158, 286, 542, 99, 355, 483, 163, 
   291, 547, 104, 360, 488, 168, 296, 552, 68, 324, 452, 132, 260, 73, 457, 521, 78, 334, 142, 270, 526, 83, 339, 467, 
   147, 531, 88, 344, 472, 152, 280, 536, 93, 349, 477, 157, 285, 541, 98, 354, 162, 290, 546, 103, 359, 487, 167, 295, 
   67, 323, 451, 131, 72, 456, 264, 333, 141, 269, 525, 82, 338, 466, 146, 530, 87, 343, 471, 151, 279, 535, 92, 476, 
   156, 284, 540, 97, 353, 161, 289, 545, 102, 358, 486, 166, 294, 550, 66, 322, 450, 130, 258, 514, 71, 327, 455, 135, 
   263, 519, 76, 332, 460, 140, 268, 81, 337, 465, 145, 273, 529, 86, 342, 470, 150, 278, 534, 91, 347, 475, 155, 283, 
   539, 96, 352, 480, 160, 288, 101, 357, 485, 165, 549, 65, 321, 449, 129, 257, 70, 326, 454, 262, 75, 331, 459, 139, 
   267, 523, 80, 336, 464, 144, 272, 528, 85, 341, 469, 149, 277, 533, 346, 474, 154, 282, 538, 95, 351, 479, 159, 287, 
   543, 100, 484, 164, 292, 548]
/-- all orbits with key `j` mod 1 for the prime 41 -/
def chk41 (j : ℕ) : Bool :=
  cover 41 (41 / 2) (sel 41 1 j (lift18 41 T41_0 T41_1 T41_2)) 7 (GX 41 (41 / 2) 1) 2097150 [1]
set_option maxHeartbeats 0 in
def c41_0 : PLift (chk41 0 = true) := ⟨by decide +kernel⟩

theorem case_17 : ∀ j < 1, chk17 j = true := by
  intro j hj
  interval_cases j
  · exact c17_0.down

theorem case_19 : ∀ j < 19, chk19 j = true := by
  intro j hj
  interval_cases j
  · exact c19_0.down
  · exact c19_1.down
  · exact c19_2.down
  · exact c19_3.down
  · exact c19_4.down
  · exact c19_5.down
  · exact c19_6.down
  · exact c19_7.down
  · exact c19_8.down
  · exact c19_9.down
  · exact c19_10.down
  · exact c19_11.down
  · exact c19_12.down
  · exact c19_13.down
  · exact c19_14.down
  · exact c19_15.down
  · exact c19_16.down
  · exact c19_17.down
  · exact c19_18.down

theorem case_23 : ∀ j < 7, chk23 j = true := by
  intro j hj
  interval_cases j
  · exact c23_0.down
  · exact c23_1.down
  · exact c23_2.down
  · exact c23_3.down
  · exact c23_4.down
  · exact c23_5.down
  · exact c23_6.down

theorem case_29 : ∀ j < 7, chk29 j = true := by
  intro j hj
  interval_cases j
  · exact c29_0.down
  · exact c29_1.down
  · exact c29_2.down
  · exact c29_3.down
  · exact c29_4.down
  · exact c29_5.down
  · exact c29_6.down

theorem case_41 : ∀ j < 1, chk41 j = true := by
  intro j hj
  interval_cases j
  · exact c41_0.down

end LR9H1

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H2_R1.H1 := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact LR9H1.case27 (p := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) LR9H1.case_17
    · exact LR9H1.case27 (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) LR9H1.case_19
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact LR9H1.case18 (p := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) LR9H1.case_23
    · exact LR9H1.case18 (p := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) LR9H1.case_29
    · exact LR9H1.case18 (p := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) LR9H1.case_41

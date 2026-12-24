import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Local totals over pairs of six-point sets with three common points

Let `N`, `N'` be six-point sets with three common points and `N` with negative total.

* `classify`: a set with negative total has one of 381 families (`tab`). This is a branch and bound
  search over the families closed under intersection (`srch`, `run_sound`).
* `pair3`: the pair total of `N`, `N'` is nonnegative, or a common point `c` is a centre of `N` and all
  sets of common points through `c` are members (`setup`).
* In the second case the nine mixed pairs give the missing amount. `mixc` gives lower bounds for one
  mixed set and `qstc`, `secondc` give lower bounds for `N'`. All of them use the same search.
* `sum20` writes the total as a sum over the ten unordered pairs, and `fin_sum` adds the bounds.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1

open Finset


/-- Popcount below 64, by table. -/
private def pcT : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032
private def pc (t : ℕ) : ℕ := Nat.land (Nat.shiftRight pcT (Nat.mul 4 t)) 15
private def bt (M t : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M t) 1) 1

/-- Adjoin all the sets `a ∩ t`. -/
private def ins (vp vn : ℕ → ℕ) (t : ℕ) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (bt M (Nat.land a t)) (ins vp vn t k as L M p q)
      (ins vp vn t k as (Nat.land a t :: L) (Nat.lor M (Nat.shiftLeft 1 (Nat.land a t)))
        (Nat.add p (vp (Nat.land a t))) (Nat.add q (vn (Nat.land a t))))

/-- Branch and bound over the families that are closed under intersection. -/
private def srch (vp vn : ℕ → ℕ) (leaf : ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, M, p, q, _ => cond (Nat.ble q p) true (leaf M)
  | t :: r, L, M, p, q, rn =>
    cond (Nat.ble (Nat.add q rn) p) true
      (cond (bt M t) (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
        (cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
          (ins vp vn t (fun L M p q => srch vp vn leaf r L M p q
              (Nat.sub rn (Nat.sub (vn t) (vp t))))
            (t :: L) L M p q) false))

/-- Start with a list of sets. -/
private def initL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (ok a) (initL vp vn ok k as (a :: L) (Nat.lor M (Nat.shiftLeft 1 a))
      (Nat.add p (vp a)) (Nat.add q (vn a))) (initL vp vn ok k as L M p q)

private def restL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → Bool
  | [], r, rn => k r rn
  | a :: as, r, rn =>
    cond (ok a) (restL vp vn ok k as (a :: r) (Nat.add rn (Nat.sub (vn a) (vp a))))
      (restL vp vn ok k as r rn)

/-- The sets below 64, small sets first. -/
private def ord : List ℕ := [0, 32, 16, 8, 4, 2, 1, 48, 40, 36, 34, 33, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27, 23, 15, 62, 61, 59, 55, 47, 31, 63]

private def run (vp vn : ℕ → ℕ) (leaf ok0 ok1 : ℕ → Bool) (p0 q0 : ℕ) : Bool :=
  initL vp vn ok0 (fun L M p q => restL vp vn ok1 (fun r rn => srch vp vn leaf r L M p q rn) ord [] 0)
    ord [] 0 p0 q0

private def tab : List ℕ := [
  18446462603027874071, 18446603331926294807, 18446462605175226647, 18374966859431739671,
  18410715272395686167, 18374966861562511127, 17361641481391112471, 17870283317111226647,
  17361641483285950967, 14757395259826700567, 16140901060200956183, 14757395261115190751,
  12297829383904755991, 13835058050987262231, 12297829384620583871, 18446744069414650135,
  18446744069431427351, 18446744069415698711, 18446744069432475927, 18446744069414912279,
  18446744069431689495, 18446744069415960855, 18446744069414781207, 18446744069431558423,
  18446744069415829783, 18446744069415043351, 18446744069414654231, 18446744069431431447,
  18446744069415702807, 18446744069414916375, 18446744069414785303, 18446744069414651159,
  18446744069431428375, 18446744069415699735, 18446744069414913303, 18446744069414782231,
  18446744069414655255, 18446744069414650647, 18446744069431427863, 18446744069415699223,
  18446744069414912791, 18446744069414781719, 18446744069414654743, 18446744069414651671,
  18446744069414650199, 18446744069431427415, 18446744069415698775, 18446744069414912343,
  18446744069414781271, 18446744069414654295, 18446744069414651223, 18446744069414650711,
  18446744069414650167, 18446744069431427383, 18446744069415698743, 18446744069414912311,
  18446744069414781239, 18446744069414654263, 18446744069414651191, 18446744069414650679,
  18446744069414650231, 18446744069414650143, 18446744069431427359, 18446744069415698719,
  18446744069414912287, 18446744069414781215, 18446744069414654239, 18446744069414651167,
  18446744069414650655, 18446744069414650207, 18446744069414650175, 18374686488244846871,
  18410433810303746327, 18374826126221639447, 17361376571850555671, 17870001855019286807,
  17361500747945079287, 14757170086717227287, 16140619598109016343, 14757254525774319071,
  12297641739646861591, 13834776588895322391, 12297688649279712191, 18446462607322710295,
  18446463706834338071, 18446462676042187031, 18446463775553814807, 18446462624502579479,
  18446463724014207255, 18446462693222056215, 18446462615912644887, 18446463715424272663,
  18446462684632121623, 18446462633092514071, 18446462607322714391, 18446463706834342167,
  18446462676042191127, 18446462624502583575, 18446462615912648983, 18446462607322711319,
  18446463706834339095, 18446462676042188055, 18446462624502580503, 18446462615912645911,
  18446462607322715415, 18446462607322710807, 18446463706834338583, 18446462676042187543,
  18446462624502579991, 18446462615912645399, 18446462607322714903, 18446462607322711831,
  18446462607322710359, 18446463706834338135, 18446462676042187095, 18446462624502579543,
  18446462615912644951, 18446462607322714455, 18446462607322711383, 18446462607322710871,
  18446462607322710327, 18446463706834338103, 18446462676042187063, 18446462624502579511,
  18446462615912644919, 18446462607322714423, 18446462607322711351, 18446462607322710839,
  18446462607322710391, 18446462607322710303, 18446463706834338079, 18446462676042187039,
  18446462624502579487, 18446462615912644895, 18446462607322714399, 18446462607322711327,
  18446462607322710815, 18446462607322710367, 18446462607322710335, 17294086460214997271,
  17798506111406571287, 17325612688414470647, 14699973491827002647, 16069123854496300823,
  14721366466243710431, 12249977910571674391, 13763280845282606871, 12261800589749103551,
  18374966863709994775, 18375248338686705431, 18374966932429471511, 18375248407406182167,
  18374966880889863959, 18375248355866574615, 18374966949609340695, 18374966872299929367,
  18375248347276640023, 18374966941019406103, 18374966889479798551, 18374966863711043351,
  18375248338687754007, 18374966932430520087, 18374966880890912535, 18374966872300977943,
  18374966863710256919, 18375248338686967575, 18374966932429733655, 18374966880890126103,
  18374966872300191511, 18374966863711305495, 18374966863710125847, 18375248338686836503,
  18374966932429602583, 18374966880889995031, 18374966872300060439, 18374966863711174423,
  18374966863710387991, 18374966863709994839, 18375248338686705495, 18374966932429471575,
  18374966880889864023, 18374966872299929431, 18374966863711043415, 18374966863710256983,
  18374966863710125911, 18374966863709994807, 18375248338686705463, 18374966932429471543,
  18374966880889863991, 18374966872299929399, 18374966863711043383, 18374966863710256951,
  18374966863710125879, 18374966863709994871, 18374966863709994783, 18375248338686705439,
  18374966932429471519, 18374966880889863967, 18374966872299929375, 18374966863711043359,
  18374966863710256927, 18374966863710125855, 18374966863709994847, 18374966863709994815,
  13889313189205754327, 15055798476219740663, 14180934510959250911, 11574427658387300791,
  12749955467006046711, 11721368634464644031, 17361641485433434615, 17361922960410145271,
  17361642584945062391, 17361924059921773047, 17361641502613303799, 17361922977590014455,
  17361642602124931575, 17361641494023369207, 17361922969000079863, 17361642593534996983,
  17361641511203238391, 17361641485450211831, 17361922960426922487, 17361642584961839607,
  17361641502630081015, 17361641494040146423, 17361641485433696759, 17361922960410407415,
  17361642584945324535, 17361641502613565943, 17361641494023631351, 17361641485450473975,
  17361641485433565687, 17361922960410276343, 17361642584945193463, 17361641502613434871,
  17361641494023500279, 17361641485450342903, 17361641485433827831, 17361641485433435639,
  17361922960410146295, 17361642584945063415, 17361641502613304823, 17361641494023370231,
  17361641485450212855, 17361641485433697783, 17361641485433566711, 17361641485433435127,
  17361922960410145783, 17361642584945062903, 17361641502613304311, 17361641494023369719,
  17361641485450212343, 17361641485433697271, 17361641485433566199, 17361641485433436151,
  17361641485433434623, 17361922960410145279, 17361642584945062399, 17361641502613303807,
  17361641494023369215, 17361641485450211839, 17361641485433696767, 17361641485433565695,
  17361641485433435647, 17361641485433435135, 9838263510273460639, 10145709244835286495,
  9991986377554373567, 14757395263262674399, 14757676738239385055, 14757396362774302175,
  14757677837751012831, 14757395331982151135, 14757676806958861791, 14757396431493778911,
  14757395271852608991, 14757676746829319647, 14757396371364236767, 14757395340572085727,
  14757395263279451615, 14757676738256162271, 14757396362791079391, 14757395331998928351,
  14757395271869386207, 14757395263263722975, 14757676738240433631, 14757396362775350751,
  14757395331983199711, 14757395271853657567, 14757395263280500191, 14757395263262805471,
  14757676738239516127, 14757396362774433247, 14757395331982282207, 14757395271852740063,
  14757395263279582687, 14757395263263854047, 14757395263262678495, 14757676738239389151,
  14757396362774306271, 14757395331982155231, 14757395271852613087, 14757395263279455711,
  14757395263263727071, 14757395263262809567, 14757395263262674911, 14757676738239385567,
  14757396362774302687, 14757395331982151647, 14757395271852609503, 14757395263279452127,
  14757395263263723487, 14757395263262805983, 14757395263262679007, 14757395263262674431,
  14757676738239385087, 14757396362774302207, 14757395331982151167, 14757395271852609023,
  14757395263279451647, 14757395263263723007, 14757395263262805503, 14757395263262678527,
  14757395263262674943, 12297829386768067519, 12298110861744778175, 12297830486279695295,
  12298111961256405951, 12297829455487544255, 12298110930464254911, 12297830554999172031,
  12297829403947936703, 12298110878924647359, 12297830503459564479, 12297829472667413439,
  12297829386784844735, 12298110861761555391, 12297830486296472511, 12297829455504321471,
  12297829403964713919, 12297829386769116095, 12298110861745826751, 12297830486280743871,
  12297829455488592831, 12297829403948985279, 12297829386785893311, 12297829386768329663,
  12298110861745040319, 12297830486279957439, 12297829455487806399, 12297829403948198847,
  12297829386785106879, 12297829386769378239, 12297829386768071615, 12298110861744782271,
  12297830486279699391, 12297829455487548351, 12297829403947940799, 12297829386784848831,
  12297829386769120191, 12297829386768333759, 12297829386768068543, 12298110861744779199,
  12297830486279696319, 12297829455487545279, 12297829403947937727, 12297829386784845759,
  12297829386769117119, 12297829386768330687, 12297829386768072639, 12297829386768067583,
  12298110861744778239, 12297830486279695359, 12297829455487544319, 12297829403947936767,
  12297829386784844799, 12297829386769116159, 12297829386768329727, 12297829386768071679,
  12297829386768068607]
/-- Number of members of `M` that contain `k`, and the size of `M`. -/
private def inn (M k : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.add (Nat.land (Nat.shiftRight s k) 1) a) a) 0
private def tot (M : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
private def ng (M k : ℕ) : Bool := Nat.blt (tot M) (Nat.mul 2 (inn M k))
private def zm (M i : ℕ) : ℕ := (List.range i).foldr (fun k a => cond (ng M k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0
private def sin (M : ℕ) : ℕ := inn M 0 + inn M 1 + inn M 2 + inn M 3 + inn M 4 + inn M 5
private def xx (M : ℕ) : ℕ := 6 * tot M + 6 - 2 * sin M
private def tri (A : ℕ) (l : List ℕ) : ℕ := l.foldr (fun t a => cond (bt A t) (Nat.land t a) a) 63

open Finset

private theorem land_lt {a t N : ℕ} (h : a < N) : Nat.land a t < N :=
  lt_of_le_of_lt (Nat.and_le_left (n := a) (m := t)) h

private theorem bt_iff (M t : ℕ) : bt M t = M.testBit t := by
  have h1 : bt M t = Nat.beq ((M >>> t) &&& 1) 1 := rfl
  rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (M >>> t) with h | h <;> rw [h] <;> rfl

private theorem bt_or (M c s : ℕ) :
    bt (Nat.lor M (Nat.shiftLeft 1 c)) s = true ↔ bt M s = true ∨ s = c := by
  rw [bt_iff, bt_iff]
  change ((M ||| 1 <<< c).testBit s) = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [Bool.or_eq_true, decide_eq_true_iff, @eq_comm _ c s]

/-- The bookkeeping of the search. -/
private structure St (vp vn : ℕ → ℕ) (p0 q0 : ℕ) (b : ℕ → Bool) (L : List ℕ) (M p q : ℕ) : Prop where
  mem : ∀ a ∈ L, a < 64 ∧ b a = true
  bit : ∀ s, bt M s = true ↔ s ∈ L
  nd : L.Nodup
  hp : p = p0 + (L.map vp).sum
  hq : q = q0 + (L.map vn).sum

private theorem St.cons {vp vn p0 q0 b L M p q} (h : St vp vn p0 q0 b L M p q) {c : ℕ} (hc : c < 64)
    (hb : b c = true) (hn : ¬ bt M c = true) :
    St vp vn p0 q0 b (c :: L) (Nat.lor M (Nat.shiftLeft 1 c)) (Nat.add p (vp c)) (Nat.add q (vn c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hc, hb⟩
    · exact h.mem a ha
  · intro s
    rw [bt_or, h.bit, List.mem_cons, or_comm]
  · exact List.nodup_cons.mpr ⟨fun h' => hn ((h.bit c).mpr h'), h.nd⟩
  · have := h.hp
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega
  · have := h.hq
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega

private theorem ins_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (hbt : b t = true) {k} {C : Prop} {L0 : List ℕ}
    (hk : ∀ L M p q, L0 ⊆ L → k L M p q = true → St vp vn p0 q0 b L M p q → C) :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ b a = true) → L0 ⊆ L → ins vp vn t k as L M p q = true →
      St vp vn p0 q0 b L M p q → C := by
  intro as
  induction as with
  | nil => intro L M p q _ h0 h hS; exact hk L M p q h0 h hS
  | cons a as ih =>
    intro L M p q ha h0 h hS
    obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
    have h3 : ∀ a ∈ as, a < 64 ∧ b a = true := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [ins] at h
    cases hc : bt M (Nat.land a t) with
    | true => rw [hc] at h; exact ih L M p q h3 h0 h hS
    | false =>
      rw [hc] at h
      exact ih _ _ _ _ h3 (fun x hx => List.mem_cons_of_mem _ (h0 hx)) h
        (hS.cons (land_lt h1) (hcl a t h2 hbt) (by rw [hc]; exact Bool.false_ne_true))

/-- The members of `t :: L` contain `t` itself after the insertion. -/
private theorem ins_mem {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (ht : t < 64) (hbt : b t = true) {k} {C : Prop} {L : List ℕ} {M p q}
    (hS : St vp vn p0 q0 b L M p q) (hn : bt M t = false)
    (h : ins vp vn t k (t :: L) L M p q = true)
    (hk : ∀ L' M p q, L ⊆ L' → t ∈ L' → k L' M p q = true → St vp vn p0 q0 b L' M p q → C) : C := by
  have e : Nat.land t t = t := Nat.and_self t
  rw [ins, e, hn] at h
  refine ins_sound hcl hbt (L0 := t :: L) (fun L' M' p' q' h0 h1 h2 => hk L' M' p' q'
    (fun x hx => h0 (List.mem_cons_of_mem _ hx)) (h0 List.mem_cons_self) h1 h2) L _ _ _ _ hS.mem
    (List.Subset.refl _) h (hS.cons ht hbt (by rw [hn]; exact Bool.false_ne_true))

private def val (vp vn : ℕ → ℕ) (b : ℕ → Bool) : ℤ :=
  ∑ s ∈ range 64, if b s = true then ((vp s : ℤ) - vn s) else 0

private theorem prune {vp vn p0 q0 b L M p q} (hS : St vp vn p0 q0 b L M p q) (r : List ℕ) (rn : ℕ)
    (hr : (r.map fun t => vn t - vp t).sum ≤ rn)
    (H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ vn s ≤ vp s) (h : q + rn ≤ p) :
    0 ≤ (p0 : ℤ) - q0 + val vp vn b := by
  have h1 : (p : ℤ) - q = p0 - q0 + ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) := by
    rw [List.sum_toFinset _ hS.nd, hS.hp, hS.hq]
    have : ∀ l : List ℕ, (l.map fun s => ((vp s : ℤ) - vn s)).sum = ((l.map vp).sum : ℕ) - ((l.map vn).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [this]; push_cast; ring
  have h2 : ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) ≤ rn := by
    have h3 : ∀ l : List ℕ, ∑ s ∈ l.toFinset, (vn s - vp s) ≤ (l.map fun t => vn t - vp t).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]; omega
        · rw [sum_insert ha]; omega
    have := (h3 r).trans hr
    exact_mod_cast this
  have h3 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) - ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ)
      ≤ val vp vn b := by
    have hL : L.toFinset ⊆ range 64 := fun s hs => mem_range.mpr (hS.mem s (List.mem_toFinset.mp hs)).1
    have e1 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) =
        ∑ s ∈ range 64, if s ∈ L then ((vp s : ℤ) - vn s) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [List.mem_toFinset, mem_filter, mem_range]
      exact ⟨fun h => ⟨(hS.mem s h).1, h⟩, fun h => h.2⟩
    have e2 : ∑ s ∈ range 64, (if s ∈ r then ((vn s - vp s : ℕ) : ℤ) else 0) ≤
        ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.mpr (mem_filter.mp hs).2)
        fun _ _ _ => Int.natCast_nonneg _
    rw [e1]
    refine le_trans (sub_le_sub_left e2 _) ?_
    rw [← sum_sub_distrib, val]
    refine sum_le_sum fun s hs => ?_
    have hs' := mem_range.mp hs
    by_cases hb : b s = true
    · rw [if_pos hb]
      rcases H s hs' hb with h | h | h
      · rw [if_pos h]; split_ifs <;> omega
      · rw [if_pos h]; split_ifs <;> omega
      · split_ifs <;> omega
    · rw [if_neg hb, if_neg fun h => hb (hS.mem s h).2]
      split_ifs <;> omega
  have h4 : (q : ℤ) + rn ≤ p := by exact_mod_cast h
  linarith

private theorem srch_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {leaf : ℕ → Bool} {K : ℕ → Prop} (hK : ∀ s, K s → vn s ≤ vp s) :
    ∀ (r L : List ℕ) (M p q rn : ℕ), (∀ t ∈ r, t < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      (∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s) →
      srch vp vn leaf r L M p q rn = true → St vp vn p0 q0 b L M p q →
      0 ≤ (p0 : ℤ) - q0 + val vp vn b ∨
        ∃ (L : List ℕ) (M : ℕ), leaf M = true ∧ (∀ a ∈ L, a < 64 ∧ b a = true) ∧ (∀ s, bt M s = true ↔ s ∈ L) ∧
          ∀ s < 64, b s = true → s ∈ L ∨ K s := by
  intro r
  induction r with
  | nil =>
    intro L M p q rn _ _ H h hS
    rw [srch] at h
    cases hc : Nat.ble q p with
    | true =>
      left
      refine prune hS [] 0 (by simp) (fun s hs hb => ?_) (by simpa using Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      refine Or.inr ⟨L, M, h, hS.mem, hS.bit, fun s hs hb => ?_⟩
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact absurd h List.not_mem_nil
      · exact Or.inr h
  | cons t r ih =>
    intro L M p q rn hr hrn H h hS
    rw [srch] at h
    have hr' : ∀ t ∈ r, t < 64 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hrn' : (r.map fun t => vn t - vp t).sum ≤ Nat.sub rn (Nat.sub (vn t) (vp t)) := by
      rw [List.map_cons, List.sum_cons] at hrn
      change _ ≤ rn - (vn t - vp t)
      omega
    cases hc : Nat.ble (Nat.add q rn) p with
    | true =>
      left
      refine prune hS (t :: r) rn hrn (fun s hs hb => ?_) (Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      cases hm : bt M t with
      | true =>
        rw [hm] at h
        refine ih L M p q _ hr' hrn' (fun s hs hb => ?_) h hS
        rcases H s hs hb with h | h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ((hS.bit _).mp hm)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      | false =>
        rw [hm] at h
        change cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t)))) _ false = true at h
        cases h1 : srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))) with
        | false => rw [h1] at h; exact absurd h Bool.false_ne_true
        | true =>
          rw [h1] at h
          by_cases hb : b t = true
          · refine ins_mem hcl (hr t List.mem_cons_self) hb hS hm h fun L' M' p' q' h2 h3 h4 h5 =>
              ih L' M' p' q' _ hr' hrn' (fun s hs hb => ?_) h4 h5
            rcases H s hs hb with h | h | h
            · exact Or.inl (h2 h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl h3
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · refine ih L M p q _ hr' hrn' (fun s hs hb' => ?_) h1 hS
            rcases H s hs hb' with h | h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd hb' hb
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)

private theorem initL_sound {vp vn p0 q0 b} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ a ∉ L) → as.Nodup → (∀ a ∈ as, ok a = true → b a = true) →
      initL vp vn ok k as L M p q = true → St vp vn p0 q0 b L M p q →
      (∀ L' M p q, L ⊆ L' → (∀ a ∈ as, ok a = true → a ∈ L') → k L' M p q = true →
        St vp vn p0 q0 b L' M p q → C) → C := by
  intro as
  induction as with
  | nil => intro L M p q _ _ _ h hS hk; exact hk L M p q (List.Subset.refl _) (by simp) h hS
  | cons a as ih =>
    intro L M p q ha hnd hok h hS hk
    rw [initL] at h
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
    have hok' : ∀ a ∈ as, ok a = true → b a = true := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
      refine ih _ _ _ _ (fun x hx => ⟨(ha x (List.mem_cons_of_mem _ hx)).1, fun h' => ?_⟩) n2 hok' h
        (hS.cons h1 (hok a List.mem_cons_self hc) fun h' => h2 ((hS.bit a).mp h')) ?_
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact n1 hx
        · exact (ha x (List.mem_cons_of_mem _ hx)).2 h'
      · intro L' M' p' q' h3 h4 h5 h6
        refine hk L' M' p' q' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) n2 hok' h hS ?_
      intro L' M' p' q' h3 h4 h5 h6
      refine hk L' M' p' q' h3 (fun x hx hx' => ?_) h5 h6
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

private theorem restL_sound {vp vn : ℕ → ℕ} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as r rn, (∀ a ∈ as, a < 64) → (∀ a ∈ r, a < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      restL vp vn ok k as r rn = true →
      (∀ r' rn, r ⊆ r' → (∀ a ∈ as, ok a = true → a ∈ r') → (∀ a ∈ r', a < 64) →
        (r'.map fun t => vn t - vp t).sum ≤ rn → k r' rn = true → C) → C := by
  intro as
  induction as with
  | nil => intro r rn _ h1 h2 h hk; exact hk r rn (List.Subset.refl _) (by simp) h1 h2 h
  | cons a as ih =>
    intro r rn ha h1 h2 h hk
    rw [restL] at h
    have ha' : ∀ a ∈ as, a < 64 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      refine ih _ _ ha' (fun x hx => ?_) ?_ h ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha _ List.mem_cons_self
        · exact h1 x hx
      · rw [List.map_cons, List.sum_cons]
        change _ ≤ rn + (vn a - vp a)
        omega
      · intro r' rn' h3 h4 h5 h6 h7
        refine hk r' rn' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6 h7
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ ha' h1 h2 h ?_
      intro r' rn' h3 h4 h5 h6 h7
      refine hk r' rn' h3 (fun x hx hx' => ?_) h5 h6 h7
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

private theorem ord_all : ∀ s < 64, s ∈ ord := by decide +kernel
private theorem ord_lt : ∀ s ∈ ord, s < 64 := by decide +kernel
private theorem ord_nd : ord.Nodup := by decide +kernel

private theorem run_sound {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {p0 q0 : ℕ} {b : ℕ → Bool}
    {K : ℕ → Prop} (h : run vp vn leaf ok0 ok1 p0 q0 = true)
    (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hK : ∀ s, K s → vn s ≤ vp s) (h0 : ∀ s < 64, ok0 s = true → b s = true)
    (h1 : ∀ s < 64, b s = true → ok0 s = true ∨ ok1 s = true ∨ K s) :
    0 ≤ (p0 : ℤ) - q0 + val vp vn b ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, (bt M s = true → b s = true) ∧ (b s = true → bt M s = true ∨ K s) := by
  rw [run] at h
  refine initL_sound (vp := vp) (vn := vn) (p0 := p0) (q0 := q0) (b := b) ord [] 0 p0 q0
    (fun a ha => ⟨ord_lt a ha, List.not_mem_nil⟩) ord_nd (fun a ha => h0 a (ord_lt a ha)) h
    ⟨by simp, fun s => by simp [bt_iff], List.nodup_nil, by simp, by simp⟩ ?_
  intro L M p q _ h2 h3 h4
  refine restL_sound ord [] 0 ord_lt (by simp) (by simp) h3 ?_
  intro r rn _ h5 h6 h7 h8
  have H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s := by
    intro s hs hb
    rcases h1 s hs hb with h | h | h
    · exact Or.inl (h2 s (ord_all s hs) h)
    · exact Or.inr (Or.inl (h5 s (ord_all s hs) h))
    · exact Or.inr (Or.inr h)
  rcases srch_sound hcl hK r L M p q rn h6 h7 H h8 h4 with h | ⟨L', M', a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨M', a1, fun s hs => ⟨fun h => (a2 s ((a3 s).mp h)).2, fun h => (a4 s hs h).imp (a3 s).mpr id⟩⟩

/-- The search for the negative families, with the sets in `I` present and the sets in `O` absent. -/
private def runA (I O : ℕ) : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) (fun M => tab.elem M)
    (fun t => cond (Nat.ble (pc t) 1) true (bt I t))
    (fun t => cond (Nat.ble 2 (pc t)) (cond (bt I t) false (cond (bt O t) false true)) false) 0 0
private def ngs (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (tot M + a) a) 0
private def ngi (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (2 * inn M k + a) a) 0
private def kt2 (M : ℕ) : Bool := bt M 63 && Nat.blt (6 * tot M) (2 * sin M) && Nat.ble (2 * sin M) (6 * tot M + 6) &&
  (List.range 6).all (fun j => bt M (2 ^ j)) && Nat.ble (4 * sin M + ngs M) (12 * tot M + ngi M)

private def key3 : List (ℕ × ℕ × ℕ) := [(23, 0, 0), (23, 2, 0), (23, 4, 0), (23, 4, 1), (23, 4, 2), (23, 4, 4), (31, 2, 0), (31, 4, 0), (55, 2, 0), (55, 4, 0), (63, 4, 0), (87, 2, 0), (87, 4, 0), (95, 4, 0), (119, 4, 0), (159, 4, 3), (183, 4, 5), (215, 4, 6)]

private def runB (i rho r A x z : ℕ) : Bool :=
  run (fun t => 2 * r + 2 * pc (Nat.land t z)) (fun t => pc z + 4 * pc t) (fun _ => false)
    (fun t => cond (Nat.blt t (2 ^ i)) (bt A t) (cond (Nat.beq (pc t) 1) (Nat.beq (Nat.land t rho) t) false))
    (fun t => cond (Nat.blt t (2 ^ i)) false (cond (Nat.ble 2 (pc t)) (cond (Nat.beq (Nat.land t rho) t)
      (cond (bt A (Nat.land t (2 ^ i - 1))) (Nat.blt (2 * r + 2 * pc (Nat.land t z)) (pc z + 4 * pc t)) false) false) false)) (2 * x) 12

/-- Lists for the tables. -/
private def zt (A : ℕ) : ℕ := cond (Nat.beq A 159) 3 (cond (Nat.beq A 183) 5 (cond (Nat.beq A 191) 1
  (cond (Nat.beq A 215) 6 (cond (Nat.beq A 223) 2 4))))
private def ex3 (M : ℕ) : Bool := (List.range 3).any fun j => ng M j && (List.range 8).all fun s => !bt s j || bt M s

/-- Six points `c, x, y, a, u, v`; the sets with `c` in the first four points are given. -/
private def okA (l t : ℕ) : Bool := cond (Nat.beq (Nat.land t l) t) (cond (Nat.ble (pc t) 1) true
  (cond (Nat.blt t 16) (bt t 0) false)) false
private def okB (l ex t : ℕ) : Bool := cond (Nat.beq (Nat.land t l) t) (cond (Nat.ble 2 (pc t))
  (cond (Nat.beq t ex) false (cond (bt t 0) true (Nat.ble (pc (Nat.land t 15)) 2))) false) false
private def bg (t : ℕ) : Bool := cond (bt t 0) false (cond (bt t 3) false (Nat.ble 3 (pc t)))
private def rX (l lam p0 q0 : ℕ) (leaf : ℕ → Bool) : Bool :=
  run (fun _ => 2 * pc l) (fun t => 4 * pc t + cond (bg t) lam 0) leaf (okA l) (okB l 64) p0 q0
private def rY (l lam ex q0 : ℕ) : Bool :=
  run (fun t => 2 * pc l + 2 * pc (Nat.land t 1)) (fun t => 1 + 4 * pc t + cond (bg t) lam 0) (fun _ => false)
    (okA l) (okB l ex) 0 q0
private def lfX (M : ℕ) : Bool := Nat.blt (6 * tot M) (2 * sin M)

/-- Six points `c, x, y, u, v, w`; the sets in the first three points are given. -/
private def okA2 (l : ℕ) (e : Bool) (t : ℕ) : Bool := cond (Nat.beq (Nat.land t l) t) (cond (Nat.ble (pc t) 1) true
  (cond (Nat.blt t 8) (cond (bt t 0) true e) false)) false
private def okB2 (l : ℕ) (e : Bool) (t : ℕ) : Bool := cond (Nat.beq (Nat.land t l) t) (cond (Nat.ble 2 (pc t))
  (cond (Nat.blt t 8) false (cond e true (!Nat.beq (Nat.land t 7) 6))) false) false
private def mb (k t : ℕ) : Bool := cond (bt t 0) false (cond (bt t k) false (Nat.ble 3 (pc t)))
private def mi (M k : ℕ) : ℕ := (List.range 64).foldr (fun s a => cond (bt M s && mb k s) (1 + a) a) 0
private def yp (M : ℕ) : ℕ := (List.range 64).foldr (fun s a => cond (bt M s) (12 + 2 * pc (Nat.land s 1) + a) a) 0
private def yn (M : ℕ) : ℕ := (List.range 64).foldr (fun s a => cond (bt M s) (1 + 4 * pc s + a) a) 0
private def lfQ (q M : ℕ) : Bool := Nat.ble (q + yn M) (yp M + 6 * ((mi M 3 - 1) + (mi M 4 - 1) + (mi M 5 - 1)))
private def rQ (l : ℕ) (e : Bool) (q0 : ℕ) (leaf : ℕ → Bool) : Bool :=
  run (fun t => 2 * pc l + 2 * pc (Nat.land t 1)) (fun t => 1 + 4 * pc t) leaf (okA2 l e) (okB2 l e) 0 q0

private def nc (M k : ℕ) : Bool := (List.range 64).all fun t => !bt M t || (bt t 0 || Nat.ble (pc t) k)
private def fA (M : ℕ) : Bool := !(bt M 7 && (bt M 11 && bt M 13)) ||
  (Nat.beq (zm M 6) 1 && (nc M 2 && (nc M 1 || Nat.ble 2 (xx M))))
private def fB (M : ℕ) : Bool := !(bt M 3 && (bt M 5 && (bt M 7 && ng M 0))) ||
  ((List.range 64).all fun t => !(bt t 0 && Nat.ble (pc t) 4) || bt M t)
private def fC (M : ℕ) : Bool := !(bt M 3 && (bt M 5 && bt M 7)) || (bt M 6 || Nat.beq (zm M 6) 1)
private def fD (M : ℕ) : Bool := !(bt M 3 && (bt M 5 && (bt M 6 && bt M 7))) ||
  ((Nat.beq (zm M 6) 1 && lfQ 8 M) || ((Nat.beq (zm M 6) 2 || Nat.beq (zm M 6) 4) && lfQ 16 M))
private def fE (M : ℕ) : Bool := !(bt M 3 && (bt M 5 && (bt M 6 && (bt M 7 && ng M 0)))) ||
  (Nat.ble (tot M) (8 + 2 * inn M 1) && Nat.ble (tot M) (8 + 2 * inn M 2))
private def fF (M : ℕ) : Bool := !bt M 7 || (Nat.beq (M % 256) 255 || Nat.beq (zm M 6) (zt (M % 256)))
private def fG (M : ℕ) : Bool := ex3 M || key3.elem (M % 256, xx M, zm M 3)


private def c3 (t : ℕ) : ℕ := cond (mb 3 t) 3 0 + cond (mb 4 t) 3 0 + cond (mb 5 t) 3 0
private def rQ' : Bool :=
  run (fun t => 12 + 2 * pc (Nat.land t 1) + c3 t) (fun t => 1 + 4 * pc t) (lfQ 8) (okA2 63 true) (okB2 63 true) 0 17

set_option maxHeartbeats 40000000 in
/-- The finite checks. -/
private theorem checks :
    (runA 0 (2 ^ 61 + 2 ^ 62) = true) ∧
    (runA (2 ^ 61) (2 ^ 62) = true) ∧
    (runA (2 ^ 62) (2 ^ 61) = true) ∧
    (runA (2 ^ 60 + 2 ^ 61 + 2 ^ 62) 0 = true) ∧
    ((List.range 63).all (fun l => run (fun _ => pc l) (fun t => 2 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0) = true) ∧
    (tab.all kt2 = true) ∧
    (∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2) ∧
    (rX 63 2 2 0 lfX = true) ∧
    (rY 63 2 64 7 = true) ∧
    (rY 63 0 64 14 = true) ∧
    ((rX 31 0 0 2 fun _ => false) = true) ∧
    ((rX 47 0 0 2 fun _ => false) = true) ∧
    (rY 31 0 64 10 = true) ∧
    (rY 47 0 64 10 = true) ∧
    ((rX 15 0 0 2 fun _ => false) = true) ∧
    (rY 15 0 64 5 = true) ∧
    (rY 15 0 6 6 = true) ∧
    (([7, 15, 23, 39, 31, 47, 55].all fun l => rQ l true 0 fun _ => false) = true) ∧
    ((rQ 7 false 3 fun _ => false) = true) ∧
    (([15, 23, 39].all fun l => rQ l false 6 fun _ => false) = true) ∧
    (([31, 47, 55, 63].all fun l => rQ l false 12 fun _ => false) = true) ∧
    ((tab.all fun M => fA M && (fB M && (fC M && (fD M && (fE M && (fF M && fG M)))))) = true) ∧
    ((key3.all fun k => [7, 15, 23, 31, 39, 47, 55, 63].all fun l => runB 3 l (pc l) k.1 k.2.1 k.2.2) = true) ∧
    (rQ' = true) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


private theorem kA1 : runA 0 (2 ^ 61 + 2 ^ 62) = true :=
  checks.1

private theorem kA2 : runA (2 ^ 61) (2 ^ 62) = true :=
  checks.2.1

private theorem kA3 : runA (2 ^ 62) (2 ^ 61) = true :=
  checks.2.2.1

private theorem kA4 : runA (2 ^ 60 + 2 ^ 61 + 2 ^ 62) 0 = true :=
  checks.2.2.2.1

private theorem kLow : (List.range 63).all (fun l => run (fun _ => pc l) (fun t => 2 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0) = true :=
  checks.2.2.2.2.1

private theorem k2 : tab.all kt2 = true :=
  checks.2.2.2.2.2.1

private theorem kc : ∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2 :=
  checks.2.2.2.2.2.2.1


/-- Signed count of `j`. -/
private def EE (b : ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ s ∈ range 64, if b s = true then (if bt s j = true then -1 else 1) else 0

private theorem pc_card : ∀ s < 64, pc s = ((range 6).filter fun j => bt s j = true).card := by decide +kernel
private theorem pc_and : ∀ z < 64, ∀ s < 64, (∑ j ∈ range 6, if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0)
    = (pc z : ℤ) - 2 * (pc (Nat.land s z) : ℤ) := by decide +kernel
private theorem land_eq : ∀ s < 64, ∀ l < 64, (∀ j < 6, bt s j = true → bt l j = true) → Nat.land s l = s := by
  decide +kernel
private theorem pc_mono : ∀ s < 64, pc s ≤ 6 := by decide +kernel
private theorem pc_one : ∀ t < 64, pc t = 1 → ∃ j < 6, t = 2 ^ j := by decide +kernel
private theorem pc_zero : ∀ t < 64, pc t = 0 → t = 0 := by decide +kernel
private theorem bt_pow : ∀ j < 6, ∀ i < 6, bt (2 ^ j) i = true → i = j := by decide +kernel
private theorem bt_pow' : ∀ j < 6, bt (2 ^ j) j = true := by decide +kernel
private theorem all6 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) :
    ∀ j < 6, p j := by
  intro j hj
  interval_cases j <;> assumption

private def zz (g : ℕ → Bool) (i : ℕ) : ℕ :=
  (List.range i).foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0

private theorem zz_spec (g : ℕ → Bool) : ∀ i ≤ 6, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
  have key : ∀ i, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
    intro i
    induction i with
    | zero => exact ⟨by simp [zz], fun j => by simp [zz, bt_iff]⟩
    | succ i ih =>
      have aux : ∀ (l : List ℕ) (c : ℕ), l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) c =
          l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0 + c := by
        intro l c
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.foldr_cons, List.foldr_cons, ih]
          cases g x
          · rfl
          · exact (Nat.add_assoc _ _ _).symm
      have e : zz g (i + 1) = zz g i + cond (g i) (2 ^ i) 0 := by
        rw [zz, List.range_succ, List.foldr_append, aux, List.foldr_cons, List.foldr_nil]
        have h : cond (g i) (Nat.add (Nat.shiftLeft 1 i) 0) 0 = cond (g i) (2 ^ i) 0 := by
          have h' : Nat.add (Nat.shiftLeft 1 i) 0 = 2 ^ i := Nat.one_shiftLeft i
          rw [h']
        rw [h, zz]
      obtain ⟨h1, h2⟩ := ih
      rw [e]
      cases hg : g i with
      | false =>
        refine ⟨by rw [pow_succ]; simp only [cond_false]; omega, fun j => ?_⟩
        rw [cond_false, Nat.add_zero, h2]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩
          refine ⟨?_, b⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
          · exact h
          · rw [hg] at b; exact absurd b Bool.false_ne_true
      | true =>
        refine ⟨by rw [pow_succ]; simp only [cond_true]; omega, fun j => ?_⟩
        rw [cond_true, bt_iff, Nat.add_comm]
        rcases lt_trichotomy j i with h | rfl | h
        · rw [Nat.testBit_two_pow_add_gt h, ← bt_iff, h2]
          exact ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩
        · rw [Nat.testBit_two_pow_add_eq, ← bt_iff]
          refine ⟨fun _ => ⟨by omega, hg⟩, fun _ => ?_⟩
          cases hb : bt (zz g j) j with
          | false => rfl
          | true => exact absurd ((h2 j).mp hb).1 (lt_irrefl _)
        · rw [Nat.testBit_lt_two_pow]
          · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h'.1 (by omega)⟩
          · calc 2 ^ i + zz g i < 2 ^ i + 2 ^ i := by omega
              _ = 2 ^ (i + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  exact fun i _ => key i

/-- A family of subsets of six labelled points, closed under intersection; `rho` are the points which
represent an atom. -/
private structure Cod (b : ℕ → Bool) (rho : Finset ℕ) : Prop where
  cl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true
  zero : b 0 = true
  sub : rho ⊆ range 6
  live : ∀ j ∈ rho, b (2 ^ j) = true ∨ ∀ s < 64, b s = true → ¬ bt s j = true
  dead : ∀ j < 6, j ∉ rho → ∀ s < 64, b s = true → ¬ bt s j = true

private theorem Cod.mask {b rho} (h : Cod b rho) : ∃ l < 64, (∀ j < 6, bt l j = true ↔ b (2 ^ j) = true) ∧
    (∀ s < 64, b s = true → Nat.land s l = s) ∧ pc l ≤ rho.card := by
  obtain ⟨hl, hz⟩ := zz_spec (fun j => b (2 ^ j)) 6 le_rfl
  generalize zz (fun j => b (2 ^ j)) 6 = l at hl hz
  have hb : ∀ j < 6, bt l j = b (2 ^ j) := fun j hj => by
    rw [Bool.eq_iff_iff, hz]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  norm_num at hl
  have hr : ∀ j < 6, ∀ s < 64, b s = true → bt s j = true → j ∈ rho ∧ b (2 ^ j) = true := by
    intro j hj s hs hbs hsj
    by_cases hjr : j ∈ rho
    · refine ⟨hjr, ?_⟩
      rcases h.live j hjr with h' | h'
      · exact h'
      · exact absurd hsj (h' s hs hbs)
    · exact absurd hsj (h.dead j hj hjr s hs hbs)
  refine ⟨l, hl, fun j hj => by rw [hb j hj], fun s hs hbs => ?_, ?_⟩
  · exact land_eq s hs l hl fun j hj hsj => by rw [hb j hj]; exact (hr j hj s hs hbs hsj).2
  · rw [pc_card l hl]
    refine card_le_card fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have h1' := mem_range.mp h1
    rw [hb j h1'] at h2
    exact (hr j h1' (2 ^ j) (by interval_cases j <;> norm_num) h2 (bt_pow' j h1')).1

/-- Sum of the signed counts over the representatives. -/
private theorem Cod.sum {b rho} (h : Cod b rho) :
    ∑ j ∈ rho, EE b j = ∑ s ∈ range 64, if b s = true then ((rho.card : ℤ) - 2 * pc s) else 0 := by
  simp only [EE]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  split_ifs with hb
  · have h1 : ∑ j ∈ rho, (if bt s j = true then (-1 : ℤ) else 1) =
        ∑ j ∈ rho, (1 - 2 * (if bt s j = true then (1 : ℤ) else 0)) :=
      sum_congr rfl fun j _ => by split_ifs <;> norm_num
    rw [h1, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, pc_card s hs']
    have h2 : rho.filter (fun j => bt s j = true) = (range 6).filter fun j => bt s j = true := by
      ext j
      simp only [mem_filter]
      refine ⟨fun h' => ⟨h.sub h'.1, h'.2⟩, fun h' => ⟨?_, h'.2⟩⟩
      by_contra hj
      exact h.dead j (mem_range.mp h'.1) hj s hs' hb h'.2
    rw [h2]
    simp
  · simp

private theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
private theorem beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq

private theorem sing_of {b : ℕ → Bool} {l : ℕ} (h0 : b 0 = true) (hl : ∀ j < 6, bt l j = true ↔ b (2 ^ j) = true)
    (t : ℕ) (ht : t < 64) (h1 : pc t ≤ 1) (h2 : Nat.land t l = t) : b t = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rw [pc_zero t ht h]; exact h0
  · obtain ⟨j, hj, rfl⟩ := pc_one t ht h
    refine (hl j hj).mp ?_
    have h3 := bt_pow' j hj
    rw [← h2, bt_iff] at h3
    change ((2 ^ j &&& l).testBit j) = true at h3
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    rw [bt_iff]
    exact h3.2

private theorem nope : ∀ s < 64, ¬ bt 0 s = true := by decide +kernel
private theorem mem61 : ∀ s < 64, bt (2 ^ 61) s = true → s = 61 := by decide +kernel
private theorem mem62 : ∀ s < 64, bt (2 ^ 62) s = true → s = 62 := by decide +kernel
private theorem mem2 : ∀ s < 64, bt (2 ^ 61 + 2 ^ 62) s = true → s = 61 ∨ s = 62 := by decide +kernel
private theorem mem3 : ∀ s < 64, bt (2 ^ 60 + 2 ^ 61 + 2 ^ 62) s = true → s = 60 ∨ s = 61 ∨ s = 62 := by decide +kernel

private theorem runA_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true) (I O : ℕ) (hr : runA I O = true)
    (hI : ∀ s < 64, bt I s = true → b s = true) (hO : ∀ s < 64, bt O s = true → b s = false) :
    0 ≤ val (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  rcases run_sound (b := b) (K := fun _ => False) hr hcl (fun _ h => h.elim)
    (fun s hs hs' => by
      cases hc : Nat.ble (pc s) 1 with
      | false => rw [hc] at hs'; exact hI s hs hs'
      | true => exact h1 s hs (ble_iff.mp hc))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; rw [ble_iff.mpr (show pc s ≤ 1 by omega)]; rfl
      · cases ci : bt I s with
        | true => left; cases Nat.ble (pc s) 1 <;> rfl
        | false =>
          right; left
          have co : bt O s = false := by
            rw [← Bool.not_eq_true]; intro h; rw [hO s hs h] at hb; exact Bool.false_ne_true hb
          rw [ble_iff.mpr h', co]; rfl) with h5 | ⟨M, h5, h6⟩
  · left; simpa using h5
  · refine Or.inr ⟨M, List.elem_iff.mp h5, fun s hs => ?_⟩
    have := h6 s hs
    rw [Bool.eq_iff_iff]
    exact ⟨fun h' => (this.2 h').resolve_right id, this.1⟩

/-- The classification of the families with negative total. -/
private theorem classify {b rho} (h : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) :
    ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h.mask
  rw [h.sum] at hneg
  have h4 : ∑ s ∈ range 64, (if b s = true then ((pc l : ℤ) - 2 * pc s) else 0) < 0 := by
    refine lt_of_le_of_lt (sum_le_sum fun s _ => ?_) hneg
    have : (pc l : ℤ) ≤ rho.card := by exact_mod_cast h3
    split_ifs <;> linarith
  by_cases h63 : l = 63
  · subst h63
    have hl' : ∀ s < 64, Nat.land s 63 = s := by decide +kernel
    have R := runA_sound h.cl (fun s hs hs' => sing_of h.zero h1 s hs hs' (hl' s hs))
    have R' : 0 ≤ val (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
      cases c2 : b 62 with
      | false =>
        cases c1 : b 61 with
        | false =>
          refine R _ _ kA1 (fun s hs hm => absurd hm (nope s hs)) fun s hs hm => ?_
          rcases mem2 s hs hm with rfl | rfl
          · exact c1
          · exact c2
        | true =>
          exact R _ _ kA2 (fun s hs hm => (mem61 s hs hm).symm ▸ c1) fun s hs hm => (mem62 s hs hm).symm ▸ c2
      | true =>
        cases c1 : b 61 with
        | false =>
          exact R _ _ kA3 (fun s hs hm => (mem62 s hs hm).symm ▸ c2) fun s hs hm => (mem61 s hs hm).symm ▸ c1
        | true =>
          refine R _ _ kA4 (fun s hs hm => ?_) fun s hs hm => absurd hm (nope s hs)
          rcases mem3 s hs hm with rfl | rfl | rfl
          · exact h.cl 61 62 c1 c2
          · exact c1
          · exact c2
    rcases R' with h5 | h5
    · exfalso
      rw [val] at h5
      have e : pc 63 = 6 := by decide +kernel
      rw [e] at h4
      push_cast at h5 h4
      linarith
    · exact h5
  · exfalso
    have hk := List.all_eq_true.mp kLow l (List.mem_range.mpr (by omega))
    rcases run_sound (b := b) (K := fun _ => False) hk h.cl (fun _ h => h.elim)
      (fun s hs hs' => by
        cases hc : Nat.ble (pc s) 1 with
        | false => rw [hc] at hs'; exact absurd hs' Bool.false_ne_true
        | true => rw [hc] at hs'; exact sing_of h.zero h1 s hs (ble_iff.mp hc) (beq_iff'.mp hs'))
      (fun s hs hb => by
        have h7 := beq_iff'.mpr (h2 s hs hb)
        rcases Nat.lt_or_ge (pc s) 2 with h' | h'
        · left
          rw [ble_iff.mpr (show pc s ≤ 1 by omega)]
          exact h7
        · right; left
          rw [ble_iff.mpr h']
          exact h7) with h5 | ⟨M, h5, _⟩
    · rw [val] at h5
      push_cast at h5 h4
      linarith
    · exact absurd h5 Bool.false_ne_true

private theorem fold_sum (c : ℕ → Bool) (F : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) :
    l.foldr (fun s a => cond (c s) (F s + a) a) 0 = ∑ s ∈ l.toFinset, if c s = true then F s else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
    cases c a <;> simp

private theorem ord_fin : ord.toFinset = range 64 := by decide +kernel

private theorem tot_eq (M : ℕ) : tot M = ∑ s ∈ range 64, if bt M s = true then 1 else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun _ => 1) ord ord_nd, tot]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change a + 1 = 1 + a
    omega

private theorem inn_eq (M j : ℕ) :
    inn M j = ∑ s ∈ range 64, if bt M s = true then (if bt s j = true then 1 else 0) else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun s => if bt s j = true then 1 else 0) ord ord_nd, inn]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change ((s >>> j) &&& 1) + a = _ + a
    congr 1
    have h : bt s j = Nat.beq ((s >>> j) &&& 1) 1 := rfl
    rw [h, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (s >>> j) with h | h <;> rw [h] <;> rfl

private theorem EE_eq {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    EE b j = (tot M : ℤ) - 2 * inn M j := by
  rw [tot_eq, inn_eq, EE]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]
  split_ifs <;> norm_num

private theorem ng_iff {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    ng M j = true ↔ EE b j < 0 := by
  rw [EE_eq h, ng, Nat.blt, Nat.ble_eq]
  change tot M + 1 ≤ 2 * inn M j ↔ _
  omega

private theorem six_sum (F : ℕ → ℤ) : ∑ j ∈ range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [sum_range_succ]

private theorem EE_sum {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) :
    ∑ j ∈ range 6, EE b j = 6 * (tot M : ℤ) - 2 * sin M := by
  rw [six_sum, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, sin]
  push_cast
  ring


private theorem range_nd (n : ℕ) : (List.range n).Nodup := List.nodup_range
private theorem range_fin (n : ℕ) : (List.range n).toFinset = range n := by
  ext; simp

/-- Facts of the table in terms of the signed counts. -/
private theorem facts {b : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s) :
    b 63 = true ∧ (∀ j < 6, b (2 ^ j) = true) ∧ 2 * ((xx M : ℕ) : ℤ) - 12 = 2 * ∑ j ∈ range 6, EE b j ∧
    0 ≤ ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j := by
  have h2 := List.all_eq_true.mp k2 M hM
  simp only [kt2, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  have a3' := ble_iff.mp a3
  have a5' := ble_iff.mp a5
  refine ⟨by rw [h 63 (by norm_num)]; exact a1, fun j hj => ?_, ?_, ?_⟩
  · rw [h _ (by interval_cases j <;> norm_num)]; exact a4 j hj
  · rw [EE_sum h, xx]
    push_cast [Nat.cast_sub a3']
    ring
  · have e1 : ngs M = ∑ j ∈ range 6, if ng M j = true then tot M else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun _ => tot M) _ (range_nd 6), ngs]
    have e2 : ngi M = ∑ j ∈ range 6, if ng M j = true then 2 * inn M j else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun k => 2 * inn M k) _ (range_nd 6), ngi]
    have e3 : ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j - ((ngs M : ℕ) : ℤ) + ((ngi M : ℕ) : ℤ) := by
      rw [e1, e2]
      push_cast
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h5 := ng_iff h j
      by_cases h6 : EE b j < 0
      · rw [if_pos h6, if_pos (h5.mpr h6), if_pos (h5.mpr h6), EE_eq h]; ring
      · rw [if_neg h6, if_neg fun h' => h6 (h5.mp h'), if_neg fun h' => h6 (h5.mp h')]; ring
    rw [e3, EE_sum h]
    have : (4 * (sin M : ℤ) + ngs M) ≤ 12 * tot M + ngi M := by exact_mod_cast a5'
    linarith



private theorem q1 : rX 63 2 2 0 lfX = true := checks.2.2.2.2.2.2.2.1
private theorem q2 : rY 63 2 64 7 = true := checks.2.2.2.2.2.2.2.2.1
private theorem q3 : rY 63 0 64 14 = true := checks.2.2.2.2.2.2.2.2.2.1
private theorem q4 : (rX 31 0 0 2 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.1
private theorem q5 : (rX 47 0 0 2 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q6 : rY 31 0 64 10 = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q7 : rY 47 0 64 10 = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q8 : (rX 15 0 0 2 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q9 : rY 15 0 64 5 = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q10 : rY 15 0 6 6 = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q12 : ([7, 15, 23, 39, 31, 47, 55].all fun l => rQ l true 0 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q13 : (rQ 7 false 3 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q14 : ([15, 23, 39].all fun l => rQ l false 6 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q15 : ([31, 47, 55, 63].all fun l => rQ l false 12 fun _ => false) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q16 : (tab.all fun M => fA M && (fB M && (fC M && (fD M && (fE M && (fF M && fG M)))))) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q17 : (key3.all fun k => [7, 15, 23, 31, 39, 47, 55, 63].all fun l => runB 3 l (pc l) k.1 k.2.1 k.2.2) = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem q11 : rQ' = true := checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem zm_spec (M i : ℕ) (hi : i ≤ 6) : zm M i < 2 ^ i ∧ ∀ j, bt (zm M i) j = true ↔ j < i ∧ ng M j = true :=
  zz_spec (ng M) i hi

/-- Total of the second set of a pair. -/
private def WW (g : ℕ → Bool) (r z : ℕ) : ℤ :=
  ∑ s ∈ range 64, if g s = true then (((2 * r + 2 * pc (Nat.land s z) : ℕ) : ℤ) - ((pc z + 4 * pc s : ℕ) : ℤ)) else 0

private theorem second {g rho} (hg : Cod g rho) (z : ℕ) (hz : z < 64) (hzr : ∀ j, bt z j = true → j ∈ rho) :
    ∑ j ∈ rho, (if bt z j = true then (1 : ℤ) else 2) * EE g j = WW g rho.card z := by
  have h1 : ∑ j ∈ rho, (if bt z j = true then (1 : ℤ) else 2) * EE g j =
      2 * ∑ j ∈ rho, EE g j - ∑ j ∈ range 6, if bt z j = true then EE g j else 0 := by
    have h2 : ∑ j ∈ range 6, (if bt z j = true then EE g j else 0) = ∑ j ∈ rho, if bt z j = true then EE g j else 0 :=
      (sum_subset hg.sub fun j _ hj => if_neg fun h => hj (hzr j h)).symm
    rw [h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h3 : ∑ j ∈ range 6, (if bt z j = true then EE g j else 0) =
      ∑ s ∈ range 64, if g s = true then ((pc z : ℤ) - 2 * pc (Nat.land s z)) else 0 := by
    have h4 : ∀ j ∈ range 6, (if bt z j = true then EE g j else 0) = ∑ s ∈ range 64,
        if g s = true then (if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0) else 0 := by
      intro j _
      rw [EE]
      split_ifs
      · rfl
      · simp
    rw [sum_congr rfl h4, sum_comm]
    refine sum_congr rfl fun s hs => ?_
    split_ifs
    · exact pc_and z hz s (mem_range.mp hs)
    · simp
  rw [h1, hg.sum, h3, WW, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs
  · push_cast; ring
  · ring

private theorem WW_mono {g : ℕ → Bool} {r r' z : ℕ} (h : r ≤ r') : WW g r z ≤ WW g r' z := by
  refine sum_le_sum fun s _ => ?_
  split_ifs
  · push_cast
    have : (r : ℤ) ≤ r' := by exact_mod_cast h
    linarith
  · exact le_rfl

private theorem mod_eq {b b' : ℕ → Bool} {M M' : ℕ} (h : ∀ s < 64, b s = bt M s) (h' : ∀ s < 64, b' s = bt M' s)
    {k : ℕ} (hk : k ≤ 64) (e : ∀ s < k, b' s = b s) : M % 2 ^ k = M' % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun s => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hs : s < k
  · rw [← bt_iff, ← bt_iff, ← h s (by omega), ← h' s (by omega), e s hs]
  · simp [hs]


/-- The search result for a table entry. -/
private theorem runB_sound {b g : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s)
    {rho : Finset ℕ} (hg : Cod g rho) (i : ℕ) (hi : i = 3 ∨ i = 3)
    (h1 : ∀ s < 2 ^ i, g s = b s) (h2 : ∀ s < 64, g s = true → b (Nat.land s (2 ^ i - 1)) = true)
    (l : ℕ) (hl : l < 64) (l1 : ∀ j < 6, bt l j = true ↔ g (2 ^ j) = true)
    (l2 : ∀ s < 64, g s = true → Nat.land s l = s)
    (hr : runB i l (pc l) (M % 2 ^ 2 ^ i) (xx M) (zm M i) = true) :
    0 ≤ 2 * ∑ j ∈ range 6, EE b j + WW g (pc l) (zm M i) := by
  have hA : ∀ s < 2 ^ i, bt (M % 2 ^ 2 ^ i) s = b s := by
    intro s hs
    have h64 : s < 64 := by rcases hi with rfl | rfl <;> norm_num at hs <;> omega
    rw [h s h64, bt_iff, bt_iff, Nat.testBit_mod_two_pow]
    simp [hs]
  have hi1 : 2 ^ i ≤ 64 ∧ 1 ≤ 2 ^ i := by rcases hi with rfl | rfl <;> norm_num
  rw [runB] at hr
  have H0 : ∀ s < 64, cond (Nat.blt s (2 ^ i)) (bt (M % 2 ^ 2 ^ i) s) (cond (Nat.beq (pc s) 1) (Nat.beq (Nat.land s l) s) false) = true → g s = true := by
    intro s hs hs'
    · cases hc : Nat.blt s (2 ^ i) with
      | true =>
        rw [hc] at hs'
        have hs2 : s < 2 ^ i := by rwa [Nat.blt_eq] at hc
        rw [h1 s hs2, ← hA s hs2]; exact hs'
      | false =>
        rw [hc] at hs'
        cases hc2 : Nat.beq (pc s) 1 with
        | false => rw [hc2] at hs'; exact absurd hs' Bool.false_ne_true
        | true => rw [hc2] at hs'; exact sing_of hg.zero l1 s hs (beq_iff'.mp hc2).le (beq_iff'.mp hs')
  have H1 : ∀ s < 64, g s = true → cond (Nat.blt s (2 ^ i)) (bt (M % 2 ^ 2 ^ i) s) (cond (Nat.beq (pc s) 1) (Nat.beq (Nat.land s l) s) false) = true ∨
      cond (Nat.blt s (2 ^ i)) false (cond (Nat.ble 2 (pc s)) (cond (Nat.beq (Nat.land s l) s)
        (cond (bt (M % 2 ^ 2 ^ i) (Nat.land s (2 ^ i - 1))) (Nat.blt (2 * pc l + 2 * pc (Nat.land s (zm M i))) (pc (zm M i) + 4 * pc s)) false) false) false) = true ∨ pc (zm M i) + 4 * pc s ≤ 2 * pc l + 2 * pc (Nat.land s (zm M i)) := by
    intro s hs hb
    · by_cases hs2 : s < 2 ^ i
      · left
        have hc : Nat.blt s (2 ^ i) = true := by rwa [Nat.blt_eq]
        rw [hc]
        change bt _ s = true
        rw [hA s hs2, ← h1 s hs2]; exact hb
      · have hc : Nat.blt s (2 ^ i) = false := by
          rw [← Bool.not_eq_true, Nat.blt_eq]; exact hs2
        have h7 := beq_iff'.mpr (l2 s hs hb)
        rw [hc]
        by_cases hp : pc s = 1
        · left
          rw [beq_iff'.mpr hp]; exact h7
        · right
          by_cases hk : pc (zm M i) + 4 * pc s ≤ 2 * pc l + 2 * pc (Nat.land s (zm M i))
          · exact Or.inr hk
          · left
            have hp0 : pc s ≠ 0 := fun h0 => hs2 (by rw [pc_zero s hs h0]; omega)
            have h8 : Nat.land s (2 ^ i - 1) < 2 ^ i := lt_of_le_of_lt Nat.and_le_right (by omega)
            have h9 : bt (M % 2 ^ 2 ^ i) (Nat.land s (2 ^ i - 1)) = true := by rw [hA _ h8]; exact h2 s hs hb
            have h10 : Nat.blt (2 * pc l + 2 * pc (Nat.land s (zm M i))) (pc (zm M i) + 4 * pc s) = true := by
              rw [Nat.blt_eq]; omega
            rw [ble_iff.mpr (show 2 ≤ pc s by omega), h7, h9, h10]
            rfl
  rcases run_sound (b := g) (K := fun s => pc (zm M i) + 4 * pc s ≤ 2 * pc l + 2 * pc (Nat.land s (zm M i)))
    hr hg.cl (fun _ h => h) H0 H1 with h5 | ⟨_, h5, _⟩
  · have h6 := (facts hM h).2.2.1
    rw [val] at h5
    rw [WW]
    push_cast at h5 h6 ⊢
    linarith
  · exact absurd h5 Bool.false_ne_true


private theorem q16' {M : ℕ} (hM : M ∈ tab) : fA M = true ∧ fB M = true ∧ fC M = true ∧ fD M = true ∧ fE M = true ∧
    fF M = true ∧ fG M = true := by
  have h := List.all_eq_true.mp q16 M hM
  simpa only [Bool.and_eq_true] using h

private theorem lt3 {z : ℕ} (hz : z < 8) {j : ℕ} (h : bt z j = true) : j < 3 := by
  by_contra hc
  have h8 : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (show 3 ≤ j by omega)
  rw [bt_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le hz h8)] at h
  exact Bool.false_ne_true h

private theorem zt_lt (A : ℕ) : zt A < 8 := by
  rw [zt]
  cases Nat.beq A 159 <;> cases Nat.beq A 183 <;> cases Nat.beq A 191 <;> cases Nat.beq A 215 <;>
    cases Nat.beq A 223 <;> decide

private theorem all8 {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (e : M % 256 = 255) : ∀ s < 8, b s = true := by
  intro s hs
  rw [h s (by omega), bt_iff]
  have : (M % 2 ^ 8).testBit s = true := by
    norm_num [e]
    interval_cases s <;> decide
  rw [Nat.testBit_mod_two_pow] at this
  simpa [show s < 8 by omega] using this

set_option maxHeartbeats 1000000 in
/-- The inequality for a pair with three common points, or a centre is common. -/
private theorem pair3 {b g : ℕ → Bool} {rho : Finset ℕ} (hb : Cod b (range 6))
    (hneg : ∑ j ∈ range 6, EE b j < 0) (hg : Cod g rho) (hr : range 3 ⊆ rho)
    (h1 : ∀ s < 2 ^ 3, g s = b s) (h2 : ∀ s < 64, g s = true → b (Nat.land s (2 ^ 3 - 1)) = true) :
    0 ≤ ∑ j ∈ range 6, (if (∑ k ∈ rho, EE g k < 0 ∧ EE g j < 0) ∧ j < 3 then (1 : ℤ) else 2) * EE b j +
        ∑ j ∈ rho, (if EE b j < 0 ∧ j < 3 then (1 : ℤ) else 2) * EE g j ∨
      ∃ j < 3, EE b j < 0 ∧ ∀ s < 8, bt s j = true → b s = true := by
  obtain ⟨M, hM, h⟩ := classify hb hneg
  obtain ⟨F1, F2, F3, F4⟩ := facts hM h
  obtain ⟨-, -, -, fd, -, ff, fg⟩ := q16' hM
  obtain ⟨z1, z2⟩ := zm_spec M 3 (by norm_num)
  by_cases hx : ∑ k ∈ rho, EE g k < 0
  · obtain ⟨M', hM', h'⟩ := classify hg hx
    obtain ⟨G1, G2, G3, G4⟩ := facts hM' h'
    obtain ⟨-, -, -, -, -, ff', -⟩ := q16' hM'
    have hrho : rho = range 6 := by
      refine Finset.Subset.antisymm hg.sub fun j hj => ?_
      by_contra hc
      have hj' := mem_range.mp hj
      exact hg.dead j hj' hc (2 ^ j) (by interval_cases j <;> norm_num) (G2 j hj') (bt_pow' j hj')
    have hI : b 7 = true := h2 63 (by norm_num) G1
    have hI' : g 7 = true := by rw [h1 7 (by norm_num)]; exact hI
    have m := mod_eq h h' (k := 8) (by norm_num) h1
    norm_num at m
    rw [h 7 (by norm_num)] at hI
    rw [h' 7 (by norm_num)] at hI'
    simp only [fF, hI, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff'] at ff
    simp only [fF, hI', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff'] at ff'
    by_cases e : M % 256 = 255
    · right
      have a := all8 h e
      have a' : ∀ s < 8, bt M s = true := fun s hs => by rw [← h s (by omega)]; exact a s hs
      have z := (zm_spec M 6 le_rfl).2
      simp only [fD, a' 3 (by norm_num), a' 5 (by norm_num), a' 6 (by norm_num), a' 7 (by norm_num), Bool.and_true,
        Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff'] at fd
      have : ∃ j < 3, bt (zm M 6) j = true := by
        rcases fd with ⟨e1, _⟩ | ⟨e1 | e1, _⟩ <;> rw [e1]
        · exact ⟨0, by norm_num, by decide +kernel⟩
        · exact ⟨1, by norm_num, by decide +kernel⟩
        · exact ⟨2, by norm_num, by decide +kernel⟩
      obtain ⟨j, hj, hz⟩ := this
      exact ⟨j, hj, (ng_iff h j).mp ((z j).mp hz).2, fun s hs _ => a s hs⟩
    · left
      have e1 : zm M 6 = zm M' 6 := by
        rw [ff.resolve_left e, ff'.resolve_left (by rw [← m]; exact e), m]
      have e2 : zm M 6 < 8 := by rw [ff.resolve_left e]; exact zt_lt _
      have z := (zm_spec M 6 le_rfl).2
      have z' := (zm_spec M' 6 le_rfl).2
      have hc : ∀ j < 6, (EE b j < 0 ↔ EE g j < 0) ∧ (EE b j < 0 → j < 3) := by
        intro j hj
        rw [← ng_iff h, ← ng_iff h']
        have a1 := z j
        have a2 := z' j
        rw [← e1] at a2
        refine ⟨⟨fun a => (a2.mp (a1.mpr ⟨hj, a⟩)).2, fun a => (a1.mp (a2.mpr ⟨hj, a⟩)).2⟩, fun a => lt3 e2 (a1.mpr ⟨hj, a⟩)⟩
      subst hrho
      refine add_nonneg (F4.trans_eq (sum_congr rfl fun j hj => ?_)) (G4.trans_eq (sum_congr rfl fun j hj => ?_))
      · obtain ⟨c1, c2⟩ := hc j (mem_range.mp hj)
        congr 1
        exact if_congr ⟨fun a => ⟨⟨hx, c1.mp a⟩, c2 a⟩, fun a => c1.mpr a.1.2⟩ rfl rfl
      · obtain ⟨c1, c2⟩ := hc j (mem_range.mp hj)
        congr 1
        exact if_congr ⟨fun a => ⟨c1.mpr a, c2 (c1.mpr a)⟩, fun a => c1.mp a.1⟩ rfl rfl
  · rw [fG, Bool.or_eq_true] at fg
    rcases fg with fg | fg
    · right
      simp only [ex3, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at fg
      obtain ⟨j, hj, a1, a2⟩ := fg
      refine ⟨j, hj, (ng_iff h j).mp a1, fun s hs hs' => ?_⟩
      rw [h s (by omega)]
      exact (a2 s hs).resolve_left (by rw [hs']; exact Bool.noConfusion)
    left
    have e1 : ∑ j ∈ range 6, (if (∑ k ∈ rho, EE g k < 0 ∧ EE g j < 0) ∧ j < 3 then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [if_neg fun a => hx a.1.1]
    have e2 : ∑ j ∈ rho, (if EE b j < 0 ∧ j < 3 then (1 : ℤ) else 2) * EE g j = WW g rho.card (zm M 3) := by
      rw [← second hg (zm M 3) (by omega) fun j hj => hr (mem_range.mpr ((z2 j).mp hj).1)]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      rw [z2, ng_iff h, and_comm]
    rw [e1, e2]
    obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
    have hlow : ∀ j < 3, bt l j = true := fun j hj => by
      rw [l1 j (by omega), h1 _ (Nat.pow_lt_pow_right (by norm_num) hj)]
      exact F2 j (by omega)
    have hl' : l ∈ [7, 15, 23, 31, 39, 47, 55, 63] :=
      (by decide +kernel : ∀ l < 64, (∀ j < 3, bt l j = true) → l ∈ [7, 15, 23, 31, 39, 47, 55, 63]) l hl hlow
    have hk := List.all_eq_true.mp (List.all_eq_true.mp q17 _ (List.elem_iff.mp fg)) l hl'
    exact (runB_sound hM h hg 3 (Or.inl rfl) h1 h2 l hl l1 l2 hk).trans (add_le_add_right (WW_mono l3) _)

/-- Twice the total, with weight one at the point `0`. -/
private def YY (g : ℕ → Bool) (rho : Finset ℕ) : ℤ := 2 * ∑ j ∈ rho, EE g j - EE g 0
private def cnt (g p : ℕ → Bool) : ℕ := ((range 64).filter fun s => g s = true ∧ p s = true).card

private theorem cnt_sum (g p : ℕ → Bool) (c : ℕ) :
    ∑ s ∈ range 64, (if g s = true then ((cond (p s) c 0 : ℕ) : ℤ) else 0) = c * (cnt g p : ℤ) := by
  rw [cnt, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  cases g s <;> cases p s <;> simp

private theorem YW {g rho} (hg : Cod g rho) (h0 : 0 ∈ rho) : YY g rho = WW g rho.card 1 := by
  have e : ∀ j, bt 1 j = true ↔ j = 0 := by
    intro j
    rw [bt_iff, show (1 : ℕ) = 2 ^ 0 by norm_num, Nat.testBit_two_pow]
    simp [eq_comm]
  rw [← second hg 1 (by norm_num) fun j hj => (e j).mp hj ▸ h0, YY, mul_sum,
    show EE g 0 = ∑ j ∈ rho, if j = 0 then EE g j else 0 by rw [sum_ite_eq' rho 0]; simp [h0], ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · rw [if_pos hj, if_pos ((e j).mpr hj)]; ring
  · rw [if_neg hj, if_neg fun h => hj ((e j).mp h)]; ring

private theorem pc1 : pc 1 = 1 := by decide +kernel

private theorem RY {g rho} (hg : Cod g rho) (h0 : 0 ∈ rho) {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {q0 l : ℕ}
    (u v : ℕ → ℕ) (hl : pc l ≤ rho.card) (hp : ∀ s, vp s = 2 * pc l + 2 * pc (Nat.land s 1) + u s)
    (hn : ∀ s, vn s = 1 + 4 * pc s + v s) (H0 : ∀ s < 64, ok0 s = true → g s = true)
    (H1 : ∀ s < 64, g s = true → ok0 s = true ∨ ok1 s = true) (hr : run vp vn leaf ok0 ok1 0 q0 = true) :
    (q0 : ℤ) + ∑ s ∈ range 64, (if g s = true then (v s : ℤ) else 0) ≤
      YY g rho + ∑ s ∈ range 64, (if g s = true then (u s : ℤ) else 0) ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, g s = bt M s := by
  rcases run_sound (b := g) (K := fun _ => False) hr hg.cl (fun _ h => h.elim) H0
    (fun s hs h => (H1 s hs h).imp_right Or.inl) with h | ⟨M, h, h'⟩
  · left
    have hl' : (pc l : ℤ) ≤ rho.card := by exact_mod_cast hl
    have : val vp vn g ≤ YY g rho + ∑ s ∈ range 64, (if g s = true then (u s : ℤ) else 0) -
        ∑ s ∈ range 64, (if g s = true then (v s : ℤ) else 0) := by
      rw [YW hg h0, WW, val, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [hp, hn, pc1]
      split_ifs
      · push_cast; linarith
      · simp
    push_cast at h
    linarith
  · exact Or.inr ⟨M, h, fun s hs => Bool.eq_iff_iff.mpr ⟨fun a => ((h' s hs).2 a).resolve_right id, (h' s hs).1⟩⟩

private theorem RX {g rho} (hg : Cod g rho) {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {p0 q0 l : ℕ}
    (v : ℕ → ℕ) (hl : pc l ≤ rho.card) (hp : ∀ s, vp s = 2 * pc l)
    (hn : ∀ s, vn s = 4 * pc s + v s) (H0 : ∀ s < 64, ok0 s = true → g s = true)
    (H1 : ∀ s < 64, g s = true → ok0 s = true ∨ ok1 s = true) (hr : run vp vn leaf ok0 ok1 p0 q0 = true) :
    (q0 : ℤ) + ∑ s ∈ range 64, (if g s = true then (v s : ℤ) else 0) ≤ p0 + 2 * ∑ j ∈ rho, EE g j ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, g s = bt M s := by
  rcases run_sound (b := g) (K := fun _ => False) hr hg.cl (fun _ h => h.elim) H0
    (fun s hs h => (H1 s hs h).imp_right Or.inl) with h | ⟨M, h, h'⟩
  · left
    have hl' : (pc l : ℤ) ≤ rho.card := by exact_mod_cast hl
    have : val vp vn g ≤ 2 * ∑ j ∈ rho, EE g j -
        ∑ s ∈ range 64, (if g s = true then (v s : ℤ) else 0) := by
      rw [hg.sum, val, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [hp, hn]
      split_ifs
      · push_cast; linarith
      · simp
    linarith
  · exact Or.inr ⟨M, h, fun s hs => Bool.eq_iff_iff.mpr ⟨fun a => ((h' s hs).2 a).resolve_right id, (h' s hs).1⟩⟩

private theorem zsum (g : ℕ → Bool) (v : ℕ → ℕ) (h : ∀ s, v s = 0) :
    ∑ s ∈ range 64, (if g s = true then (v s : ℤ) else 0) = 0 :=
  sum_eq_zero fun s _ => by rw [h]; simp

/-- A mixed half: points `c, x, y, a, u, v`. -/
private theorem mixc {g rho} (hg : Cod g rho) (h4 : range 4 ⊆ rho) (hs : ∀ j < 4, g (2 ^ j) = true)
    (hc : ∀ s < 16, bt s 0 = true → g s = true)
    (hn : ∀ s < 64, g s = true → bt s 0 = false → pc (Nat.land s 15) ≤ 2) :
    (g 16 = true ∧ g 32 = true → (0 ≤ ∑ j ∈ rho, EE g j → 2 * (cnt g bg : ℤ) - 2 ≤ 2 * ∑ j ∈ rho, EE g j) ∧
      2 * (cnt g bg : ℤ) + 7 ≤ YY g rho ∧ 14 ≤ YY g rho) ∧
    (¬ (g 16 = true ∧ g 32 = true) → 2 ≤ 2 * ∑ j ∈ rho, EE g j ∧ 5 ≤ YY g rho ∧ (g 6 = false → 6 ≤ YY g rho) ∧
      (g 16 = true ∨ g 32 = true → 10 ≤ YY g rho)) := by
  obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
  have h0 : 0 ∈ rho := h4 (by simp)
  have hlow : ∀ j < 4, bt l j = true := fun j hj => (l1 j (by omega)).mpr (hs j hj)
  have H0 : ∀ s < 64, okA l s = true → g s = true := by
    intro s hs' h
    rw [okA] at h
    cases e1 : Nat.beq (Nat.land s l) s with
    | false => rw [e1] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [e1] at h
      cases e2 : Nat.ble (pc s) 1 with
      | true => exact sing_of hg.zero l1 s hs' (ble_iff.mp e2) (beq_iff'.mp e1)
      | false =>
        rw [e2] at h
        cases e3 : Nat.blt s 16 with
        | false => rw [e3] at h; exact absurd h Bool.false_ne_true
        | true => rw [e3] at h; exact hc s (by rwa [Nat.blt_eq] at e3) h
  have H1 : ∀ ex, (∀ s < 64, g s = true → s ≠ ex) → ∀ s < 64, g s = true → okA l s = true ∨ okB l ex s = true := by
    intro ex hex s hs' h
    rw [okA, okB, beq_iff'.mpr (l2 s hs' h)]
    by_cases e2 : pc s ≤ 1
    · left; rw [ble_iff.mpr e2]; rfl
    · right
      rw [ble_iff.mpr (show 2 ≤ pc s by omega)]
      have : Nat.beq s ex = false := by rw [← Bool.not_eq_true, beq_iff']; exact hex s hs' h
      rw [this]
      cases e3 : bt s 0 with
      | true => rfl
      | false => exact ble_iff.mpr (hn s hs' h e3)
  have H64 := H1 64 fun s hs' _ => by omega
  have hl4 : l = 15 ∨ l = 31 ∨ l = 47 ∨ l = 63 :=
    (by decide +kernel : ∀ l < 64, (∀ j < 4, bt l j = true) → l = 15 ∨ l = 31 ∨ l = 47 ∨ l = 63) l hl hlow
  have b4 : bt l 4 = true ↔ g 16 = true := l1 4 (by norm_num)
  have b5 : bt l 5 = true ↔ g 32 = true := l1 5 (by norm_num)
  have z0 := zsum g (fun s => cond (bg s) 0 0) fun s => by cases bg s <;> rfl
  have z1 := zsum g (fun _ => 0) fun _ => rfl
  have z2 := cnt_sum g bg 2
  have Y (q0 lam ex : ℕ) (hex : ∀ s < 64, g s = true → s ≠ ex) (h : rY l lam ex q0 = true) :
      (q0 : ℤ) + ∑ s ∈ range 64, (if g s = true then ((cond (bg s) lam 0 : ℕ) : ℤ) else 0) ≤ YY g rho := by
    rcases RY hg h0 (fun _ => 0) (fun s => cond (bg s) lam 0) l3 (fun _ => rfl) (fun _ => rfl) H0 (H1 ex hex) h with h | ⟨_, h, _⟩
    · rw [z1, add_zero] at h; exact h
    · exact absurd h Bool.false_ne_true
  have X0 (h : (rX l 0 0 2 fun _ => false) = true) : 2 ≤ 2 * ∑ j ∈ rho, EE g j := by
    rcases RX hg (fun s => cond (bg s) 0 0) l3 (fun _ => rfl) (fun _ => rfl) H0 H64 h with h | ⟨_, h, _⟩
    · rw [z0] at h; push_cast at h; linarith
    · exact absurd h Bool.false_ne_true
  have ne64 : ∀ s < 64, g s = true → s ≠ 64 := fun s hs' _ => by omega
  rcases hl4 with rfl | rfl | rfl | rfl
  · have n4 : ¬ g 16 = true := by rw [← b4]; decide +kernel
    have n5 : ¬ g 32 = true := by rw [← b5]; decide +kernel
    refine ⟨fun h => absurd h.1 n4, fun _ => ⟨X0 q8, ?_, fun h6 => ?_, fun h => absurd h (not_or.mpr ⟨n4, n5⟩)⟩⟩
    · have := Y 5 0 64 ne64 q9
      rw [z0] at this; push_cast at this; linarith
    · have := Y 6 0 6 (fun s _ h e => by rw [e, h6] at h; exact Bool.false_ne_true h) q10
      rw [z0] at this; push_cast at this; linarith
  · have n5 : ¬ g 32 = true := by rw [← b5]; decide +kernel
    have := Y 10 0 64 ne64 q6
    rw [z0] at this; push_cast at this
    exact ⟨fun h => absurd h.2 n5, fun _ => ⟨X0 q4, by linarith, fun _ => by linarith, fun _ => by linarith⟩⟩
  · have n4 : ¬ g 16 = true := by rw [← b4]; decide +kernel
    have := Y 10 0 64 ne64 q7
    rw [z0] at this; push_cast at this
    exact ⟨fun h => absurd h.1 n4, fun _ => ⟨X0 q5, by linarith, fun _ => by linarith, fun _ => by linarith⟩⟩
  · have y4 : g 16 = true := b4.mp (by decide +kernel)
    have y5 : g 32 = true := b5.mp (by decide +kernel)
    refine ⟨fun _ => ⟨fun hx => ?_, ?_, ?_⟩, fun h => absurd ⟨y4, y5⟩ h⟩
    · rcases RX hg (fun s => cond (bg s) 2 0) l3 (fun _ => rfl) (fun _ => rfl) H0 H64 q1 with h | ⟨M, h, h'⟩
      · rw [z2] at h; push_cast at h; linarith
      · exfalso
        have h1 : ∑ j ∈ range 6, EE g j < 0 := by
          rw [EE_sum h']
          rw [lfX, Nat.blt_eq] at h
          have : (6 * (tot M : ℤ)) < 2 * sin M := by exact_mod_cast h
          linarith
        have hrho : rho = range 6 := by
          refine eq_of_subset_of_card_le hg.sub ?_
          rw [card_range]; exact l3
        rw [hrho] at hx
        linarith
    · have := Y 7 2 64 ne64 q2
      rw [z2] at this; push_cast at this; linarith
    · have := Y 14 0 64 ne64 q3
      rw [z0] at this; push_cast at this; linarith

private def mI (g : ℕ → Bool) (k : ℕ) : ℕ := cnt g (mb k)
private def ex3m (g : ℕ → Bool) : ℕ := (mI g 3 - 1) + (mI g 4 - 1) + (mI g 5 - 1)

private theorem mi_eq {g : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, g s = bt M s) (k : ℕ) : mi M k = mI g k := by
  have := fold_sum (fun s => bt M s && mb k s) (fun _ => 1) _ (range_nd 64)
  rw [range_fin] at this
  rw [mi, this, mI, cnt, card_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]
  exact if_congr (by rw [Bool.and_eq_true]) rfl rfl

private theorem lfQ_sound {g : ℕ → Bool} {rho M q} (hg : Cod g rho) (h0 : 0 ∈ rho) (hrho : 6 ≤ rho.card)
    (h : ∀ s < 64, g s = bt M s) (hq : lfQ q M = true) : (q : ℤ) ≤ YY g rho + 6 * (ex3m g : ℤ) := by
  have a1 := fold_sum (bt M) (fun s => 12 + 2 * pc (Nat.land s 1)) _ (range_nd 64)
  have a2 := fold_sum (bt M) (fun s => 1 + 4 * pc s) _ (range_nd 64)
  rw [range_fin] at a1 a2
  change yp M = _ at a1
  change yn M = _ at a2
  have hq' := ble_iff.mp hq
  rw [mi_eq h, mi_eq h, mi_eq h] at hq'
  change q + yn M ≤ yp M + 6 * ex3m g at hq'
  have hq2 : (q : ℤ) + (yn M : ℤ) ≤ yp M + 6 * (ex3m g : ℤ) := by exact_mod_cast hq'
  have : (yp M : ℤ) - yn M ≤ YY g rho := by
    rw [YW hg h0, WW, a1, a2, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [h s (mem_range.mp hs), pc1]
    have : (6 : ℤ) ≤ rho.card := by exact_mod_cast hrho
    split_ifs
    · push_cast; linarith
    · simp
  linarith

/-- The second set of the exceptional pair: points `c, x, y, u, v, w`. -/
private theorem qstc {g rho} (hg : Cod g rho) (h4 : range 3 ⊆ rho) (hs : ∀ j < 3, g (2 ^ j) = true)
    (hc : ∀ s < 8, bt s 0 = true → g s = true) :
    (g 6 = true → (¬ (g 8 = true ∧ g 16 = true ∧ g 32 = true) → 0 ≤ YY g rho) ∧ 
      (g 8 = true → g 16 = true → g 32 = true → 8 ≤ YY g rho + 6 * (ex3m g : ℤ))) ∧
    (g 6 = false → (∀ s < 64, g s = true → Nat.land s 7 ≠ 6) → 3 ≤ YY g rho ∧
      (g 8 = true ∨ g 16 = true ∨ g 32 = true → 6 ≤ YY g rho) ∧
      (g 8 = true ∧ g 16 = true ∨ g 8 = true ∧ g 32 = true ∨ g 16 = true ∧ g 32 = true → 12 ≤ YY g rho)) := by
  obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
  have h0 : 0 ∈ rho := h4 (by simp)
  have hlow : ∀ j < 3, bt l j = true := fun j hj => (l1 j (by omega)).mpr (hs j hj)
  have H0 : ∀ e, (e = true → g 6 = true) → ∀ s < 64, okA2 l e s = true → g s = true := by
    intro e he s hs' h
    rw [okA2] at h
    cases e1 : Nat.beq (Nat.land s l) s with
    | false => rw [e1] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [e1] at h
      cases e2 : Nat.ble (pc s) 1 with
      | true => exact sing_of hg.zero l1 s hs' (ble_iff.mp e2) (beq_iff'.mp e1)
      | false =>
        rw [e2] at h
        cases e3 : Nat.blt s 8 with
        | false => rw [e3] at h; exact absurd h Bool.false_ne_true
        | true =>
          rw [e3] at h
          have h8 : s < 8 := by rwa [Nat.blt_eq] at e3
          cases e4 : bt s 0 with
          | true => exact hc s h8 e4
          | false =>
            rw [e4] at h
            have : s = 6 := (by decide +kernel : ∀ s < 8, Nat.ble (pc s) 1 = false → bt s 0 = false → s = 6) s h8 e2 e4
            rw [this]; exact he h
  have H1 : ∀ e, (e = false → ∀ s < 64, g s = true → Nat.land s 7 ≠ 6) → ∀ s < 64, g s = true →
      okA2 l e s = true ∨ okB2 l e s = true := by
    intro e he s hs' h
    rw [okA2, okB2, beq_iff'.mpr (l2 s hs' h)]
    by_cases e2 : pc s ≤ 1
    · left; rw [ble_iff.mpr e2]; rfl
    have e2' : Nat.ble (pc s) 1 = false := by rw [← Bool.not_eq_true, ble_iff]; exact e2
    rw [e2', ble_iff.mpr (show 2 ≤ pc s by omega)]
    cases e3 : Nat.blt s 8 with
    | true =>
      left
      cases e4 : bt s 0 with
      | true => rfl
      | false =>
        have h8 : s < 8 := by rwa [Nat.blt_eq] at e3
        have h6 : s = 6 := (by decide +kernel : ∀ s < 8, Nat.ble (pc s) 1 = false → bt s 0 = false → s = 6) s h8 e2' e4
        cases e with
        | true => rfl
        | false => exact absurd (by rw [h6]; decide +kernel) (he rfl s hs' h)
    | false =>
      right
      cases e with
      | true => rfl
      | false =>
        have : Nat.beq (Nat.land s 7) 6 = false := by rw [← Bool.not_eq_true, beq_iff']; exact he rfl s hs' h
        change (!Nat.beq (Nat.land s 7) 6) = true
        rw [this]; rfl
  have z1 := zsum g (fun _ => 0) fun _ => rfl
  have Y (e : Bool) (q0 : ℕ) (a1 : e = true → g 6 = true) (a2 : e = false → ∀ s < 64, g s = true → Nat.land s 7 ≠ 6)
      (h : (rQ l e q0 fun _ => false) = true) : (q0 : ℤ) ≤ YY g rho := by
    rcases RY hg h0 (fun _ => 0) (fun _ => 0) l3 (fun _ => rfl) (fun _ => rfl) (H0 e a1) (H1 e a2) h with h | ⟨_, h, _⟩
    · rw [z1] at h; linarith
    · exact absurd h Bool.false_ne_true
  have b3 : bt l 3 = true ↔ g 8 = true := l1 3 (by norm_num)
  have b4 : bt l 4 = true ↔ g 16 = true := l1 4 (by norm_num)
  have b5 : bt l 5 = true ↔ g 32 = true := l1 5 (by norm_num)
  rw [← b3, ← b4, ← b5]
  have hl' : l ∈ [7, 15, 23, 39, 31, 47, 55] ∨ l = 63 :=
    (by decide +kernel : ∀ l < 64, (∀ j < 3, bt l j = true) → l ∈ [7, 15, 23, 39, 31, 47, 55] ∨ l = 63) l hl hlow
  constructor
  · intro h6
    constructor
    · intro hn
      rcases hl' with h | rfl
      · have := Y true 0 (fun _ => h6) (fun h => Bool.noConfusion h) (List.all_eq_true.mp q12 l h)
        simpa using this
      · exact absurd (by decide +kernel) hn
    · intro a3 a4 a5
      have : l = 63 := (by decide +kernel : ∀ l < 64, (∀ j < 3, bt l j = true) → bt l 3 = true → bt l 4 = true →
        bt l 5 = true → l = 63) l hl hlow a3 a4 a5
      subst this
      have p6 : pc 63 = 6 := by decide +kernel
      rcases RY hg h0 c3 (fun _ => 0) l3 (fun s => by rw [p6]) (fun _ => rfl) (H0 true fun _ => h6)
        (H1 true fun h => Bool.noConfusion h) q11 with h | ⟨M, h, h'⟩
      · have e : ∑ s ∈ range 64, (if g s = true then (c3 s : ℤ) else 0) = 3 * (mI g 3 : ℤ) + 3 * mI g 4 + 3 * mI g 5 := by
          have e1 := cnt_sum g (mb 3) 3
          have e2 := cnt_sum g (mb 4) 3
          have e3 := cnt_sum g (mb 5) 3
          push_cast at e1 e2 e3
          rw [mI, mI, mI, ← e1, ← e2, ← e3, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun s _ => ?_
          rw [c3]
          split_ifs
          · push_cast; ring
          · simp
        rw [z1, e] at h
        push_cast at h
        rw [ex3m]
        omega
      · exact lfQ_sound hg h0 (p6 ▸ l3) h' h
  · intro h6 hn
    have Z (q0 : ℕ) := Y false q0 (fun h => Bool.noConfusion h) (fun _ => hn)
    have key : l = 7 ∨ l ∈ [15, 23, 39] ∨ l ∈ [31, 47, 55, 63] := 
      (by decide +kernel : ∀ l < 64, (∀ j < 3, bt l j = true) → l = 7 ∨ l ∈ [15, 23, 39] ∨ l ∈ [31, 47, 55, 63]) l hl hlow
    rcases key with rfl | h | h
    · have := Z 3 q13
      refine ⟨by simpa using this, fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel)⟩
    · have := Z 6 (List.all_eq_true.mp q14 l h)
      push_cast at this
      refine ⟨by linarith, fun _ => this, fun h' => absurd h' ?_⟩
      exact (by decide +kernel : ∀ l ∈ [15, 23, 39], ¬ (bt l 3 = true ∧ bt l 4 = true ∨ bt l 3 = true ∧ bt l 5 = true ∨
        bt l 4 = true ∧ bt l 5 = true)) l h
    · have := Z 12 (List.all_eq_true.mp q15 l h)
      push_cast at this
      exact ⟨by linarith, fun _ => by linarith, fun _ => this⟩

/-- A negative set with a centre in the first place. -/
private theorem negc {b rho} (hb : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) (h7 : b 7 = true) (h11 : b 11 = true)
    (h13 : b 13 = true) : (∀ j < 6, EE b j < 0 ↔ j = 0) ∧ (∀ s < 64, b s = true → bt s 0 = false → pc s ≤ 2) ∧
      -6 ≤ ∑ j ∈ rho, EE b j ∧ ((∃ s < 64, b s = true ∧ bt s 0 = false ∧ 2 ≤ pc s) → -4 ≤ ∑ j ∈ rho, EE b j) := by
  obtain ⟨M, hM, h⟩ := classify hb hneg
  obtain ⟨F1, F2, F3, F4⟩ := facts hM h
  have fa := (q16' hM).1
  have hrho : rho = range 6 := by
    refine Finset.Subset.antisymm hb.sub fun j hj => ?_
    by_contra hc
    have hj' := mem_range.mp hj
    exact hb.dead j hj' hc (2 ^ j) (by interval_cases j <;> norm_num) (F2 j hj') (bt_pow' j hj')
  rw [h 7 (by norm_num)] at h7
  rw [h 11 (by norm_num)] at h11
  rw [h 13 (by norm_num)] at h13
  simp only [fA, h7, h11, h13, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff',
    ble_iff] at fa
  obtain ⟨a1, a2, a3⟩ := fa
  have ncs : ∀ k, nc M k = true → ∀ s < 64, b s = true → bt s 0 = false → pc s ≤ k := by
    intro k hk s hs h1 h2
    have := List.all_eq_true.mp hk s (List.mem_range.mpr hs)
    rw [← h s hs, h1, h2] at this
    exact ble_iff.mp (by simpa using this)
  refine ⟨fun j hj => ?_, ncs 2 a2, ?_, ?_⟩
  · have z := (zm_spec M 6 le_rfl).2 j
    rw [a1] at z
    rw [← ng_iff h]
    have : bt 1 j = true ↔ j = 0 := (by decide +kernel : ∀ j < 6, bt 1 j = true ↔ j = 0) j hj
    exact ⟨fun a => this.mp (z.mpr ⟨hj, a⟩), fun a => (z.mp (this.mpr a)).2⟩
  · rw [hrho]
    have : (0 : ℤ) ≤ (xx M : ℕ) := Int.natCast_nonneg _
    linarith
  · rintro ⟨s, hs, k1, k2, k3⟩
    rcases a3 with a3 | a3
    · have := ncs 1 a3 s hs k1 k2
      omega
    · rw [hrho]
      have : (2 : ℤ) ≤ (xx M : ℕ) := by exact_mod_cast a3
      linarith

/-- The first set of the exceptional pair. -/
private theorem firstc {b rho} (hb : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) (h7 : b 7 = true) (h3 : b 3 = true)
    (h5 : b 5 = true) (h0 : EE b 0 < 0) : (∀ s < 64, bt s 0 = true → pc s ≤ 4 → b s = true) ∧
      (b 6 = true → EE b 1 ≤ 8 ∧ EE b 2 ≤ 8) := by
  obtain ⟨M, hM, h⟩ := classify hb hneg
  obtain ⟨-, fb, -, -, fe, -, -⟩ := q16' hM
  have n0 := (ng_iff h 0).mpr h0
  rw [h 7 (by norm_num)] at h7
  rw [h 3 (by norm_num)] at h3
  rw [h 5 (by norm_num)] at h5
  constructor
  · intro s hs h1 h2
    simp only [fB, h7, h3, h5, n0, Bool.and_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at fb
    have := fb s hs
    rw [h1, ble_iff.mpr h2] at this
    rw [h s hs]
    simpa using this
  · intro h6
    rw [h 6 (by norm_num)] at h6
    simp only [fE, h7, h3, h5, h6, n0, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, ble_iff] at fe
    rw [EE_eq h, EE_eq h]
    have e1 : (tot M : ℤ) ≤ 8 + 2 * inn M 1 := by exact_mod_cast fe.1
    have e2 : (tot M : ℤ) ≤ 8 + 2 * inn M 2 := by exact_mod_cast fe.2
    constructor <;> linarith

/-- The second set of the exceptional pair, with negative total. -/
private theorem secondc {g rho} (hg : Cod g rho) (hneg : ∑ j ∈ rho, EE g j < 0) (h7 : g 7 = true) (h3 : g 3 = true)
    (h5 : g 5 = true) : g 8 = true ∧ g 16 = true ∧ g 32 = true ∧ (g 6 = false → ∀ j < 6, EE g j < 0 ↔ j = 0) ∧
      (g 6 = true → (∀ j < 6, EE g j < 0 ↔ j = 0) ∧ 8 ≤ YY g rho + 6 * (ex3m g : ℤ) ∨
        ((∀ j < 6, EE g j < 0 ↔ j = 1) ∨ ∀ j < 6, EE g j < 0 ↔ j = 2) ∧ 16 ≤ YY g rho + 6 * (ex3m g : ℤ)) := by
  obtain ⟨M, hM, h⟩ := classify hg hneg
  obtain ⟨F1, F2, F3, F4⟩ := facts hM h
  obtain ⟨-, -, fc, fd, -, -, -⟩ := q16' hM
  have hrho : rho = range 6 := by
    refine Finset.Subset.antisymm hg.sub fun j hj => ?_
    by_contra hc
    have hj' := mem_range.mp hj
    exact hg.dead j hj' hc (2 ^ j) (by interval_cases j <;> norm_num) (F2 j hj') (bt_pow' j hj')
  have hz : ∀ i < 6, zm M 6 = 2 ^ i → ∀ j < 6, EE g j < 0 ↔ j = i := by
    intro i hi e j hj
    have z := (zm_spec M 6 le_rfl).2 j
    rw [e] at z
    rw [← ng_iff h]
    exact ⟨fun a => bt_pow i hi j hj (z.mpr ⟨hj, a⟩), fun a => (z.mp (a ▸ bt_pow' i hi)).2⟩
  rw [h 7 (by norm_num)] at h7
  rw [h 3 (by norm_num)] at h3
  rw [h 5 (by norm_num)] at h5
  refine ⟨F2 3 (by norm_num), F2 4 (by norm_num), F2 5 (by norm_num), fun h6 => ?_, fun h6 => ?_⟩
  · rw [h 6 (by norm_num)] at h6
    simp only [fC, h7, h3, h5, h6, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff'] at fc
    exact hz 0 (by norm_num) fc
  · rw [h 6 (by norm_num)] at h6
    simp only [fD, h7, h3, h5, h6, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff'] at fd
    have h0 : 0 ∈ rho := by rw [hrho]; simp
    have hc : 6 ≤ rho.card := by rw [hrho]; simp
    rcases fd with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hz 0 (by norm_num) a, lfQ_sound hg h0 hc h b⟩
    · exact Or.inr ⟨a.imp (hz 1 (by norm_num)) (hz 2 (by norm_num)), lfQ_sound hg h0 hc h b⟩

section Points


variable {α : Type*} [DecidableEq α]

/-- The hypotheses on the family and on the representatives of the atoms. -/
private structure Fam (D : Finset (Finset α)) (R : Finset α) : Prop where
  zero : ∅ ∈ D
  cl : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D
  atom : ∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V
  rep : ∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T
  uni : ∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s

private def ee (D : Finset (Finset α)) (Q : Finset α) (k : α) : ℤ :=
  ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)

private def xs (D : Finset (Finset α)) (R Q : Finset α) : ℤ := ∑ k ∈ Q.filter (· ∈ R), ee D Q k

private def emb (f : ℕ → α) (s : ℕ) : Finset α := ((range 6).filter fun j => bt s j = true).image f

private def code (D : Finset (Finset α)) (R Q : Finset α) (f : ℕ → α) (s : ℕ) : Bool :=
  decide (∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s)

/-- `f` lists the six points of `Q`. -/
private structure En (Q : Finset α) (f : ℕ → α) : Prop where
  inj : ∀ i < 6, ∀ j < 6, f i = f j → i = j
  img : (range 6).image f = Q

private theorem En.mem {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) : f j ∈ Q := by
  rw [← h.img]; exact mem_image_of_mem f (mem_range.mpr hj)

private theorem En.ex {Q : Finset α} {f} (h : En Q f) {k} (hk : k ∈ Q) : ∃ j < 6, f j = k := by
  rw [← h.img] at hk
  obtain ⟨j, hj, e⟩ := mem_image.mp hk
  exact ⟨j, mem_range.mp hj, e⟩

private theorem En.mem_emb {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) (s : ℕ) :
    f j ∈ emb f s ↔ bt s j = true := by
  constructor
  · intro h'
    obtain ⟨i, hi, e⟩ := mem_image.mp h'
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rwa [← h.inj i (mem_range.mp h1) j hj e]
  · exact fun h' => mem_image_of_mem f (mem_filter.mpr ⟨mem_range.mpr hj, h'⟩)

private theorem En.emb_sub {Q : Finset α} {f} (h : En Q f) (s : ℕ) : emb f s ⊆ Q := by
  rw [← h.img]; exact image_subset_image (filter_subset _ _)

private theorem bt_land (s t j : ℕ) : bt (Nat.land s t) j = true ↔ bt s j = true ∧ bt t j = true := by
  rw [bt_iff, bt_iff, bt_iff]
  change ((s &&& t).testBit j) = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

private theorem En.ext {Q : Finset α} {f} (h : En Q f) {A B : Finset α} (hA : A ⊆ Q) (hB : B ⊆ Q)
    (H : ∀ j < 6, f j ∈ A ↔ f j ∈ B) : A = B := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hA hk)
    exact (H j hj).mp hk
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hB hk)
    exact (H j hj).mpr hk

private theorem En.emb_land {Q : Finset α} {f} (h : En Q f) (s t : ℕ) :
    emb f (Nat.land s t) = emb f s ∩ emb f t := by
  refine h.ext (h.emb_sub _) (inter_subset_left.trans (h.emb_sub _)) fun j hj => ?_
  rw [mem_inter, h.mem_emb hj, h.mem_emb hj, h.mem_emb hj, bt_land]

private theorem En.emb_surj {Q : Finset α} {f} (h : En Q f) {S : Finset α} (hS : S ⊆ Q) :
    ∃ s < 64, emb f s = S := by
  obtain ⟨h1, h2⟩ := zz_spec (fun j => decide (f j ∈ S)) 6 le_rfl
  refine ⟨_, by simpa using h1, h.ext (h.emb_sub _) hS fun j hj => ?_⟩
  rw [h.mem_emb hj, h2]
  simp [hj]

private theorem En.emb_inj {Q : Finset α} {f} (h : En Q f) {s t : ℕ} (hs : s < 64) (ht : t < 64)
    (e : emb f s = emb f t) : s = t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 6
  · rw [Bool.eq_iff_iff, ← bt_iff, ← bt_iff, ← h.mem_emb hj, ← h.mem_emb hj, e]
  · have h64 : 64 ≤ 2 ^ j := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem code_iff {D : Finset (Finset α)} {R Q : Finset α} {f} {s : ℕ} :
    code D R Q f s = true ↔ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s := decide_eq_true_iff

private theorem Fam.trace {D : Finset (Finset α)} {R} (F : Fam D R) {S T} (hS : S ∈ D) (hT : T ∈ D)
    (e : S ∩ R = T ∩ R) : S = T := by
  ext k
  obtain ⟨r, hr, h⟩ := F.rep k
  rw [h S hS, h T hT]
  have : r ∈ S ∩ R ↔ r ∈ T ∩ R := by rw [e]
  simpa [hr] using this

private theorem Fam.sing {D : Finset (Finset α)} {R} (F : Fam D R) {k} (hk : {k} ∈ D) : k ∈ R := by
  obtain ⟨r, hr, h⟩ := F.rep k
  have := (h _ hk).mp (mem_singleton_self k)
  rwa [mem_singleton.mp this] at hr

private theorem code_cod {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    Cod (code D R Q f) ((range 6).filter fun j => f j ∈ R) := by
  refine ⟨?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨S, h1, h2, h3⟩ := code_iff.mp hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp ht
    refine code_iff.mpr ⟨S ∩ T, F.cl S h1 T k1, inter_subset_left.trans h2, ?_⟩
    rw [h.emb_land, ← h3, ← k3]
    ext k; simp only [mem_inter]; tauto
  · refine code_iff.mpr ⟨∅, F.zero, empty_subset _, ?_⟩
    rw [empty_inter]
    refine h.ext (empty_subset _) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, bt_iff]; simp
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h1
    obtain ⟨V, hV, hk, hVm⟩ := F.atom (f j)
    have hsub : ∀ T ∈ D, f j ∈ T → V ⊆ T := fun T hT hjT => by
      have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f j, mem_inter.mpr ⟨hk, hjT⟩⟩
      exact this ▸ inter_subset_right
    by_cases hVQ : V ⊆ Q
    · left
      refine code_iff.mpr ⟨V, hV, hVQ, h.ext (inter_subset_left.trans hVQ) (h.emb_sub _) fun i hi => ?_⟩
      rw [h.mem_emb hi]
      constructor
      · intro hiV
        obtain ⟨a, b⟩ := mem_inter.mp hiV
        have : f i = f j := F.uni _ b _ h2 fun T hT => by
          constructor
          · intro hiT
            have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f i, mem_inter.mpr ⟨a, hiT⟩⟩
            exact (mem_inter.mp (this.symm ▸ hk)).2
          · exact fun hjT => hsub T hT hjT a
        rw [h.inj i hi j hj' this]
        exact bt_pow' j hj'
      · intro hb
        rw [bt_pow j hj' i hi hb]
        exact mem_inter.mpr ⟨hk, h2⟩
    · right
      intro s _ hs hbs
      obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
      have := (h.mem_emb hj' s).mpr hbs
      rw [← k3] at this
      exact hVQ ((hsub T k1 (mem_inter.mp this).1).trans k2)
  · intro j hj hjr s _ hs hbs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have := (h.mem_emb hj s).mpr hbs
    rw [← k3] at this
    exact hjr (mem_filter.mpr ⟨mem_range.mpr hj, (mem_inter.mp this).2⟩)

private theorem ee_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) {j : ℕ}
    (hj : j < 6) (hjR : f j ∈ R) : ee D Q (f j) = EE (code D R Q f) j := by
  have h1 : ee D Q (f j) = ∑ T ∈ D.filter (· ⊆ Q), if f j ∈ T then (-1 : ℤ) else 1 := by
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  rw [h1, EE, ← sum_filter]
  symm
  have ex : ∀ s ∈ (range 64).filter (fun s => code D R Q f s = true), ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s :=
    fun s hs => code_iff.mp (mem_filter.mp hs).2
  choose! t ht using ex
  refine sum_bij (fun s _ => t s) (fun s hs => ?_) (fun s hs s' hs' e => ?_) (fun T hT => ?_) (fun s hs => ?_)
  · exact mem_filter.mpr ⟨(ht s hs).1, (ht s hs).2.1⟩
  · refine h.emb_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hs').1) ?_
    rw [← (ht s hs).2.2, ← (ht s' hs').2.2]
    exact congrArg (· ∩ R) e
  · obtain ⟨h2, h3⟩ := mem_filter.mp hT
    obtain ⟨s, hs, e⟩ := h.emb_surj (inter_subset_left.trans h3 : T ∩ R ⊆ Q)
    have hm : s ∈ (range 64).filter (fun s => code D R Q f s = true) :=
      mem_filter.mpr ⟨mem_range.mpr hs, code_iff.mpr ⟨T, h2, h3, e.symm⟩⟩
    exact ⟨s, hm, F.trace (ht s hm).1 h2 ((ht s hm).2.2.trans e)⟩
  · refine if_congr ?_ rfl rfl
    rw [← h.mem_emb hj, ← (ht s hs).2.2, mem_inter]
    simp [hjR]

private theorem En.sum {R Q : Finset α} {f} (h : En Q f) (G : α → ℤ) :
    ∑ k ∈ Q.filter (· ∈ R), G k = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), G (f j) := by
  have e : Q.filter (· ∈ R) = ((range 6).filter (fun j => f j ∈ R)).image f := by
    rw [← h.img, filter_image]
  rw [e, sum_image]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

private theorem xs_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    xs D R Q = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), EE (code D R Q f) j := by
  rw [xs, h.sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hj
  exact ee_code F h (mem_range.mp h1) h2

/-- A set with negative total contains only points that are members of `D`, and it is a member. -/
private theorem full {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f)
    (hx : xs D R Q < 0) : (∀ k ∈ Q, {k} ∈ D) ∧ Q ⊆ R ∧ Q ∈ D := by
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  obtain ⟨F1, F2, _, _⟩ := facts hM hb
  have hR : Q ⊆ R := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, _, _, k3⟩ := code_iff.mp (F2 j hj)
    have := (h.mem_emb hj _).mpr (bt_pow' j hj)
    rw [← k3] at this
    exact (mem_inter.mp this).2
  refine ⟨fun k hk => ?_, hR, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp (F2 j hj)
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = {f j} := by
      rw [k3]
      refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
      rw [h.mem_emb hi, mem_singleton]
      exact ⟨fun hb => by rw [bt_pow j hj i hi hb], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
    exact this ▸ k1
  · obtain ⟨T, k1, k2, k3⟩ := code_iff.mp F1
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = Q := by
      rw [k3]
      refine h.ext (h.emb_sub _) (Finset.Subset.refl _) fun i hi => ?_
      rw [h.mem_emb hi]
      exact ⟨fun _ => h.mem hi, fun _ => (by decide +kernel : ∀ i < 6, bt 63 i = true) i hi⟩
    exact this ▸ k1

/-- On live points the code is membership. -/
private theorem code_live {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) {s : ℕ}
    (hl : ∀ k ∈ emb f s, {k} ∈ D) (hQ : emb f s ⊆ Q) : code D R Q f s = true ↔ emb f s ∈ D := by
  have hR : emb f s ⊆ R := fun k hk => F.sing (hl k hk)
  constructor
  · intro hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have : T = emb f s := by
      refine Finset.Subset.antisymm (fun t ht => ?_) (k3 ▸ inter_subset_left)
      obtain ⟨r, hr, h⟩ := F.rep t
      have h1 : r ∈ emb f s := k3 ▸ mem_inter.mpr ⟨(h T k1).mp ht, hr⟩
      have := (h _ (hl r h1)).mpr (mem_singleton_self r)
      rw [mem_singleton.mp this]; exact h1
    exact this ▸ k1
  · exact fun hs => code_iff.mpr ⟨_, hs, hQ, inter_eq_left.mpr hR⟩

private theorem ee_nonneg {D : Finset (Finset α)} {Q : Finset α} {k} (hk : k ∉ Q) : 0 ≤ ee D Q k := by
  rw [ee, (filter_eq_empty_iff (s := D) (p := fun T => T ⊆ Q ∧ k ∈ T)).mpr fun T _ h => hk (h.1 h.2)]
  simp


private def uu (D : Finset (Finset α)) (R Q : Finset α) (k : α) : ℤ := if xs D R Q < 0 ∧ ee D Q k < 0 then 1 else 2

private def GG (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) : ℤ :=
  ∑ k ∈ q.1.filter (· ∈ R), uu D R q.2 k * ee D q.1 k

private theorem GG_two {D : Finset (Finset α)} {R : Finset α} {q : Finset α × Finset α} (h : ¬ xs D R q.2 < 0) :
    GG D R q = 2 * xs D R q.1 := by
  rw [GG, xs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [uu, if_neg fun h' => h h'.1]

private theorem listing (S : Finset α) (x : α) : ∃ a : ℕ → α, (∀ i < S.card, ∀ j < S.card, a i = a j → i = j) ∧
    (∀ i < S.card, a i ∈ S) ∧ ∀ k ∈ S, ∃ i < S.card, a i = k := by
  refine ⟨fun i => if h : i < S.card then (S.equivFin.symm ⟨i, h⟩ : α) else x, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [hi, hj, dif_pos] at e
    have := S.equivFin.symm.injective (Subtype.ext e)
    exact congrArg Fin.val this
  · intro i hi
    simp only [hi, dif_pos]
    exact (S.equivFin.symm ⟨i, hi⟩).2
  · intro k hk
    refine ⟨S.equivFin ⟨k, hk⟩, (S.equivFin ⟨k, hk⟩).2, ?_⟩
    simp

private theorem listing2 {I Q : Finset α} (hIQ : I ⊆ Q) (hQ : Q.card = 6) {a : ℕ → α}
    (h1 : ∀ i < I.card, ∀ j < I.card, a i = a j → i = j) (h2 : ∀ i < I.card, a i ∈ I)
    (h3 : ∀ k ∈ I, ∃ i < I.card, a i = k) :
    ∃ f : ℕ → α, En Q f ∧ (∀ j < I.card, f j = a j) ∧ ∀ j < 6, I.card ≤ j → f j ∈ Q \ I := by
  obtain ⟨c, c1, c2, c3⟩ := listing (Q \ I) (a 0)
  have hc : (Q \ I).card = 6 - I.card := by rw [card_sdiff_of_subset hIQ, hQ]
  have hle : I.card ≤ 6 := hQ ▸ card_le_card hIQ
  rw [hc] at c1 c2 c3
  have f2 : ∀ j < 6, I.card ≤ j → (if j < I.card then a j else c (j - I.card)) ∈ Q \ I := by
    intro j hj hj'
    rw [if_neg (by omega)]
    exact c2 _ (by omega)
  refine ⟨fun j => if j < I.card then a j else c (j - I.card), ⟨?_, ?_⟩, fun j hj => if_pos hj, f2⟩
  · intro i hi j hj e
    by_cases hi' : i < I.card <;> by_cases hj' : j < I.card
    · simp only [hi', hj', if_true] at e; exact h1 i hi' j hj' e
    · exfalso
      have := f2 j hj (by omega)
      rw [← e, if_pos hi'] at this
      exact (mem_sdiff.mp this).2 (h2 i hi')
    · exfalso
      have := f2 i hi (by omega)
      rw [e, if_pos hj'] at this
      exact (mem_sdiff.mp this).2 (h2 j hj')
    · simp only [hi', hj', if_false] at e
      have := c1 _ (by omega) _ (by omega) e
      omega
  · ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      by_cases hj' : j < I.card
      · simp only [hj', if_true]; exact hIQ (h2 j hj')
      · exact (mem_sdiff.mp (f2 j (mem_range.mp hj) (by omega))).1
    · intro hk
      by_cases hkI : k ∈ I
      · obtain ⟨j, hj, e⟩ := h3 k hkI
        exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by simp only [hj, if_true]; exact e⟩
      · obtain ⟨j, hj, e⟩ := c3 k (mem_sdiff.mpr ⟨hk, hkI⟩)
        refine mem_image.mpr ⟨I.card + j, mem_range.mpr (by omega), ?_⟩
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact e


/-- A negative set has a centre: the members inside it without the centre have at most two points. -/
private theorem centre {D : Finset (Finset α)} {R N : Finset α} (F : Fam D R) (hN : N.card = 6) (hx : xs D R N < 0) :
    N ⊆ R ∧ N ∈ D ∧ (∀ k ∈ N, {k} ∈ D) ∧ -6 ≤ xs D R N ∧
      ∃ c ∈ N, ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2 := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset N) hN (a := fun _ => (card_pos.mp (by omega : 0 < N.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  have hx' := hx
  rw [xs_code F h] at hx'
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx'
  have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
    filter_true_of_mem fun j hj => hR (h.mem (mem_range.mp hj))
  refine ⟨hR, hND, hs, ?_, ?_⟩
  · have h3 := (facts hM hb).2.2.1
    rw [xs_code F h, hrho]
    have : (0 : ℤ) ≤ (xx M : ℕ) := Int.natCast_nonneg _
    linarith
  · obtain ⟨j, hj, hj'⟩ := kc M hM
    refine ⟨f j, h.mem hj, fun T hT hTN hc => ?_⟩
    obtain ⟨s, hs', e⟩ := h.emb_surj hTN
    have h1 : code D R N f s = true := by
      rw [code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s), e]; exact hT
    rw [hb s hs'] at h1
    have h2 : bt s j = false := by
      rw [← Bool.not_eq_true, ← h.mem_emb hj, e]; exact hc
    have h3 := hj' s hs' h1 h2
    rw [pc_card s hs'] at h3
    rw [← e]
    exact card_image_le.trans h3

private theorem xs_sum (D : Finset (Finset α)) (R Q : Finset α) :
    xs D R Q = ∑ T ∈ D.filter (· ⊆ Q), (((Q ∩ R).card : ℤ) - 2 * (T ∩ R).card) := by
  have h1 : ∀ k, ee D Q k = ∑ T ∈ D.filter (· ⊆ Q), if k ∈ T then (-1 : ℤ) else 1 := by
    intro k
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  simp only [xs, h1]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hTQ := (mem_filter.mp hT).2
  have h2 : ∑ k ∈ Q.filter (· ∈ R), (if k ∈ T then (-1 : ℤ) else 1) =
      ∑ k ∈ Q.filter (· ∈ R), (1 - 2 * (if k ∈ T then (1 : ℤ) else 0)) :=
    sum_congr rfl fun k _ => by split_ifs <;> norm_num
  have h3 : (Q.filter (· ∈ R)).filter (· ∈ T) = T ∩ R := by
    ext k
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hTQ h.1, h.2⟩, h.1⟩⟩
  rw [h2, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, h3, filter_mem_eq_inter]
  simp

end Points

section Points3
variable {α : Type*} [DecidableEq α]

/-- One negative set `N` and another set `N'` with the common points listed first. -/
private theorem pair_abs3 {D : Finset (Finset α)} {R N N' : Finset α} (F : Fam D R) {f f' : ℕ → α}
    (h : En N f) (h' : En N' f') (i : ℕ) (hi : i = 3) (hc : ∀ j < i, f' j = f j)
    (hI : ∀ j < 6, i ≤ j → f j ∉ N' ∧ f' j ∉ N) (hx : xs D R N < 0) :
    0 ≤ GG D R (N, N') + GG D R (N', N) ∨
      ∃ j < 3, ee D N (f j) < 0 ∧ ∀ s < 8, bt s j = true → code D R N f s = true := by
  obtain ⟨hs', hR, hN⟩ := full F h hx
  have hi6 : i ≤ 6 := by omega
  have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
    filter_true_of_mem fun j hj => hR (h.mem (mem_range.mp hj))
  have cb := code_cod F h
  rw [hrho] at cb
  have hneg := hx
  rw [xs_code F h, hrho] at hneg
  have cg := code_cod F h'
  have hle : ∀ j < i, f j ∈ N' ∧ f' j ∈ N := fun j hj =>
    ⟨hc j hj ▸ h'.mem (by omega), (hc j hj).symm ▸ h.mem (by omega)⟩
  have hlow : ∀ s < 2 ^ i, ∀ j, bt s j = true → j < i := by
    intro s hs j hj
    by_contra hc'
    rw [bt_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact Bool.false_ne_true hj
  have hemb : ∀ s < 2 ^ i, emb f' s = emb f s := by
    intro s hs
    refine image_congr fun j hj => ?_
    exact hc j (hlow s hs j (mem_filter.mp (mem_coe.mp hj)).2)
  have h1 : ∀ s < 2 ^ i, code D R N' f' s = code D R N f s := by
    intro s hs
    have e := hemb s hs
    have hl : ∀ k ∈ emb f s, {k} ∈ D := fun k hk => hs' k (h.emb_sub s hk)
    rw [Bool.eq_iff_iff, code_live F hl (h.emb_sub s), code_live F (e ▸ hl) (h'.emb_sub s), e]
  have h2 : ∀ s < 64, code D R N' f' s = true → code D R N f (Nat.land s (2 ^ i - 1)) = true := by
    intro s _ hs2
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs2
    refine code_iff.mpr ⟨T ∩ N, F.cl T k1 N hN, inter_subset_right, ?_⟩
    refine h.ext (inter_subset_left.trans inter_subset_right) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, bt_land, bt_iff _ j, bt_iff _ j, Nat.testBit_two_pow_sub_one, decide_eq_true_iff, ← bt_iff]
    by_cases hji : j < i
    · rw [← h'.mem_emb hj, ← k3, hc j hji]
      simp only [mem_inter, h.mem hj, hji, and_true]
    · refine iff_of_false (fun a => ?_) fun a => hji a.2
      exact (hI j hj (by omega)).1 (k2 (mem_inter.mp (mem_inter.mp a).1).1)
  have g1 : GG D R (N, N') = ∑ j ∈ range 6,
      (if (∑ k ∈ (range 6).filter (fun j => f' j ∈ R), EE (code D R N' f') k < 0 ∧ EE (code D R N' f') j < 0) ∧ j < i
        then (1 : ℤ) else 2) * EE (code D R N f) j := by
    rw [GG, h.sum, hrho]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [ee_code F h hj' (hR (h.mem hj')), uu, xs_code F h']
    congr 1
    by_cases hji : j < i
    · have : f' j ∈ R := (hc j hji).symm ▸ hR (h.mem hj')
      rw [← ee_code F h' hj' this, hc j hji]
      exact if_congr (by simp [hji]) rfl rfl
    · rw [if_neg fun a => not_lt.mpr (ee_nonneg (hI j hj' (by omega)).1) a.2, if_neg fun a => hji a.2]
  have g2 : GG D R (N', N) = ∑ j ∈ (range 6).filter (fun j => f' j ∈ R),
      (if EE (code D R N f) j < 0 ∧ j < i then (1 : ℤ) else 2) * EE (code D R N' f') j := by
    rw [GG, h'.sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj1
    change uu D R N (f' j) * ee D N' (f' j) = _
    rw [ee_code F h' hj' hj2, uu]
    congr 1
    by_cases hji : j < i
    · rw [← ee_code F h hj' (hR (h.mem hj')), hc j hji]
      exact if_congr (by simp [hji, hx]) rfl rfl
    · rw [if_neg fun a => not_lt.mpr (ee_nonneg (hI j hj' (by omega)).2) a.2, if_neg fun a => hji a.2]
  rw [g1, g2]
  subst hi
  refine (pair3 cb hneg cg (fun j hj => ?_) h1 h2).imp_right ?_
  · have hj' := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (hc j hj').symm ▸ hR (h.mem (by omega))⟩
  · rintro ⟨j, hj, k1, k2⟩
    exact ⟨j, hj, by rwa [ee_code F h (by omega) (hR (h.mem (by omega)))], k2⟩

private def HH (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) : ℤ := GG D R q + GG D R q.swap

private theorem HH_neg {D : Finset (Finset α)} {R : Finset α} {q : Finset α × Finset α} (h : HH D R q < 0) :
    xs D R q.1 < 0 ∨ xs D R q.2 < 0 := by
  by_contra hc
  push Not at hc
  have h1 := GG_two (D := D) (R := R) (q := q) (not_lt.mpr hc.2)
  have h2 := GG_two (D := D) (R := R) (q := q.swap) (not_lt.mpr hc.1)
  rw [HH, h1, h2] at h
  have := hc.1
  have := hc.2
  simp only [Prod.fst_swap] at h
  linarith

private theorem HH_swap (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) :
    HH D R q.swap = HH D R q := by
  rw [HH, HH, Prod.swap_swap, add_comm]


private def ix (i j k n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else if n = 3 then i else if n = 4 then j else k
private def en (h : ℕ → α) (i j k n : ℕ) : α := h (ix i j k n)
private def Sx (h : ℕ → α) (i j k : ℕ) : Finset α := (range 6).image (en h i j k)

private theorem card_emb {Q : Finset α} {f} (h : En Q f) {s : ℕ} (hs : s < 64) : (emb f s).card = pc s := by
  rw [pc_card s hs, emb, card_image_of_injOn]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp (mem_coe.mp hi)).1) j (mem_range.mp (mem_filter.mp (mem_coe.mp hj)).1) e

private theorem emb_pow {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) : emb f (2 ^ j) = {f j} := by
  refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
  rw [h.mem_emb hi, mem_singleton]
  exact ⟨fun hb => by rw [bt_pow j hj i hi hb], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩

private theorem emb6 (f : ℕ → α) : emb f 6 = {f 1, f 2} := by
  rw [emb, show ((range 6).filter fun j => bt 6 j = true) = {1, 2} by decide +kernel, image_insert, image_singleton]

private theorem sing_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) {j : ℕ} (hj : j < 6)
    (hk : {f j} ∈ D) : code D R Q f (2 ^ j) = true :=
  code_iff.mpr ⟨{f j}, hk, singleton_subset_iff.mpr (h.mem hj), by
    rw [emb_pow h hj, inter_eq_left.mpr (singleton_subset_iff.mpr (F.sing hk))]⟩

private theorem liveall {D : Finset (Finset α)} {R Q : Finset α} {f} (h : En Q f)
    (H : ∀ j < 6, code D R Q f (2 ^ j) = true) : ∀ j < 6, {f j} ∈ D := by
  have hR : Q ⊆ R := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, _, _, k3⟩ := code_iff.mp (H j hj)
    have := (h.mem_emb hj _).mpr (bt_pow' j hj)
    rw [← k3] at this
    exact (mem_inter.mp this).2
  intro j hj
  obtain ⟨T, k1, k2, k3⟩ := code_iff.mp (H j hj)
  rw [inter_eq_left.mpr (k2.trans hR), emb_pow h hj] at k3
  exact k3 ▸ k1

private def MM (D : Finset (Finset α)) (Q : Finset α) (c a : α) : ℕ :=
  (D.filter fun T => T ⊆ Q ∧ c ∉ T ∧ a ∉ T ∧ 3 ≤ T.card).card

private theorem cntM {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) (hl : ∀ k ∈ Q, {k} ∈ D)
    {k : ℕ} (hk : k < 6) (p : ℕ → Bool) (hp : ∀ s < 64, p s = true ↔ bt s 0 = false ∧ bt s k = false ∧ 3 ≤ pc s) :
    cnt (code D R Q f) p = MM D Q (f 0) (f k) := by
  have cl : ∀ s, code D R Q f s = true ↔ emb f s ∈ D := fun s =>
    code_live F (fun k hk => hl k (h.emb_sub s hk)) (h.emb_sub s)
  have nb : ∀ s, ∀ j < 6, f j ∉ emb f s ↔ bt s j = false := fun s j hj => by
    rw [h.mem_emb hj, Bool.not_eq_true]
  refine card_bij (fun s _ => emb f s) (fun s hs => ?_) (fun s hs t ht e => ?_) fun T hT => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs
    have h1 := mem_range.mp h1
    obtain ⟨a, b, c⟩ := (hp s h1).mp h3
    exact mem_filter.mpr ⟨(cl s).mp h2, h.emb_sub s, (nb s 0 (by norm_num)).mpr a, (nb s k hk).mpr b, (card_emb h h1).symm ▸ c⟩
  · exact h.emb_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp ht).1) e
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.mp hT
    obtain ⟨s, hs, rfl⟩ := h.emb_surj h2
    exact ⟨s, mem_filter.mpr ⟨mem_range.mpr hs, (cl s).mpr h1, (hp s hs).mpr
      ⟨(nb s 0 (by norm_num)).mp h3, (nb s k hk).mp h4, card_emb h hs ▸ h5⟩⟩, rfl⟩

private theorem Ycode {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) (h0 : f 0 ∈ R) :
    2 * xs D R Q - ee D Q (f 0) = YY (code D R Q f) ((range 6).filter fun j => f j ∈ R) := by
  rw [YY, xs_code F h, ee_code F h (by norm_num) h0]

private theorem cen {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) (hR : Q ⊆ R) {t : ℕ}
    (ht : t < 6) (H : ∀ j < 6, EE (code D R Q f) j < 0 ↔ j = t) : ∀ z ∈ Q, ee D Q z < 0 ↔ z = f t := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := h.ex hz
  rw [ee_code F h hj (hR hz), H j hj]
  exact ⟨fun e => by rw [e], h.inj j hj t ht⟩

private theorem GGc {D : Finset (Finset α)} {R Q Q' : Finset α} {z : α} (hz : z ∈ Q) (hR : z ∈ R) (hz' : z ∈ Q')
    (H : ∀ w ∈ Q', ee D Q' w < 0 ↔ w = z) (hx : xs D R Q' < 0) : GG D R (Q, Q') = 2 * xs D R Q - ee D Q z := by
  have key : ∀ k, uu D R Q' k = if k = z then 1 else 2 := by
    intro k
    by_cases hk : k = z
    · rw [if_pos hk, uu, if_pos ⟨hx, hk ▸ (H z hz').mpr rfl⟩]
    · rw [if_neg hk, uu, if_neg]
      rintro ⟨_, h⟩
      have : k ∈ Q' := by
        by_contra hc
        exact not_lt.mpr (ee_nonneg hc) h
      exact hk ((H k this).mp h)
  have e : ee D Q z = ∑ k ∈ Q.filter (· ∈ R), if k = z then ee D Q k else 0 := by
    rw [sum_ite_eq' _ z, if_pos (mem_filter.mpr ⟨hz, hR⟩)]
  rw [e, GG, xs, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  change uu D R Q' k * ee D Q k = _
  rw [key]
  split_ifs <;> ring


private theorem en_En {h : ℕ → α} (hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j) {i j k : ℕ} (hi : 3 ≤ i ∧ i < 9)
    (hj : 3 ≤ j ∧ j < 9) (hk : 3 ≤ k ∧ k < 9) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : En (Sx h i j k) (en h i j k) := by
  refine ⟨fun s hs t ht e => ?_, rfl⟩
  have lt : ∀ n, ix i j k n < 9 := fun n => by unfold ix; split_ifs <;> omega
  have := hinj _ (lt s) _ (lt t) e
  unfold ix at this
  split_ifs at this <;> omega

/-- The nine points, with a centre `h 0`, and the first set `h 0, …, h 5`. -/
private structure Ctx (D : Finset (Finset α)) (R : Finset α) (h : ℕ → α) : Prop where
  F : Fam D R
  inj : ∀ i < 9, ∀ j < 9, h i = h j → i = j
  live : ∀ i < 6, {h i} ∈ D
  mem : Sx h 3 4 5 ∈ D
  up : ∀ T ⊆ Sx h 3 4 5, h 0 ∈ T → T.card ≤ 4 → T ∈ D
  dn : ∀ T ∈ D, T ⊆ Sx h 3 4 5 → h 0 ∉ T → T.card ≤ 2

private theorem mixS {D : Finset (Finset α)} {R : Finset α} {h : ℕ → α} (C : Ctx D R h) {i j k : ℕ}
    (hi : 3 ≤ i ∧ i < 6) (hj : 3 ≤ j ∧ j < 9) (hk : 3 ≤ k ∧ k < 9) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ({h j} ∈ D ∧ {h k} ∈ D → (0 ≤ xs D R (Sx h i j k) →
        2 * (MM D (Sx h i j k) (h 0) (h i) : ℤ) - 2 ≤ 2 * xs D R (Sx h i j k)) ∧
      2 * (MM D (Sx h i j k) (h 0) (h i) : ℤ) + 7 ≤ 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0) ∧
      14 ≤ 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0)) ∧
    (¬ ({h j} ∈ D ∧ {h k} ∈ D) → 2 ≤ 2 * xs D R (Sx h i j k) ∧
      5 ≤ 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0) ∧
      ({h 1, h 2} ∉ D → 6 ≤ 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0)) ∧
      ({h j} ∈ D ∨ {h k} ∈ D → 10 ≤ 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0))) ∧
    (xs D R (Sx h i j k) < 0 → ({h j} ∈ D ∧ {h k} ∈ D) ∧ MM D (Sx h i j k) (h 0) (h i) = 0 ∧
      -6 ≤ xs D R (Sx h i j k) ∧ ({h 1, h 2} ∈ D → -4 ≤ xs D R (Sx h i j k)) ∧
      ∀ z ∈ Sx h i j k, ee D (Sx h i j k) z < 0 ↔ z = h 0) := by
  have F := C.F
  have e := en_En C.inj ⟨hi.1, by omega⟩ hj hk ij ik jk
  have e0 := en_En C.inj (i := 3) (j := 4) (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have l4 : ∀ t < 4, {en h i j k t} ∈ D ∧ en h i j k t ∈ Sx h 3 4 5 := by
    intro t ht
    interval_cases t
    · exact ⟨C.live 0 (by norm_num), e0.mem (j := 0) (by norm_num)⟩
    · exact ⟨C.live 1 (by norm_num), e0.mem (j := 1) (by norm_num)⟩
    · exact ⟨C.live 2 (by norm_num), e0.mem (j := 2) (by norm_num)⟩
    · refine ⟨C.live i hi.2, ?_⟩
      change h i ∈ _
      obtain ⟨h1, h2⟩ := hi
      interval_cases i
      · exact e0.mem (j := 3) (by norm_num)
      · exact e0.mem (j := 4) (by norm_num)
      · exact e0.mem (j := 5) (by norm_num)
  have low : ∀ s < 16, ∀ x ∈ emb (en h i j k) s, {x} ∈ D ∧ x ∈ Sx h 3 4 5 := by
    intro s hs x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp ht
    exact l4 t ((by decide +kernel : ∀ s < 16, ∀ t < 6, bt s t = true → t < 4) s hs t (mem_range.mp h1) h2)
  have cg := code_cod F e
  have h0R : h 0 ∈ R := F.sing (C.live 0 (by norm_num))
  have hs : ∀ t < 4, code D R (Sx h i j k) (en h i j k) (2 ^ t) = true := fun t ht =>
    sing_code F e (by omega) (l4 t ht).1
  have hc : ∀ s < 16, bt s 0 = true → code D R (Sx h i j k) (en h i j k) s = true := by
    intro s hs' hb
    refine (code_live F (fun x hx => (low s hs' x hx).1) (e.emb_sub s)).mpr (C.up _ (fun x hx => (low s hs' x hx).2) ?_ ?_)
    · exact (e.mem_emb (j := 0) (by norm_num) s).mpr hb
    · rw [card_emb e (by omega)]
      exact (by decide +kernel : ∀ s < 16, pc s ≤ 4) s hs'
  have hn : ∀ s < 64, code D R (Sx h i j k) (en h i j k) s = true → bt s 0 = false → pc (Nat.land s 15) ≤ 2 := by
    intro s hs' h1 h2
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp h1
    rw [← card_emb e ((by decide +kernel : ∀ s < 64, Nat.land s 15 < 64) s hs')]
    refine (card_le_card (t := T ∩ Sx h 3 4 5) ?_).trans (C.dn _ (F.cl T k1 _ C.mem) inter_subset_right fun a => ?_)
    · rw [e.emb_land, ← k3]
      exact fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (low 15 (by norm_num) x (mem_inter.mp hx).2).2⟩
    · have : en h i j k 0 ∈ emb (en h i j k) s := k3 ▸ mem_inter.mpr ⟨(mem_inter.mp a).1, h0R⟩
      rw [e.mem_emb (by norm_num), h2] at this
      exact Bool.false_ne_true this
  have hrho : range 4 ⊆ (range 6).filter fun t => en h i j k t ∈ R := fun t ht => by
    have := mem_range.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), F.sing (l4 t this).1⟩
  have h6 : code D R (Sx h i j k) (en h i j k) 6 = true ↔ {h 1, h 2} ∈ D := by
    rw [code_live F (fun x hx => (low 6 (by norm_num) x hx).1) (e.emb_sub 6), emb6]; exact Iff.rfl
  have hb : code D R (Sx h i j k) (en h i j k) 16 = true ∧ code D R (Sx h i j k) (en h i j k) 32 = true ↔
      {h j} ∈ D ∧ {h k} ∈ D := by
    constructor
    · rintro ⟨a, b⟩
      have := liveall e fun t ht => by
        by_cases h4 : t < 4
        · exact hs t h4
        · rcases (show t = 4 ∨ t = 5 by omega) with rfl | rfl
          · exact a
          · exact b
      exact ⟨this 4 (by norm_num), this 5 (by norm_num)⟩
    · rintro ⟨a, b⟩
      exact ⟨sing_code F e (j := 4) (by norm_num) a, sing_code F e (j := 5) (by norm_num) b⟩
  obtain ⟨m1, m2⟩ := mixc cg hrho hs hc hn
  have hY := Ycode F e h0R
  change 2 * xs D R (Sx h i j k) - ee D (Sx h i j k) (h 0) = _ at hY
  rw [hY]
  have hx := xs_code F e
  refine ⟨fun hl => ?_, fun hl => ?_, fun hneg => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := m1 (hb.mpr hl)
    have hall : ∀ x ∈ Sx h i j k, {x} ∈ D := by
      intro x hx'
      obtain ⟨t, ht, rfl⟩ := e.ex hx'
      by_cases h4 : t < 4
      · exact (l4 t h4).1
      · rcases (show t = 4 ∨ t = 5 by omega) with rfl | rfl
        · exact hl.1
        · exact hl.2
    have := cntM F e hall (k := 3) (by norm_num) bg (by decide +kernel)
    change _ = MM D (Sx h i j k) (h 0) (h i) at this
    rw [this, ← hx] at a1
    rw [this] at a2
    exact ⟨a1, a2, a3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := m2 fun a => hl (hb.mp a)
    rw [← hx] at a1
    refine ⟨a1, a2, fun h' => a3 (Bool.not_eq_true _ ▸ fun a => h' (h6.mp a)), fun h' => a4 (h'.imp (fun a => ?_) fun a => ?_)⟩
    · exact sing_code F e (j := 4) (by norm_num) a
    · exact sing_code F e (j := 5) (by norm_num) a
  · obtain ⟨hall, hR, -⟩ := full F e hneg
    have hneg' := hneg
    rw [hx] at hneg'
    obtain ⟨n1, n2, n3, n4⟩ := negc cg hneg' (hc 7 (by norm_num) (by decide +kernel)) (hc 11 (by norm_num) (by decide +kernel))
      (hc 13 (by norm_num) (by decide +kernel))
    rw [← hx] at n3 n4
    refine ⟨⟨hall _ (e.mem (j := 4) (by norm_num)), hall _ (e.mem (j := 5) (by norm_num))⟩, ?_, n3, fun h' => ?_, ?_⟩
    · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun T hT hT' => ?_)
      obtain ⟨t1, t2, -, t4⟩ := hT'
      obtain ⟨s, hs', rfl⟩ := e.emb_surj t1
      have := n2 s hs' ((code_live F (fun x hx => hall x (e.emb_sub s hx)) (e.emb_sub s)).mpr hT)
        (Bool.not_eq_true _ ▸ fun a => t2 ((e.mem_emb (j := 0) (by norm_num) s).mpr a))
      rw [card_emb e hs'] at t4
      omega
    · exact n4 ⟨6, by norm_num, h6.mpr h', by decide +kernel, by decide +kernel⟩
    · exact cen F e hR (t := 0) (by norm_num) n1

private def tb (t : ℕ) : ℕ × ℕ × ℕ :=
  [(3, 4, 5), (6, 7, 8), (3, 4, 6), (5, 7, 8), (3, 4, 7), (5, 6, 8), (3, 4, 8), (5, 6, 7), (3, 5, 6), (4, 7, 8),
   (3, 5, 7), (4, 6, 8), (3, 5, 8), (4, 6, 7), (4, 5, 6), (3, 7, 8), (4, 5, 7), (3, 6, 8), (4, 5, 8), (3, 6, 7)].getD t (0, 0, 0)
private def sw (t : ℕ) : ℕ := if t % 2 = 0 then t + 1 else t - 1
private def is (t : ℕ) : Finset ℕ := {0, 1, 2, (tb t).1, (tb t).2.1, (tb t).2.2}
private def ST (h : ℕ → α) (t : ℕ) : Finset α := Sx h (tb t).1 (tb t).2.1 (tb t).2.2

private theorem ST_eq (h : ℕ → α) (t : ℕ) : ST h t = (is t).image h := by
  have : (range 6).image (ix (tb t).1 (tb t).2.1 (tb t).2.2) = is t := by
    rw [show range 6 = {0, 1, 2, 3, 4, 5} by decide]
    simp only [image_insert, image_singleton]
    rfl
  rw [← this, image_image]
  rfl

private theorem tab1 : ∀ t < 20, sw t < 20 ∧ is t ∩ is (sw t) = range 3 ∧ is t ∪ is (sw t) = range 9 ∧ (is t).card = 6 := by
  decide +kernel
private theorem tab2 : ∀ s < 20, ∀ t < 20, is s = is t → s = t := by decide +kernel
private theorem tab3 : ∀ X ∈ powersetCard 6 (range 9), range 3 ⊆ X →
    ∃ t < 20, X = is t ∧ (range 9 \ X) ∪ range 3 = is (sw t) := by decide +kernel

private theorem image_inj' {h : ℕ → α} (hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j) {A B : Finset ℕ} (hA : A ⊆ range 9)
    (hB : B ⊆ range 9) (e : A.image h = B.image h) : A = B := by
  have : ∀ {A B : Finset ℕ}, A ⊆ range 9 → B ⊆ range 9 → A.image h = B.image h → A ⊆ B := by
    intro A B hA hB e i hi
    obtain ⟨j, hj, e'⟩ := mem_image.mp (e ▸ mem_image_of_mem h hi)
    rwa [← hinj j (mem_range.mp (hB hj)) i (mem_range.mp (hA hi)) e']
  exact Finset.Subset.antisymm (this hA hB e) (this hB hA e.symm)

private theorem sumS [Fintype α] {h : ℕ → α} (hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j)
    (G : Finset α × Finset α → ℤ) :
    ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = Sx h 3 4 5 ∩ Sx h 6 7 8 ∧ q.1 ∪ q.2 = Sx h 3 4 5 ∪ Sx h 6 7 8), G q =
    ∑ t ∈ range 20, G (ST h t, ST h (sw t)) := by
  have hio : Set.InjOn h (range 9 : Finset ℕ) := fun i hi j hj e =>
    hinj i (mem_range.mp (mem_coe.mp hi)) j (mem_range.mp (mem_coe.mp hj)) e
  have sub : ∀ t < 20, is t ⊆ range 9 := fun t ht => (tab1 t ht).2.2.1 ▸ subset_union_left
  have cap : ∀ t < 20, ST h t ∩ ST h (sw t) = (range 3).image h := fun t ht => by
    rw [ST_eq, ST_eq, ← (tab1 t ht).2.1, image_inter_of_injOn]
    rw [← coe_union, (tab1 t ht).2.2.1]
    exact hio
  have cup : ∀ t < 20, ST h t ∪ ST h (sw t) = (range 9).image h := fun t ht => by
    rw [ST_eq, ST_eq, ← (tab1 t ht).2.2.1, image_union]
  have crd : ∀ t < 20, (ST h t).card = 6 := fun t ht => by
    rw [ST_eq, card_image_of_injOn (hio.mono (coe_subset.mpr (sub t ht))), (tab1 t ht).2.2.2]
  have I0 : Sx h 3 4 5 ∩ Sx h 6 7 8 = (range 3).image h := cap 0 (by norm_num)
  have J0 : Sx h 3 4 5 ∪ Sx h 6 7 8 = (range 9).image h := cup 0 (by norm_num)
  rw [I0, J0]
  have key : ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = (range 3).image h ∧ q.1 ∪ q.2 = (range 9).image h) =
      (range 20).image fun t => (ST h t, ST h (sw t)) := by
    ext ⟨Q, Q'⟩
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨c1, c2⟩, i1, i2⟩
      have back : ∀ S ⊆ (range 9).image h, S = ((range 9).filter fun i => h i ∈ S).image h := by
        intro S hS
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hx)
          exact mem_image_of_mem h (mem_filter.mpr ⟨hi, hx⟩)
        · intro hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          exact (mem_filter.mp hi).2
      have b1 := back Q (i2 ▸ subset_union_left)
      have b2 := back Q' (i2 ▸ subset_union_right)
      have m3 : ∀ i < 9, (h i ∈ Q ∧ h i ∈ Q') ↔ i < 3 := by
        intro i hi
        rw [← mem_inter, i1]
        constructor
        · intro hx
          obtain ⟨j, hj, e⟩ := mem_image.mp hx
          have hj := mem_range.mp hj
          rw [← hinj j (by omega) i hi e]; exact hj
        · exact fun hx => mem_image_of_mem h (mem_range.mpr hx)
      have m9 : ∀ i < 9, h i ∈ Q ∨ h i ∈ Q' := by
        intro i hi
        rw [← mem_union, i2]
        exact mem_image_of_mem h (mem_range.mpr hi)
      have cX : ((range 9).filter fun i => h i ∈ Q).card = 6 := by
        rw [b1, card_image_of_injOn (hio.mono (coe_subset.mpr (filter_subset _ _)))] at c1
        exact c1
      obtain ⟨t, ht, e1, e2⟩ := tab3 _ (mem_powersetCard.mpr ⟨filter_subset _ _, cX⟩) fun i hi => by
        have := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), ((m3 i (by omega)).mpr this).1⟩
      refine ⟨t, ht, ?_, ?_⟩
      · rw [ST_eq, ← e1, ← b1]
      · rw [ST_eq, ← e2]
        refine Eq.trans ?_ b2.symm
        congr 1
        ext i
        simp only [mem_union, mem_sdiff, mem_filter, mem_range]
        by_cases hi : i < 9
        · have := m3 i hi
          have := m9 i hi
          tauto
        · constructor
          · rintro (a | a)
            · exact absurd a.1 hi
            · omega
          · exact fun a => absurd a.1 hi
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨⟨crd t ht, crd _ (tab1 t ht).1⟩, cap t ht, cup t ht⟩
  rw [key, sum_image]
  intro s hs t ht e
  have e := (Prod.mk.injEq _ _ _ _ ▸ e : _ ∧ _).1
  rw [ST_eq, ST_eq] at e
  have hs := mem_range.mp (mem_coe.mp hs)
  have ht := mem_range.mp (mem_coe.mp ht)
  exact tab2 s hs t ht (image_inj' hinj (sub s hs) (sub t ht) e)

private theorem sum20 [Fintype α] {D : Finset (Finset α)} {R : Finset α} {h : ℕ → α}
    (hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j) :
    ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = Sx h 3 4 5 ∩ Sx h 6 7 8 ∧ q.1 ∪ q.2 = Sx h 3 4 5 ∪ Sx h 6 7 8), GG D R q =
    HH D R (Sx h 3 4 5, Sx h 6 7 8) +
    (HH D R (Sx h 3 4 6, Sx h 5 7 8) + HH D R (Sx h 3 5 6, Sx h 4 7 8) + HH D R (Sx h 4 5 6, Sx h 3 7 8)) +
    (HH D R (Sx h 3 4 7, Sx h 5 6 8) + HH D R (Sx h 3 5 7, Sx h 4 6 8) + HH D R (Sx h 4 5 7, Sx h 3 6 8)) +
    (HH D R (Sx h 3 4 8, Sx h 5 6 7) + HH D R (Sx h 3 5 8, Sx h 4 6 7) + HH D R (Sx h 4 5 8, Sx h 3 6 7)) := by
  rw [sumS hinj]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have H : ∀ a b, HH D R (a, b) = GG D R (a, b) + GG D R (b, a) := fun _ _ => rfl
  simp only [H]
  change GG D R (Sx h 3 4 5, Sx h 6 7 8) + GG D R (Sx h 6 7 8, Sx h 3 4 5) +
    GG D R (Sx h 3 4 6, Sx h 5 7 8) + GG D R (Sx h 5 7 8, Sx h 3 4 6) +
    GG D R (Sx h 3 4 7, Sx h 5 6 8) + GG D R (Sx h 5 6 8, Sx h 3 4 7) +
    GG D R (Sx h 3 4 8, Sx h 5 6 7) + GG D R (Sx h 5 6 7, Sx h 3 4 8) +
    GG D R (Sx h 3 5 6, Sx h 4 7 8) + GG D R (Sx h 4 7 8, Sx h 3 5 6) +
    GG D R (Sx h 3 5 7, Sx h 4 6 8) + GG D R (Sx h 4 6 8, Sx h 3 5 7) +
    GG D R (Sx h 3 5 8, Sx h 4 6 7) + GG D R (Sx h 4 6 7, Sx h 3 5 8) +
    GG D R (Sx h 4 5 6, Sx h 3 7 8) + GG D R (Sx h 3 7 8, Sx h 4 5 6) +
    GG D R (Sx h 4 5 7, Sx h 3 6 8) + GG D R (Sx h 3 6 8, Sx h 4 5 7) +
    GG D R (Sx h 4 5 8, Sx h 3 6 7) + GG D R (Sx h 3 6 7, Sx h 4 5 8) = _
  ring

private theorem MM_eq {D : Finset (Finset α)} {Q Q' : Finset α} {c a b : α}
    (H : ∀ t, t ∈ Q ∧ t ≠ a ↔ t ∈ Q' ∧ t ≠ b) : MM D Q c a = MM D Q' c b := by
  have key : ∀ {Q Q' : Finset α} {a b : α}, (∀ t, t ∈ Q ∧ t ≠ a ↔ t ∈ Q' ∧ t ≠ b) → ∀ T : Finset α,
      T ⊆ Q ∧ c ∉ T ∧ a ∉ T ∧ 3 ≤ T.card → T ⊆ Q' ∧ c ∉ T ∧ b ∉ T ∧ 3 ≤ T.card := by
    rintro Q Q' a b H T ⟨h1, h2, h3, h4⟩
    have : ∀ t ∈ T, t ∈ Q' ∧ t ≠ b := fun t ht => (H t).mp ⟨h1 ht, fun e => h3 (e ▸ ht)⟩
    exact ⟨fun t ht => (this t ht).1, h2, fun hb => (this b hb).2 rfl, h4⟩
  rw [MM, MM]
  congr 1
  exact filter_congr fun T _ => ⟨key H T, key (fun t => (H t).symm) T⟩

private theorem mem_Sx (h : ℕ → α) (i j k : ℕ) (t : α) :
    t ∈ Sx h i j k ↔ t = h 0 ∨ t = h 1 ∨ t = h 2 ∨ t = h i ∨ t = h j ∨ t = h k := by
  rw [Sx, show range 6 = {0, 1, 2, 3, 4, 5} by decide]
  simp only [image_insert, image_singleton, mem_insert, mem_singleton]
  exact Iff.rfl

private theorem perm3 (P : ℕ → Prop) {b u v : ℕ} (hb : 6 ≤ b ∧ b < 9) (hu : 6 ≤ u ∧ u < 9) (hv : 6 ≤ v ∧ v < 9)
    (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v) : (P 6 ∨ P 7 ∨ P 8) ↔ (P b ∨ P u ∨ P v) := by
  have : (b = 6 ∧ u = 7 ∧ v = 8) ∨ (b = 6 ∧ u = 8 ∧ v = 7) ∨ (b = 7 ∧ u = 6 ∧ v = 8) ∨ (b = 7 ∧ u = 8 ∧ v = 6) ∨
      (b = 8 ∧ u = 6 ∧ v = 7) ∨ (b = 8 ∧ u = 7 ∧ v = 6) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    tauto

private theorem MM_mix {D : Finset (Finset α)} {h : ℕ → α} (hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j) {a b u v : ℕ}
    (ha : 3 ≤ a ∧ a < 6) (hb : 6 ≤ b ∧ b < 9) (hu : 6 ≤ u ∧ u < 9) (hv : 6 ≤ v ∧ v < 9) (bu : b ≠ u) (bv : b ≠ v)
    (uv : u ≠ v) : MM D (Sx h a u v) (h 0) (h a) = MM D (Sx h 6 7 8) (h 0) (h b) := by
  refine MM_eq fun t => ?_
  have ne : ∀ i < 9, ∀ j < 9, i ≠ j → h i ≠ h j := fun i hi j hj hij e => hij (hinj i hi j hj e)
  have H : ∀ x < 9, x ≠ a → x ≠ b → h x ≠ h a ∧ h x ≠ h b := fun x hx xa xb =>
    ⟨ne x hx a (by omega) xa, ne x hx b hb.2 xb⟩
  have h0 := H 0 (by omega) (by omega) (by omega)
  have h1 := H 1 (by omega) (by omega) (by omega)
  have h2 := H 2 (by omega) (by omega) (by omega)
  have h3 := H u (by omega) (by omega) (by omega)
  have h4 := H v (by omega) (by omega) (by omega)
  have e := perm3 (fun i => t = h i) hb hu hv bu bv uv
  rw [mem_Sx, mem_Sx, e]
  constructor
  · rintro ⟨k | k | k | k | k | k, l⟩
    · exact ⟨Or.inl k, k ▸ h0.2⟩
    · exact ⟨Or.inr (Or.inl k), k ▸ h1.2⟩
    · exact ⟨Or.inr (Or.inr (Or.inl k)), k ▸ h2.2⟩
    · exact absurd k l
    · exact ⟨by tauto, k ▸ h3.2⟩
    · exact ⟨by tauto, k ▸ h4.2⟩
  · rintro ⟨k | k | k | k | k | k, l⟩
    · exact ⟨Or.inl k, k ▸ h0.1⟩
    · exact ⟨Or.inr (Or.inl k), k ▸ h1.1⟩
    · exact ⟨Or.inr (Or.inr (Or.inl k)), k ▸ h2.1⟩
    · exact absurd k l
    · exact ⟨by tauto, k ▸ h3.1⟩
    · exact ⟨by tauto, k ▸ h4.1⟩

private theorem HH_mix {D : Finset (Finset α)} {R : Finset α} {h : ℕ → α} (C : Ctx D R h) {i j b a u v : ℕ}
    (hi : 3 ≤ i ∧ i < 6) (hj : 3 ≤ j ∧ j < 6) (hb : 6 ≤ b ∧ b < 9) (ha : 3 ≤ a ∧ a < 6) (hu : 6 ≤ u ∧ u < 9)
    (hv : 6 ≤ v ∧ v < 9) (ij : i ≠ j) (uv : u ≠ v) :
    ({h 1, h 2} ∈ D → {h b} ∈ D → {h u} ∈ D → {h v} ∈ D → 0 ≤ HH D R (Sx h i j b, Sx h a u v) ∧
      2 * (MM D (Sx h a u v) (h 0) (h a) : ℤ) - 2 ≤ HH D R (Sx h i j b, Sx h a u v)) ∧
    ({h 1, h 2} ∈ D → ¬ ({h u} ∈ D ∧ {h v} ∈ D) → -3 ≤ HH D R (Sx h i j b, Sx h a u v)) ∧
    ({h 1, h 2} ∈ D → ({h b} ∈ D → {h u} ∈ D ∨ {h v} ∈ D) → ¬ ({h b} ∈ D ∧ {h u} ∈ D ∧ {h v} ∈ D) →
      2 ≤ HH D R (Sx h i j b, Sx h a u v)) ∧
    ({h b} ∉ D → ¬ ({h u} ∈ D ∧ {h v} ∈ D) → 4 ≤ HH D R (Sx h i j b, Sx h a u v)) ∧
    ({h 1, h 2} ∉ D → ¬ ({h u} ∈ D ∧ {h v} ∈ D) → -6 ≤ HH D R (Sx h i j b, Sx h a u v)) := by
  have lj : {h j} ∈ D := C.live j hj.2
  obtain ⟨p1, p2, p3⟩ := mixS C (i := i) (j := j) (k := b) hi (by omega) (by omega) ij (by omega) (by omega)
  obtain ⟨q1, q2, q3⟩ := mixS C (i := a) (j := u) (k := v) ha (by omega) (by omega) (by omega) (by omega) uv
  have h0R : h 0 ∈ R := C.F.sing (C.live 0 (by norm_num))
  have z : ∀ i j k, h 0 ∈ Sx h i j k := fun i j k => mem_image.mpr ⟨0, by simp, rfl⟩
  have g1 : GG D R (Sx h i j b, Sx h a u v) = if xs D R (Sx h a u v) < 0 then
      2 * xs D R (Sx h i j b) - ee D (Sx h i j b) (h 0) else 2 * xs D R (Sx h i j b) := by
    split_ifs with hx
    · exact GGc (z _ _ _) h0R (z _ _ _) (q3 hx).2.2.2.2 hx
    · exact GG_two hx
  have g2 : GG D R (Sx h a u v, Sx h i j b) = if xs D R (Sx h i j b) < 0 then
      2 * xs D R (Sx h a u v) - ee D (Sx h a u v) (h 0) else 2 * xs D R (Sx h a u v) := by
    split_ifs with hx
    · exact GGc (z _ _ _) h0R (z _ _ _) (p3 hx).2.2.2.2 hx
    · exact GG_two hx
  have e : HH D R (Sx h i j b, Sx h a u v) = GG D R (Sx h i j b, Sx h a u v) + GG D R (Sx h a u v, Sx h i j b) := rfl
  rw [e, g1, g2]
  generalize 2 * xs D R (Sx h i j b) - ee D (Sx h i j b) (h 0) = Y1 at *
  generalize 2 * xs D R (Sx h a u v) - ee D (Sx h a u v) (h 0) = Y2 at *
  generalize xs D R (Sx h i j b) = X1 at *
  generalize xs D R (Sx h a u v) = X2 at *
  generalize MM D (Sx h i j b) (h 0) (h i) = m1 at *
  generalize MM D (Sx h a u v) (h 0) (h a) = m2 at *
  simp only [lj, true_and, true_or, true_implies] at p1 p2 p3
  clear g1 g2 e z
  by_cases A : {h 1, h 2} ∈ D <;> by_cases B : {h b} ∈ D <;> by_cases U : {h u} ∈ D <;> by_cases V : {h v} ∈ D <;>
    simp only [A, B, U, V, not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, and_false,
      false_and, or_true, or_false, implies_true, or_self, and_self] at p1 p2 p3 q1 q2 q3 ⊢ <;>
    split_ifs <;> omega


set_option maxHeartbeats 1000000 in
private theorem HH_first {D : Finset (Finset α)} {R : Finset α} {h : ℕ → α} (C : Ctx D R h)
    (hx : xs D R (Sx h 3 4 5) < 0)
    (h8 : {h 1, h 2} ∈ D → ee D (Sx h 3 4 5) (h 1) ≤ 8 ∧ ee D (Sx h 3 4 5) (h 2) ≤ 8) :
    ({h 1, h 2} ∈ D → {h 6} ∈ D → {h 7} ∈ D → {h 8} ∈ D → 0 ≤ HH D R (Sx h 3 4 5, Sx h 6 7 8) +
      6 * (((MM D (Sx h 6 7 8) (h 0) (h 6) - 1) + (MM D (Sx h 6 7 8) (h 0) (h 7) - 1) +
        (MM D (Sx h 6 7 8) (h 0) (h 8) - 1) : ℕ) : ℤ)) ∧
    ({h 1, h 2} ∈ D → ¬ ({h 6} ∈ D ∧ {h 7} ∈ D ∧ {h 8} ∈ D) → -8 ≤ HH D R (Sx h 3 4 5, Sx h 6 7 8)) ∧
    ({h 1, h 2} ∉ D → -9 ≤ HH D R (Sx h 3 4 5, Sx h 6 7 8) ∧
      ({h 6} ∈ D ∨ {h 7} ∈ D ∨ {h 8} ∈ D → -6 ≤ HH D R (Sx h 3 4 5, Sx h 6 7 8)) ∧
      ({h 6} ∈ D ∧ {h 7} ∈ D ∨ {h 6} ∈ D ∧ {h 8} ∈ D ∨ {h 7} ∈ D ∧ {h 8} ∈ D → 0 ≤ HH D R (Sx h 3 4 5, Sx h 6 7 8))) := by
  have F := C.F
  obtain ⟨-, -, p3⟩ := mixS C (i := 3) (j := 4) (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨-, -, x6, x4, hcen⟩ := p3 hx
  have e0 := en_En C.inj (i := 3) (j := 4) (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e := en_En C.inj (i := 6) (j := 7) (k := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h0R : h 0 ∈ R := F.sing (C.live 0 (by norm_num))
  have l3 : ∀ t < 3, {en h 6 7 8 t} ∈ D ∧ en h 6 7 8 t ∈ Sx h 3 4 5 := by
    intro t ht
    interval_cases t
    · exact ⟨C.live 0 (by norm_num), e0.mem (j := 0) (by norm_num)⟩
    · exact ⟨C.live 1 (by norm_num), e0.mem (j := 1) (by norm_num)⟩
    · exact ⟨C.live 2 (by norm_num), e0.mem (j := 2) (by norm_num)⟩
  have n3 : ∀ t < 6, 3 ≤ t → en h 6 7 8 t ∉ Sx h 3 4 5 := by
    intro t ht ht' hc
    obtain ⟨r, hr, e'⟩ := e0.ex hc
    have := C.inj (ix 3 4 5 r) (by unfold ix; split_ifs <;> omega) (ix 6 7 8 t) (by unfold ix; split_ifs <;> omega) e'
    unfold ix at this
    split_ifs at this <;> omega
  have low : ∀ s < 8, ∀ x ∈ emb (en h 6 7 8) s, {x} ∈ D ∧ x ∈ Sx h 3 4 5 := by
    intro s hs x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp ht
    exact l3 t ((by decide +kernel : ∀ s < 8, ∀ t < 6, bt s t = true → t < 3) s hs t (mem_range.mp h1) h2)
  have cg := code_cod F e
  have hs : ∀ t < 3, code D R (Sx h 6 7 8) (en h 6 7 8) (2 ^ t) = true := fun t ht =>
    sing_code F e (by omega) (l3 t ht).1
  have hc : ∀ s < 8, bt s 0 = true → code D R (Sx h 6 7 8) (en h 6 7 8) s = true := by
    intro s hs' hb
    refine (code_live F (fun x hx => (low s hs' x hx).1) (e.emb_sub s)).mpr (C.up _ (fun x hx => (low s hs' x hx).2) ?_ ?_)
    · exact (e.mem_emb (j := 0) (by norm_num) s).mpr hb
    · rw [card_emb e (by omega)]
      exact (by decide +kernel : ∀ s < 8, pc s ≤ 4) s hs'
  have hrho : range 3 ⊆ (range 6).filter fun t => en h 6 7 8 t ∈ R := fun t ht => by
    have := mem_range.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), F.sing (l3 t this).1⟩
  have h6 : code D R (Sx h 6 7 8) (en h 6 7 8) 6 = true ↔ {h 1, h 2} ∈ D := by
    rw [code_live F (fun x hx => (low 6 (by norm_num) x hx).1) (e.emb_sub 6), emb6]; exact Iff.rfl
  have hn : code D R (Sx h 6 7 8) (en h 6 7 8) 6 = false → ∀ s < 64, code D R (Sx h 6 7 8) (en h 6 7 8) s = true →
      Nat.land s 7 ≠ 6 := by
    intro hf s _ h1 h2
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp h1
    have : T ∩ Sx h 3 4 5 = emb (en h 6 7 8) 6 := by
      refine e.ext (inter_subset_left.trans k2) (e.emb_sub _) fun t ht => ?_
      rw [e.mem_emb ht, mem_inter]
      by_cases h3 : t < 3
      · have e7 : bt 6 t = true ↔ bt s t = true ∧ bt 7 t = true := by rw [← bt_land, h2]
        rw [e7, ← e.mem_emb ht s, ← k3, mem_inter]
        have a := l3 t h3
        have b := F.sing a.1
        have c : bt 7 t = true := (by decide +kernel : ∀ t < 3, bt 7 t = true) t h3
        exact ⟨fun x => ⟨⟨x.1, b⟩, c⟩, fun x => ⟨x.1.1, a.2⟩⟩
      · refine iff_of_false (fun a => n3 t ht (by omega) a.2) ?_
        exact (by decide +kernel : ∀ t < 6, ¬ t < 3 → ¬ bt 6 t = true) t ht h3
    have k6 : T ∩ Sx h 3 4 5 ∈ D := F.cl T k1 _ C.mem
    rw [this] at k6
    have h' := (code_live F (fun x hx => (low 6 (by norm_num) x hx).1) (e.emb_sub 6)).mpr k6
    rw [hf] at h'
    exact Bool.false_ne_true h'
  have hb : code D R (Sx h 6 7 8) (en h 6 7 8) 8 = true ∧ code D R (Sx h 6 7 8) (en h 6 7 8) 16 = true ∧
      code D R (Sx h 6 7 8) (en h 6 7 8) 32 = true → {h 6} ∈ D ∧ {h 7} ∈ D ∧ {h 8} ∈ D := by
    rintro ⟨a, b, c⟩
    have := liveall e fun t ht => by
      by_cases h4 : t < 3
      · exact hs t h4
      · rcases (show t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl
        · exact a
        · exact b
        · exact c
    exact ⟨this 3 (by norm_num), this 4 (by norm_num), this 5 (by norm_num)⟩
  have b6 : {h 6} ∈ D → code D R (Sx h 6 7 8) (en h 6 7 8) 8 = true := sing_code F e (j := 3) (by norm_num)
  have b7 : {h 7} ∈ D → code D R (Sx h 6 7 8) (en h 6 7 8) 16 = true := sing_code F e (j := 4) (by norm_num)
  have b8 : {h 8} ∈ D → code D R (Sx h 6 7 8) (en h 6 7 8) 32 = true := sing_code F e (j := 5) (by norm_num)
  obtain ⟨m1, m2⟩ := qstc cg hrho hs hc
  have hY := Ycode F e h0R
  change 2 * xs D R (Sx h 6 7 8) - ee D (Sx h 6 7 8) (h 0) = _ at hY
  have z : ∀ i j k, ∀ t < 3, h t ∈ Sx h i j k := fun i j k t ht =>
    mem_image.mpr ⟨t, by simp; omega, by interval_cases t <;> rfl⟩
  have g2 : GG D R (Sx h 6 7 8, Sx h 3 4 5) = 2 * xs D R (Sx h 6 7 8) - ee D (Sx h 6 7 8) (h 0) :=
    GGc (z _ _ _ 0 (by norm_num)) h0R (z _ _ _ 0 (by norm_num)) hcen hx
  have c0 : ee D (Sx h 3 4 5) (h 0) < 0 := (hcen _ (z _ _ _ 0 (by norm_num))).mpr rfl
  have eH : HH D R (Sx h 3 4 5, Sx h 6 7 8) = GG D R (Sx h 3 4 5, Sx h 6 7 8) + GG D R (Sx h 6 7 8, Sx h 3 4 5) := rfl
  have ex3 : (∀ x ∈ Sx h 6 7 8, {x} ∈ D) → ex3m (code D R (Sx h 6 7 8) (en h 6 7 8)) =
      (MM D (Sx h 6 7 8) (h 0) (h 6) - 1) + (MM D (Sx h 6 7 8) (h 0) (h 7) - 1) +
        (MM D (Sx h 6 7 8) (h 0) (h 8) - 1) := by
    intro hall
    rw [ex3m, mI, mI, mI, cntM F e hall (k := 3) (by norm_num) (mb 3) (by decide +kernel),
      cntM F e hall (k := 4) (by norm_num) (mb 4) (by decide +kernel),
      cntM F e hall (k := 5) (by norm_num) (mb 5) (by decide +kernel)]
    rfl
  have hall' : {h 6} ∈ D → {h 7} ∈ D → {h 8} ∈ D → ∀ x ∈ Sx h 6 7 8, {x} ∈ D := by
    intro a b c x hx'
    obtain ⟨t, ht, rfl⟩ := e.ex hx'
    by_cases h4 : t < 3
    · exact (l3 t h4).1
    · rcases (show t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl
      · exact a
      · exact b
      · exact c
  rw [eH, g2, hY]
  by_cases hx' : xs D R (Sx h 6 7 8) < 0
  · obtain ⟨hall, hR, -⟩ := full F e hx'
    have hneg := hx'
    rw [xs_code F e] at hneg
    obtain ⟨-, -, -, s1, s2⟩ := secondc cg hneg (hc 7 (by norm_num) (by decide +kernel)) (hc 3 (by norm_num) (by decide +kernel))
      (hc 5 (by norm_num) (by decide +kernel))
    have a6 : {h 6} ∈ D := hall _ (e.mem (j := 3) (by norm_num))
    have a7 : {h 7} ∈ D := hall _ (e.mem (j := 4) (by norm_num))
    have a8 : {h 8} ∈ D := hall _ (e.mem (j := 5) (by norm_num))
    rw [ex3 hall] at s2
    refine ⟨fun A _ _ _ => ?_, fun _ a => absurd ⟨a6, a7, a8⟩ a, fun A => ?_⟩
    · have := x4 A
      rcases s2 (h6.mpr A) with ⟨a, b⟩ | ⟨a, b⟩
      · rw [GGc (z _ _ _ 0 (by norm_num)) h0R (z _ _ _ 0 (by norm_num)) (cen F e hR (t := 0) (by norm_num) a) hx']
        linarith
      · rcases a with a | a
        · rw [GGc (z _ _ _ 1 (by norm_num)) (F.sing (C.live 1 (by norm_num))) (z _ _ _ 1 (by norm_num))
            (cen F e hR (t := 1) (by norm_num) a) hx']
          linarith [(h8 A).1]
        · rw [GGc (z _ _ _ 2 (by norm_num)) (F.sing (C.live 2 (by norm_num))) (z _ _ _ 2 (by norm_num))
            (cen F e hR (t := 2) (by norm_num) a) hx']
          linarith [(h8 A).2]
    · have f6 : code D R (Sx h 6 7 8) (en h 6 7 8) 6 = false := Bool.not_eq_true _ ▸ fun a => A (h6.mp a)
      have := (m2 f6 (hn f6)).2.2 (Or.inl ⟨b6 a6, b7 a7⟩)
      rw [GGc (z _ _ _ 0 (by norm_num)) h0R (z _ _ _ 0 (by norm_num)) (cen F e hR (t := 0) (by norm_num) (s1 f6)) hx']
      exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
  · have g1 : GG D R (Sx h 3 4 5, Sx h 6 7 8) = 2 * xs D R (Sx h 3 4 5) := GG_two hx'
    rw [g1]
    refine ⟨fun A a6 a7 a8 => ?_, fun A a => ?_, fun A => ?_⟩
    · have := (m1 (h6.mpr A)).2 (b6 a6) (b7 a7) (b8 a8)
      rw [ex3 (hall' a6 a7 a8)] at this
      have := x4 A
      linarith
    · have := (m1 (h6.mpr A)).1 fun a' => a (hb a')
      have := x4 A
      linarith
    · have f6 : code D R (Sx h 6 7 8) (en h 6 7 8) 6 = false := Bool.not_eq_true _ ▸ fun a => A (h6.mp a)
      obtain ⟨r1, r2, r3⟩ := m2 f6 (hn f6)
      refine ⟨by linarith, fun a => ?_, fun a => ?_⟩
      · have := r2 (a.imp b6 (Or.imp b7 b8))
        linarith
      · have := r3 (a.imp (And.imp b6 b7) (Or.imp (And.imp b6 b8) (And.imp b7 b8)))
        linarith

private theorem fin_sum [Fintype α] {D : Finset (Finset α)} {R : Finset α} {h : ℕ → α} (C : Ctx D R h)
    (hx : xs D R (Sx h 3 4 5) < 0) (hH : HH D R (Sx h 3 4 5, Sx h 6 7 8) < 0)
    (h8 : {h 1, h 2} ∈ D → ee D (Sx h 3 4 5) (h 1) ≤ 8 ∧ ee D (Sx h 3 4 5) (h 2) ≤ 8) :
    0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = Sx h 3 4 5 ∩ Sx h 6 7 8 ∧ q.1 ∪ q.2 = Sx h 3 4 5 ∪ Sx h 6 7 8),
        GG D R q := by
  rw [sum20 C.inj]
  obtain ⟨f1, f2, f3⟩ := HH_first C hx h8
  have M (a b u v : ℕ) (ha : 3 ≤ a ∧ a < 6) (hb : 6 ≤ b ∧ b < 9) (hu : 6 ≤ u ∧ u < 9) (hv : 6 ≤ v ∧ v < 9)
      (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v) := MM_mix (D := D) C.inj ha hb hu hv bu bv uv
  have a1 := HH_mix C (i := 3) (j := 4) (b := 6) (a := 5) (u := 7) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a2 := HH_mix C (i := 3) (j := 5) (b := 6) (a := 4) (u := 7) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a3 := HH_mix C (i := 4) (j := 5) (b := 6) (a := 3) (u := 7) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b1 := HH_mix C (i := 3) (j := 4) (b := 7) (a := 5) (u := 6) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b2 := HH_mix C (i := 3) (j := 5) (b := 7) (a := 4) (u := 6) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b3 := HH_mix C (i := 4) (j := 5) (b := 7) (a := 3) (u := 6) (v := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c1 := HH_mix C (i := 3) (j := 4) (b := 8) (a := 5) (u := 6) (v := 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2 := HH_mix C (i := 3) (j := 5) (b := 8) (a := 4) (u := 6) (v := 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c3 := HH_mix C (i := 4) (j := 5) (b := 8) (a := 3) (u := 6) (v := 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [M 5 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at a1
  rw [M 4 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at a2
  rw [M 3 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at a3
  rw [M 5 7 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at b1
  rw [M 4 7 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at b2
  rw [M 3 7 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at b3
  rw [M 5 8 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at c1
  rw [M 4 8 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at c2
  rw [M 3 8 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at c3
  clear M
  have T (a b c d e f g h i j : ℤ) (k : 0 ≤ a) (l : 0 ≤ b + c + d) (m : 0 ≤ e + f + g) (n : 0 ≤ h + i + j) :
    0 ≤ a + (b + c + d) + (e + f + g) + (h + i + j) := by linarith
  generalize HH D R (Sx h 3 4 5, Sx h 6 7 8) = z0 at *
  generalize HH D R (Sx h 3 4 6, Sx h 5 7 8) = z1 at *
  generalize HH D R (Sx h 3 5 6, Sx h 4 7 8) = z2 at *
  generalize HH D R (Sx h 4 5 6, Sx h 3 7 8) = z3 at *
  generalize HH D R (Sx h 3 4 7, Sx h 5 6 8) = z4 at *
  generalize HH D R (Sx h 3 5 7, Sx h 4 6 8) = z5 at *
  generalize HH D R (Sx h 4 5 7, Sx h 3 6 8) = z6 at *
  generalize HH D R (Sx h 3 4 8, Sx h 5 6 7) = z7 at *
  generalize HH D R (Sx h 3 5 8, Sx h 4 6 7) = z8 at *
  generalize HH D R (Sx h 4 5 8, Sx h 3 6 7) = z9 at *
  generalize MM D (Sx h 6 7 8) (h 0) (h 6) = m6 at *
  generalize MM D (Sx h 6 7 8) (h 0) (h 7) = m7 at *
  generalize MM D (Sx h 6 7 8) (h 0) (h 8) = m8 at *
  clear T
  by_cases A : {h 1, h 2} ∈ D <;> by_cases B : {h 6} ∈ D <;> by_cases U : {h 7} ∈ D <;> by_cases V : {h 8} ∈ D <;>
    simp only [A, B, U, V, not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, and_false,
      false_and, or_true, true_or, or_false, false_or, implies_true, or_self, and_self] at f1 f2 f3 a1 a2 a3 b1 b2 b3 c1 c2 c3 <;>
    omega

/-- The enumeration of the nine points from the two sets. -/
private theorem setup {D : Finset (Finset α)} {R N N' : Finset α} (F : Fam D R) (hN : N.card = 6) (hN' : N'.card = 6)
    (hI : (N ∩ N').card = 3) (hx : xs D R N < 0) :
    0 ≤ HH D R (N, N') ∨ ∃ h : ℕ → α, Ctx D R h ∧ Sx h 3 4 5 = N ∧ Sx h 6 7 8 = N' ∧
      ({h 1, h 2} ∈ D → ee D (Sx h 3 4 5) (h 1) ≤ 8 ∧ ee D (Sx h 3 4 5) (h 2) ≤ 8) := by
  obtain ⟨a, a1, a2, a3⟩ := listing (N ∩ N') (card_pos.mp (by omega : 0 < N.card)).choose
  obtain ⟨f, f1, f2, f3⟩ := listing2 inter_subset_left hN a1 a2 a3
  obtain ⟨f', g1, g2, g3⟩ := listing2 inter_subset_right hN' a1 a2 a3
  rw [hI] at f2 f3 g2 g3 a1 a2 a3
  have hd : ∀ j < 6, 3 ≤ j → f j ∉ N' ∧ f' j ∉ N := fun j hj hj' =>
    ⟨fun h => (mem_sdiff.mp (f3 j hj hj')).2 (mem_inter.mpr ⟨(mem_sdiff.mp (f3 j hj hj')).1, h⟩),
     fun h => (mem_sdiff.mp (g3 j hj hj')).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp (g3 j hj hj')).1⟩)⟩
  rcases pair_abs3 F f1 g1 3 rfl (fun j hj => (g2 j hj).trans (f2 j hj).symm) hd hx with h | ⟨p, hp, k1, k2⟩
  · exact Or.inl h
  right
  let w : ℕ → ℕ := fun n => if n = 0 then p else if n = p then 0 else n
  have w1 : ∀ n < 6, w n < 6 := fun n hn => by simp only [w]; split_ifs <;> omega
  have w2 : ∀ n < 3, w n < 3 := fun n hn => by simp only [w]; split_ifs <;> omega
  have w3 : ∀ i j, w i = w j → i = j := fun i j e => by simp only [w] at e; split_ifs at e <;> omega
  have w4 : ∀ n, 3 ≤ n → w n = n := fun n hn => by simp only [w]; split_ifs <;> omega
  let h : ℕ → α := fun n => if n < 6 then f (w n) else f' (n - 3)
  have e1 : ∀ n < 6, en h 3 4 5 n = f (w n) := by
    intro n hn
    have : ix 3 4 5 n = n := by unfold ix; split_ifs <;> omega
    simp only [en, this, h, hn, if_true]
  have hinj : ∀ i < 9, ∀ j < 9, h i = h j → i = j := by
    intro i hi j hj e
    simp only [h] at e
    split_ifs at e with c1 c2 c2
    · exact w3 i j (f1.inj _ (w1 i c1) _ (w1 j c2) e)
    · exact absurd (e ▸ f1.mem (w1 i c1)) (hd (j - 3) (by omega) (by omega)).2
    · exact absurd (e ▸ f1.mem (w1 j c2)) (hd (i - 3) (by omega) (by omega)).2
    · have := g1.inj (i - 3) (by omega) (j - 3) (by omega) e
      omega
  have E := en_En hinj (i := 3) (j := 4) (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have E' := en_En hinj (i := 6) (j := 7) (k := 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cE : ∀ {i j k : ℕ}, En (Sx h i j k) (en h i j k) → (Sx h i j k).card = 6 := fun H => by
    rw [← H.img, card_image_of_injOn, card_range]
    exact fun i hi j hj e => H.inj i (mem_range.mp (mem_coe.mp hi)) j (mem_range.mp (mem_coe.mp hj)) e
  have hNe : Sx h 3 4 5 = N := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) (by rw [hN, cE E])
    obtain ⟨n, hn, rfl⟩ := E.ex ht
    rw [e1 n hn]
    exact f1.mem (w1 n hn)
  have hNe' : Sx h 6 7 8 = N' := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) (by rw [hN', cE E'])
    obtain ⟨n, hn, rfl⟩ := E'.ex ht
    by_cases h3 : n < 3
    · have : en h 6 7 8 n = f (w n) := by
        have : ix 6 7 8 n = n := by unfold ix; split_ifs <;> omega
        simp only [en, this, h, hn, if_true]
      rw [this, f2 _ (w2 n h3), ← g2 _ (w2 n h3)]
      exact g1.mem (w1 n hn)
    · have : en h 6 7 8 n = f' n := by
        have : ix 6 7 8 n = n + 3 := by unfold ix; split_ifs <;> omega
        have h9 : ¬ n + 3 < 6 := by omega
        simp only [en, this, h, h9, if_false, Nat.add_sub_cancel]
      rw [this]
      exact g1.mem hn
  have hx' := hx
  rw [← hNe] at hx'
  obtain ⟨hs, hR, hND⟩ := full F E hx'
  have cb := code_cod F E
  have hneg := hx'
  rw [xs_code F E] at hneg
  have cl : ∀ s, code D R (Sx h 3 4 5) (en h 3 4 5) s = true ↔ emb (en h 3 4 5) s ∈ D := fun s =>
    code_live F (fun k hk => hs k (E.emb_sub s hk)) (E.emb_sub s)
  have h0 : h 0 = f p := by simp [h, w]
  have small : ∀ s < 8, bt s 0 = true → code D R (Sx h 3 4 5) (en h 3 4 5) s = true := by
    intro s hs' hb
    rw [cl]
    obtain ⟨r, hr, e⟩ := f1.emb_surj (S := emb (en h 3 4 5) s) (hNe ▸ E.emb_sub s)
    have hr8 : r < 8 := by
      refine (by decide +kernel : ∀ r < 64, (∀ j < 6, bt r j = true → j < 3) → r < 8) r hr fun j hj hb' => ?_
      have := (f1.mem_emb hj r).mpr hb'
      rw [e] at this
      obtain ⟨n, hn, e'⟩ := mem_image.mp this
      obtain ⟨n1, n2⟩ := mem_filter.mp hn
      have n1 := mem_range.mp n1
      have n3 := (by decide +kernel : ∀ s < 8, ∀ t < 6, bt s t = true → t < 3) s hs' n n1 n2
      rw [e1 n n1] at e'
      rw [← f1.inj _ (w1 n n1) j hj e']
      exact w2 n n3
    have hrp : bt r p = true := by
      rw [← f1.mem_emb (by omega) r, e, ← h0]
      exact (E.mem_emb (j := 0) (by norm_num) s).mpr hb
    have := k2 r hr8 hrp
    rwa [code_live F (fun k hk => hs k (by rw [hNe]; exact f1.emb_sub r hk)) (f1.emb_sub r), e] at this
  have k0 : EE (code D R (Sx h 3 4 5) (en h 3 4 5)) 0 < 0 := by
    rw [← ee_code F E (by norm_num) (hR (E.mem (by norm_num)))]
    change ee D _ (h 0) < 0
    rw [hNe, h0]
    exact k1
  obtain ⟨u1, u2⟩ := firstc cb hneg (small 7 (by norm_num) (by decide +kernel)) (small 3 (by norm_num) (by decide +kernel))
    (small 5 (by norm_num) (by decide +kernel)) k0
  obtain ⟨-, v2, -, -⟩ := negc cb hneg (u1 7 (by norm_num) (by decide +kernel) (by decide +kernel))
    (u1 11 (by norm_num) (by decide +kernel) (by decide +kernel)) (u1 13 (by norm_num) (by decide +kernel) (by decide +kernel))
  refine ⟨h, ⟨F, hinj, fun i hi => ?_, hND, fun T hT h0T hc => ?_, fun T hT hTN h0T => ?_⟩, hNe, hNe', fun h12 => ?_⟩
  · have := hs _ (E.mem hi)
    rwa [e1 i hi, show f (w i) = h i by simp only [h, hi, if_true]] at this
  · obtain ⟨s, hs', rfl⟩ := E.emb_surj hT
    exact (cl s).mp (u1 s hs' ((E.mem_emb (j := 0) (by norm_num) s).mp h0T) (card_emb E hs' ▸ hc))
  · obtain ⟨s, hs', rfl⟩ := E.emb_surj hTN
    rw [card_emb E hs']
    exact v2 s hs' ((cl s).mpr hT) (Bool.not_eq_true _ ▸ fun a => h0T ((E.mem_emb (j := 0) (by norm_num) s).mpr a))
  · have h6 : code D R (Sx h 3 4 5) (en h 3 4 5) 6 = true := (cl 6).mpr (by rw [emb6]; exact h12)
    have := u2 h6
    rw [← ee_code F E (by norm_num) (hR (E.mem (by norm_num))), ← ee_code F E (by norm_num) (hR (E.mem (by norm_num)))] at this
    exact this

/-- Three common points: the local total is nonnegative. -/
private theorem core3 [Fintype α] {D : Finset (Finset α)} {R P P' : Finset α} (F : Fam D R) (hI : (P ∩ P').card = 3) :
    0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'), GG D R q := by
  set S := ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P') with hS
  have mS : ∀ q, q ∈ S ↔ (q.1.card = 6 ∧ q.2.card = 6) ∧ q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P' := by
    intro q
    simp only [hS, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
  have sw : ∀ q ∈ S, q.swap ∈ S := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mS q).mp hq
    exact (mS _).mpr ⟨⟨h2, h1⟩, (inter_comm _ _).trans h3, (union_comm _ _).trans h4⟩
  have e : ∑ q ∈ S, GG D R q.swap = ∑ q ∈ S, GG D R q :=
    sum_nbij' Prod.swap Prod.swap sw sw (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  by_contra hc
  have : ∃ q ∈ S, HH D R q < 0 := by
    by_contra hn
    push Not at hn
    have := sum_nonneg hn
    simp only [HH] at this
    rw [sum_add_distrib, e] at this
    exact hc (by linarith)
  obtain ⟨q, hq, hneg⟩ := this
  have main : ∀ q ∈ S, HH D R q < 0 → xs D R q.1 < 0 → False := by
    rintro ⟨N, N'⟩ hq hneg hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mS _).mp hq
    rcases setup F h1 h2 (by rw [h3]; exact hI) hx with h | ⟨h, C, e1, e2, h8⟩
    · exact absurd hneg (not_lt.mpr h)
    · have := fin_sum C (e1.symm ▸ hx) (by rw [e1, e2]; exact hneg) h8
      rw [e1, e2] at this
      simp only at h3 h4
      rw [h3, h4] at this
      exact hc this
  rcases HH_neg hneg with h | h
  · exact main q hq hneg h
  · exact main q.swap (sw q hq) ((HH_swap D R q).symm ▸ hneg) h

end Points3


end OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n D R e u h0 hD _ hat hrep huni he hu P P' _ _ hI _
  have F : OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1.Fam D R := ⟨h0, hD, hat, hrep, huni⟩
  refine (OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1.core3 F (P := P) (P' := P') hI).trans_eq (Finset.sum_congr rfl fun q _ => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∀ Q k, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1.ee D Q k = e Q k := fun Q k => (he Q k).symm
  rw [hu, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1.uu, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1.xs]
  simp only [e1]

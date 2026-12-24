import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Cube totals with two common points: three or more points of `M` that are not members

The target is a sum over the halves of a cube, where a point of `M` is not a member of `D` (a dead point).
This file proves the case of at least three dead points `k₁, k₂, k₃`. Each `kᵢ` is matched with a point of `N`.

* The halves are grouped by the eight flips of the three matched pairs (`pair_sum`, `dead3`).
* A group has at most one negative half, and its value is at least `-12` (`centre`).
* A flip of one pair replaces a point of a negative set by a dead point. The total is at least 1 (`flip1`), so the
  value is at least 2. There are three such halves.
* A flip of two pairs gives a total of at least 2 (`flip2`), so a value of at least 4, if the two dead points are not
  in a common member. This holds for at least two of the three double flips.
* The half with all three dead points has at most four atoms. It is nonnegative for each opposite half (`low3`).

`-12 + 3 * 2 + 2 * 4 > 0`. The leaves are the cubes with exactly one dead point (`H1`) and exactly two (`H2`).
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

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
    (∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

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
  checks.2.2.2.2.2.2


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
end Points

/-- The masks with five or four points, with their submasks. -/
private def dat : List (ℕ × ℕ × ℕ × List ℕ) := [
  (62, 5, 1, [0, 32, 16, 8, 4, 2, 48, 40, 36, 34, 24, 20, 18, 12, 10, 6, 56, 52, 50, 44, 42, 38, 28, 26, 22, 14, 60, 58, 54, 46, 30, 62]),
  (61, 5, 1, [0, 32, 16, 8, 4, 1, 48, 40, 36, 33, 24, 20, 17, 12, 9, 5, 56, 52, 49, 44, 41, 37, 28, 25, 21, 13, 60, 57, 53, 45, 29, 61]),
  (59, 5, 1, [0, 32, 16, 8, 2, 1, 48, 40, 34, 33, 24, 18, 17, 10, 9, 3, 56, 50, 49, 42, 41, 35, 26, 25, 19, 11, 58, 57, 51, 43, 27, 59]),
  (55, 5, 1, [0, 32, 16, 4, 2, 1, 48, 36, 34, 33, 20, 18, 17, 6, 5, 3, 52, 50, 49, 38, 37, 35, 22, 21, 19, 7, 54, 53, 51, 39, 23, 55]),
  (47, 5, 1, [0, 32, 8, 4, 2, 1, 40, 36, 34, 33, 12, 10, 9, 6, 5, 3, 44, 42, 41, 38, 37, 35, 14, 13, 11, 7, 46, 45, 43, 39, 15, 47]),
  (31, 5, 1, [0, 16, 8, 4, 2, 1, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 30, 29, 27, 23, 15, 31]),
  (60, 4, 2, [0, 32, 16, 8, 4, 48, 40, 36, 24, 20, 12, 56, 52, 44, 28, 60]),
  (58, 4, 2, [0, 32, 16, 8, 2, 48, 40, 34, 24, 18, 10, 56, 50, 42, 26, 58]),
  (54, 4, 2, [0, 32, 16, 4, 2, 48, 36, 34, 20, 18, 6, 52, 50, 38, 22, 54]),
  (46, 4, 2, [0, 32, 8, 4, 2, 40, 36, 34, 12, 10, 6, 44, 42, 38, 14, 46]),
  (30, 4, 2, [0, 16, 8, 4, 2, 24, 20, 18, 12, 10, 6, 28, 26, 22, 14, 30]),
  (57, 4, 2, [0, 32, 16, 8, 1, 48, 40, 33, 24, 17, 9, 56, 49, 41, 25, 57]),
  (53, 4, 2, [0, 32, 16, 4, 1, 48, 36, 33, 20, 17, 5, 52, 49, 37, 21, 53]),
  (45, 4, 2, [0, 32, 8, 4, 1, 40, 36, 33, 12, 9, 5, 44, 41, 37, 13, 45]),
  (29, 4, 2, [0, 16, 8, 4, 1, 24, 20, 17, 12, 9, 5, 28, 25, 21, 13, 29]),
  (51, 4, 2, [0, 32, 16, 2, 1, 48, 34, 33, 18, 17, 3, 50, 49, 35, 19, 51]),
  (43, 4, 2, [0, 32, 8, 2, 1, 40, 34, 33, 10, 9, 3, 42, 41, 35, 11, 43]),
  (27, 4, 2, [0, 16, 8, 2, 1, 24, 18, 17, 10, 9, 3, 26, 25, 19, 11, 27]),
  (39, 4, 2, [0, 32, 4, 2, 1, 36, 34, 33, 6, 5, 3, 38, 37, 35, 7, 39]),
  (23, 4, 2, [0, 16, 4, 2, 1, 20, 18, 17, 6, 5, 3, 22, 21, 19, 7, 23]),
  (15, 4, 2, [0, 8, 4, 2, 1, 12, 10, 9, 6, 5, 3, 14, 13, 11, 7, 15])]
private def cnl (M : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
private def szl (M : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s a => cond (bt M s) (Nat.add (pc s) a) a) 0
private def subs (m : ℕ) : List ℕ := ord.filter fun s => Nat.beq (Nat.land s m) s
private def cn (M m : ℕ) : ℕ := cnl M (subs m)
private def sz (M m : ℕ) : ℕ := szl M (subs m)

/-- A negative family with one or two points deleted has positive total. -/
private theorem kdat : (tab.all fun M => dat.all fun d =>
    Nat.ble (Nat.add (Nat.mul 2 (szl M d.2.2.2)) d.2.2.1) (Nat.mul d.2.1 (cnl M d.2.2.2))) = true := by decide +kernel
private theorem dat1 : ∀ i < 6, ∃ d ∈ dat, d.2.1 = 5 ∧ d.2.2.1 = 1 ∧ d.2.2.2 = subs (63 - 2 ^ i) := by decide +kernel
private theorem dat2 : ∀ i < 6, ∀ j < 6, i = j ∨ ∃ d ∈ dat, d.2.1 = 4 ∧ d.2.2.1 = 2 ∧ d.2.2.2 = subs (63 - 2 ^ i - 2 ^ j) := by
  decide +kernel

private theorem kdel {M : ℕ} (hM : M ∈ tab) : (∀ i < 6, 2 * sz M (63 - 2 ^ i) + 1 ≤ 5 * cn M (63 - 2 ^ i)) ∧
    ∀ i < 6, ∀ j < 6, i ≠ j → 2 * sz M (63 - 2 ^ i - 2 ^ j) + 2 ≤ 4 * cn M (63 - 2 ^ i - 2 ^ j) := by
  have K := List.all_eq_true.mp kdat M hM
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨d, hd, e1, e2, e3⟩ := dat1 i hi
    have h := ble_iff.mp (List.all_eq_true.mp K d hd)
    rw [e1, e2, e3] at h
    exact h
  · obtain ⟨d, hd, e1, e2, e3⟩ := (dat2 i hi j hj).resolve_left hij
    have h := ble_iff.mp (List.all_eq_true.mp K d hd)
    rw [e1, e2, e3] at h
    exact h

private def chk4 (l z : ℕ) : Bool :=
  run (fun t => 2 * pc l + 2 * pc (Nat.land t z)) (fun t => pc z + 4 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0

/-- Families with at most four atoms. -/
private theorem klow4 : ((List.range 64).all fun l => cond (Nat.ble (pc l) 4)
    ((List.range 4).all fun z => cond (Nat.beq (Nat.land z l) z) (chk4 l z) true) true) = true := by decide +kernel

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

private theorem WW_low {g rho} (hg : Cod g rho) {l z : ℕ} (hl : l < 64) (l1 : ∀ j < 6, bt l j = true ↔ g (2 ^ j) = true)
    (l2 : ∀ s < 64, g s = true → Nat.land s l = s) (l3 : pc l ≤ rho.card) (h4 : pc l ≤ 4) (hz : z < 4)
    (hzl : Nat.land z l = z) : 0 ≤ WW g rho.card z := by
  refine le_trans ?_ (WW_mono l3)
  have h := List.all_eq_true.mp klow4 l (List.mem_range.mpr hl)
  rw [ble_iff.mpr h4, cond_true] at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  rw [beq_iff'.mpr hzl, cond_true, chk4] at h
  have H0 : ∀ s < 64, cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true → g s = true := by
    intro s hs h
    cases e : Nat.ble (pc s) 1 with
    | true => rw [e, cond_true] at h; exact sing_of hg.zero l1 s hs (ble_iff.mp e) (beq_iff'.mp h)
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
  have H1 : ∀ s < 64, g s = true → cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true ∨
      cond (Nat.ble 2 (pc s)) (Nat.beq (Nat.land s l) s) false = true ∨ False := by
    intro s hs h
    have e := beq_iff'.mpr (l2 s hs h)
    by_cases h1 : pc s ≤ 1
    · left; rw [ble_iff.mpr h1, cond_true]; exact e
    · right; left; rw [ble_iff.mpr (by omega : 2 ≤ pc s), cond_true]; exact e
  rcases run_sound (b := g) (K := fun _ => False) h hg.cl (fun _ h => h.elim) H0 H1 with h | ⟨M, h, _⟩
  · rw [val] at h
    rw [WW]
    simpa using h
  · exact absurd h Bool.false_ne_true

private theorem subs_sum (M m : ℕ) (F : ℕ → ℕ) : ∑ s ∈ (subs m).toFinset, (if bt M s = true then F s else 0) =
    ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then F s else 0 := by
  rw [subs, List.toFinset_filter, ord_fin, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Nat.land s m = s
  · rw [if_pos (beq_iff'.mpr h)]; simp only [h, and_true]
  · rw [if_neg fun h' => h (beq_iff'.mp h'), if_neg fun h' => h h'.2]
private theorem cn_eq (M m : ℕ) : cn M m = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then 1 else 0 := by
  rw [← subs_sum, ← fold_sum (bt M) (fun _ => 1) (subs m) (ord_nd.filter _), cn, cnl]
  simp only [Nat.succ_eq_add_one, Nat.add_comm]
private theorem sz_eq (M m : ℕ) : sz M m = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then pc s else 0 := by
  rw [← subs_sum, ← fold_sum (bt M) pc (subs m) (ord_nd.filter _), sz, szl]
  rfl

section Dead
variable {α : Type*} [DecidableEq α]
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

private theorem uu_bd (D : Finset (Finset α)) (R Q : Finset α) (k : α) : 1 ≤ uu D R Q k ∧ uu D R Q k ≤ 2 := by
  rw [uu]; split_ifs <;> norm_num

private theorem uu_out {D : Finset (Finset α)} {R Q : Finset α} {k : α} (h : k ∉ Q) : uu D R Q k = 2 := by
  rw [uu, if_neg fun h' => not_lt.mpr (ee_nonneg h) h'.2]


private theorem card_emb {Q : Finset α} {f} (h : En Q f) {s : ℕ} (hs : s < 64) : (emb f s).card = pc s := by
  rw [emb, card_image_of_injOn, pc_card s hs]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

/-- A member with exactly one point which is not a member does not exist. -/
private theorem nodead {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {T k} (hT : T ∈ D) (hk : k ∈ T)
    (hd : {k} ∉ D) (hl : ∀ x ∈ T, x ≠ k → {x} ∈ D) : False := by
  obtain ⟨V, hV, hkV, hm⟩ := F.atom k
  have e := hm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨k, mem_inter.mpr ⟨hkV, hk⟩⟩
  have hVT : V ⊆ T := e ▸ inter_subset_right
  by_cases h : ∃ x ∈ V, x ≠ k
  · obtain ⟨x, hx, hxk⟩ := h
    have := hm {x} (hl x (hVT hx) hxk) (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [← this, mem_singleton] at hkV
    exact hxk hkV.symm
  · push Not at h
    exact hd ((eq_singleton_iff_unique_mem.mpr ⟨hkV, h⟩) ▸ hV)

private theorem deadpos {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) {k} (hk : k ∈ Q)
    (hd : {k} ∉ D) : 0 ≤ xs D R Q := by
  by_contra h
  exact hd ((centre F hQ (not_le.mp h)).2.2.1 k hk)

/-- Lower bound for a set whose members lie in a set `W` of live points. -/
private theorem xs_ge {D : Finset (Finset α)} {R Q W : Finset α} (hW : W ⊆ Q) (hR : W ⊆ R)
    (h : ∀ T ∈ D, T ⊆ Q → T ⊆ W) :
    (W.card : ℤ) * (D.filter (· ⊆ W)).card - 2 * ∑ T ∈ D.filter (· ⊆ W), (T.card : ℤ) ≤ xs D R Q := by
  have e : D.filter (· ⊆ Q) = D.filter (· ⊆ W) :=
    filter_congr fun T hT => ⟨h T hT, fun h' => h'.trans hW⟩
  have hc : (W.card : ℤ) ≤ (Q ∩ R).card := by exact_mod_cast card_le_card (subset_inter hW hR)
  rw [xs_sum, e, mul_sum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun T hT => ?_
  rw [inter_eq_left.mpr ((mem_filter.mp hT).2.trans hR)]
  linarith

/-- The members below `W` through the code of a negative set. -/
private theorem mask_sum {D : Finset (Finset α)} {R Q : Finset α} {f : ℕ → α} (F : Fam D R) (h : En Q f)
    (hs : ∀ k ∈ Q, {k} ∈ D) {M m : ℕ} (_ : m < 64) (hb : ∀ s < 64, code D R Q f s = bt M s) (G : ℕ → ℕ) :
    ∑ T ∈ D.filter (· ⊆ emb f m), G T.card = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then G (pc s) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun s _ => emb f s) ?_ ?_ ?_ ?_
  · intro s hs'
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs'
    refine mem_filter.mpr ⟨(code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s)).mp ((hb s (mem_range.mp h1)).trans h2), ?_⟩
    rw [← h3, h.emb_land]; exact inter_subset_right
  · intro s h1 t h2 e
    exact h.emb_inj (mem_range.mp (mem_filter.mp h1).1) (mem_range.mp (mem_filter.mp h2).1) e
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    obtain ⟨s, h3, rfl⟩ := h.emb_surj (h2.trans (h.emb_sub m))
    refine ⟨s, mem_filter.mpr ⟨mem_range.mpr h3, ?_, ?_⟩, rfl⟩
    · rw [← hb s h3]; exact (code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s)).mpr h1
    · refine h.emb_inj (land_lt h3) h3 ?_
      rw [h.emb_land, inter_eq_left.mpr h2]
  · intro s h1
    rw [card_emb h (mem_range.mp (mem_filter.mp h1).1)]

private theorem bt_mask1 : ∀ i < 6, 63 - 2 ^ i < 64 ∧ ∀ j < 6, bt (63 - 2 ^ i) j = true ↔ j ≠ i := by decide +kernel
private theorem bt_mask2 : ∀ i < 6, ∀ i' < 6, ∀ j < 6, i = i' ∨
    (bt (63 - 2 ^ i - 2 ^ i') j = true ↔ ¬ j = i ∧ ¬ j = i') := by decide +kernel

/-- One or two points of a negative set are deleted. -/
private theorem del {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0) :
    (∀ a ∈ Q, 2 * ∑ T ∈ D.filter (· ⊆ Q.erase a), T.card + 1 ≤ 5 * (D.filter (· ⊆ Q.erase a)).card) ∧
    (∀ a ∈ Q, ∀ a' ∈ Q, a ≠ a' → 2 * ∑ T ∈ D.filter (· ⊆ (Q.erase a).erase a'), T.card + 2 ≤
      4 * (D.filter (· ⊆ (Q.erase a).erase a')).card) := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset Q) hQ (a := fun _ => (card_pos.mp (by omega : 0 < Q.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  have key : ∀ m < 64, ∑ T ∈ D.filter (· ⊆ emb f m), T.card = sz M m ∧ (D.filter (· ⊆ emb f m)).card = cn M m := by
    intro m hm
    refine ⟨?_, ?_⟩
    · rw [mask_sum F h hs hm hb fun c => c, sz_eq]
    · rw [card_eq_sum_ones, mask_sum F h hs hm hb fun _ => 1, cn_eq]
  obtain ⟨K1, K2⟩ := kdel hM
  refine ⟨fun a ha => ?_, fun a ha a' ha' hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := h.ex ha
    obtain ⟨b1, b2⟩ := bt_mask1 i hi
    have e : Q.erase (f i) = emb f (63 - 2 ^ i) := by
      refine h.ext (erase_subset _ _) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, b2 j hj, mem_erase]
      exact ⟨fun h' e => h'.1 (e ▸ rfl), fun h' => ⟨fun e => h' (h.inj j hj i hi e), h.mem hj⟩⟩
    rw [e, (key _ b1).1, (key _ b1).2]
    exact K1 i hi
  · obtain ⟨i, hi, rfl⟩ := h.ex ha
    obtain ⟨i', hi', rfl⟩ := h.ex ha'
    have hii : i ≠ i' := fun e => hne (e ▸ rfl)
    have b1 : 63 - 2 ^ i - 2 ^ i' < 64 := lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (by norm_num)
    have b2 := fun j hj => (bt_mask2 i hi i' hi' j hj).resolve_left hii
    have e : (Q.erase (f i)).erase (f i') = emb f (63 - 2 ^ i - 2 ^ i') := by
      refine h.ext ((erase_subset _ _).trans (erase_subset _ _)) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, b2 j hj, mem_erase, mem_erase]
      exact ⟨fun h' => ⟨fun e => h'.2.1 (e ▸ rfl), fun e => h'.1 (e ▸ rfl)⟩,
        fun h' => ⟨fun e => h'.2 (h.inj j hj i' hi' e), fun e => h'.1 (h.inj j hj i hi e), h.mem hj⟩⟩
    rw [e, (key _ b1).1, (key _ b1).2]
    exact K2 i hi i' hi' hii

/-- Replace a point of a negative set by a dead point. -/
private theorem flip1 {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    {a k} (ha : a ∈ Q) (hd : {k} ∉ D) : 1 ≤ xs D R (insert k (Q.erase a)) := by
  obtain ⟨hR, _, hs, _⟩ := centre F hQ hx
  have h := xs_ge (D := D) (subset_insert k (Q.erase a)) ((erase_subset _ _).trans hR) fun T hT hTQ => by
    have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk =>
      hs x (mem_of_mem_erase ((mem_insert.mp (hTQ hx)).resolve_left hxk))
    exact (subset_insert_iff_of_notMem hk).mp hTQ
  have h1 := (del F hQ hx).1 a ha
  rw [card_erase_of_mem ha, hQ] at h
  zify at h1
  push_cast at h
  linarith

/-- Replace two points of a negative set by two dead points, not in a common member. -/
private theorem flip2 {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    {a a' k k'} (ha : a ∈ Q) (ha' : a' ∈ Q) (hne : a ≠ a') (hd : {k} ∉ D) (hd' : {k'} ∉ D)
    (hj : ∀ T ∈ D, T ⊆ insert k (insert k' ((Q.erase a).erase a')) → k ∈ T → k' ∈ T → False) :
    2 ≤ xs D R (insert k (insert k' ((Q.erase a).erase a'))) := by
  obtain ⟨hR, _, hs, _⟩ := centre F hQ hx
  have h := xs_ge (D := D) (Q := insert k (insert k' ((Q.erase a).erase a'))) (W := (Q.erase a).erase a')
    ((subset_insert k' _).trans (subset_insert k _)) (((erase_subset _ _).trans (erase_subset _ _)).trans hR) fun T hT hTQ => by
    have hl : ∀ x ∈ T, x ≠ k → x ≠ k' → {x} ∈ D := fun x hx h1 h2 =>
      hs x (mem_of_mem_erase (mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp (hTQ hx)).resolve_left h1)).resolve_left h2)))
    have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk => hl x hx hxk fun e => hj T hT hTQ hk (e ▸ hx)
    have hk' : k' ∉ T := fun hk' => nodead F hT hk' hd' fun x hx hxk => hl x hx (fun e => hk (e ▸ hx)) hxk
    exact (subset_insert_iff_of_notMem hk').mp ((subset_insert_iff_of_notMem hk).mp hTQ)
  have h1 := (del F hQ hx).2 a ha a' ha' hne
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, ha'⟩), card_erase_of_mem ha, hQ] at h
  zify at h1
  push_cast at h
  linarith

/-- Two points of a set with three dead points carry no atom. -/
private theorem two_out {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) {k₁ k₂ k₃ : α} (h1 : k₁ ∈ Q) (h2 : k₂ ∈ Q)
    (h3 : k₃ ∈ Q) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (d3 : {k₃} ∉ D) (n12 : k₁ ≠ k₂) (n13 : k₁ ≠ k₃) (n23 : k₂ ≠ k₃) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ (¬ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = {x}) ∧ ¬ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = {y} := by
  have key : ∀ k ∈ Q, {k} ∉ D → ∃ w ∈ Q, (¬ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = {w}) ∧
      (w = k ∨ ∃ T ∈ D, T ∩ R = {k} ∧ w ∈ T) := by
    intro k hk hd
    by_cases h : ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = {k}
    · obtain ⟨T, hT, hTQ, hTR⟩ := h
      have hkT : k ∈ T := (mem_inter.mp (hTR ▸ mem_singleton_self k)).1
      have : ∃ x ∈ T, x ≠ k := by
        by_contra hc
        push Not at hc
        exact hd ((eq_singleton_iff_unique_mem.mpr ⟨hkT, hc⟩) ▸ hT)
      obtain ⟨x, hx, hxk⟩ := this
      refine ⟨x, hTQ hx, ?_, Or.inr ⟨T, hT, hTR, hx⟩⟩
      rintro ⟨T', _, _, h'⟩
      have hxR : x ∈ R := (mem_inter.mp (h' ▸ mem_singleton_self x)).2
      have := mem_inter.mpr ⟨hx, hxR⟩
      rw [hTR, mem_singleton] at this
      exact hxk this
    · exact ⟨k, hk, h, Or.inl rfl⟩
  have joint : ∀ w k k', k ≠ k' → (∃ T ∈ D, T ∩ R = {k} ∧ w ∈ T) → (∃ T ∈ D, T ∩ R = {k'} ∧ w ∈ T) → False := by
    rintro w k k' hne ⟨T, hT, e, hw⟩ ⟨T', hT', e', hw'⟩
    have : T ∩ T' = ∅ := F.trace (F.cl T hT T' hT') F.zero (by
      rw [empty_inter]
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨a, b⟩ := mem_inter.mp hx
      obtain ⟨a1, a2⟩ := mem_inter.mp a
      have c1 := mem_inter.mpr ⟨a1, b⟩
      have c2 := mem_inter.mpr ⟨a2, b⟩
      rw [e, mem_singleton] at c1
      rw [e', mem_singleton] at c2
      exact hne (c1.symm.trans c2))
    have h := mem_inter.mpr ⟨hw, hw'⟩
    rw [this] at h
    exact notMem_empty _ h
  obtain ⟨w₁, a1, b1, c1⟩ := key k₁ h1 d1
  obtain ⟨w₂, a2, b2, c2⟩ := key k₂ h2 d2
  obtain ⟨w₃, a3, b3, c3⟩ := key k₃ h3 d3
  by_cases e12 : w₁ = w₂
  · by_cases e13 : w₁ = w₃
    · exfalso
      subst e12
      subst e13
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
      · exact n12 (c1.symm.trans c2)
      · exact n12 (c1.symm.trans c2)
      · exact n13 (c1.symm.trans c3)
      · exact joint _ _ _ n23 c2 c3
      · exact n23 (c2.symm.trans c3)
      · exact joint _ _ _ n13 c1 c3
      · exact joint _ _ _ n12 c1 c2
      · exact joint _ _ _ n12 c1 c2
    · exact ⟨w₁, a1, w₃, a3, e13, b1, b3⟩
  · exact ⟨w₁, a1, w₂, a2, e12, b1, b2⟩

/-- A set with three dead points has nonnegative total, whatever the opposite set is. -/
private theorem low3 {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {q : Finset α × Finset α} (hQ : q.1.card = 6) (hQ' : q.2.card = 6)
    (hI : (q.1 ∩ q.2).card ≤ 2) {k₁ k₂ k₃ : α} (h1 : k₁ ∈ q.1) (h2 : k₂ ∈ q.1)
    (h3 : k₃ ∈ q.1) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (d3 : {k₃} ∉ D) (n12 : k₁ ≠ k₂) (n13 : k₁ ≠ k₃) (n23 : k₂ ≠ k₃) :
    0 ≤ GG D R q := by
  obtain ⟨a, A1, A2, A3⟩ := listing (q.1 ∩ q.2) k₁
  obtain ⟨f, h, hf, hf'⟩ := listing2 (inter_subset_left : q.1 ∩ q.2 ⊆ q.1) hQ A1 A2 A3
  have hg := code_cod F h
  obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
  have hpow : ∀ j < 6, emb f (2 ^ j) = {f j} := fun j hj => by
    refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
    rw [h.mem_emb hi, mem_singleton]
    exact ⟨fun e => by rw [bt_pow j hj i hi e], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
  have h4 : pc l ≤ 4 := by
    obtain ⟨x, hx, y, hy, hxy, nx, ny⟩ := two_out F h1 h2 h3 d1 d2 d3 n12 n13 n23
    obtain ⟨i, hi, rfl⟩ := h.ex hx
    obtain ⟨j, hj, rfl⟩ := h.ex hy
    have out : ∀ i < 6, (¬ ∃ T ∈ D, T ⊆ q.1 ∧ T ∩ R = {f i}) → ¬ bt l i = true := fun i hi hn hb => by
      have := code_iff.mp ((l1 i hi).mp hb)
      rw [hpow i hi] at this
      exact hn this
    rw [pc_card l hl]
    have hsub : (range 6).filter (fun j => bt l j = true) ⊆ ((range 6).erase i).erase j := fun t ht => by
      obtain ⟨t1, t2⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun e => out j hj ny (e ▸ t2), mem_erase.mpr ⟨fun e => out i hi nx (e ▸ t2), t1⟩⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => hxy (congrArg f e).symm, mem_range.mpr hj⟩), card_erase_of_mem (mem_range.mpr hi),
      card_range]
  set g := code D R q.1 f with hgdef
  set rho := (range 6).filter fun j => f j ∈ R with hrho
  obtain ⟨z1, z2⟩ := zz_spec (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 (by norm_num)
  generalize zz (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 = z at z1 z2
  have z1' : z < 4 := by simpa using z1
  have hzl : Nat.land z l = z := land_eq z (by omega) l hl fun j _ hj => by
    have := ((z2 j).mp hj).2
    rw [Bool.and_eq_true] at this
    exact this.1
  have hlr : ∀ j < 6, bt l j = true → j ∈ rho := fun j hj hb => by
    by_contra hn
    exact hg.dead j hj hn (2 ^ j) (by interval_cases j <;> norm_num) ((l1 j hj).mp hb) (bt_pow' j hj)
  have low := WW_low hg hl l1 l2 l3 h4 z1' hzl
  rw [← second hg z (by omega) fun j hj => by
    have h5 := (z2 j).mp hj
    rw [Bool.and_eq_true] at h5
    exact hlr j (by omega) h5.2.1] at low
  rw [GG, h.sum]
  refine low.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨j1, j2⟩ := mem_filter.mp hj
  have hj6 := mem_range.mp j1
  rw [ee_code F h hj6 j2]
  by_cases hb : bt z j = true
  · have h5 := ((z2 j).mp hb).2
    rw [Bool.and_eq_true, decide_eq_true_eq] at h5
    rw [if_pos hb, h5.2]
  · have hu : uu D R q.2 (f j) = 2 := by
      by_contra hne
      have h6 := uu_bd D R q.2 (f j)
      have h7 : uu D R q.2 (f j) = 1 := by omega
      have h8 : f j ∈ q.2 := by
        by_contra hm
        exact hne (uu_out hm)
      have h9 : xs D R q.2 < 0 := by
        by_contra hm
        exact hne (by rw [uu, if_neg fun h' => hm h'.1])
      have hj2 : j < 2 := by
        by_contra hj2
        exact (mem_sdiff.mp (hf' j hj6 (by omega))).2 (mem_inter.mpr ⟨h.mem hj6, h8⟩)
      have hs := (centre F hQ' h9).2.2.1 (f j) h8
      have hlj : bt l j = true := by
        rw [l1 j hj6]
        refine code_iff.mpr ⟨{f j}, hs, singleton_subset_iff.mpr (h.mem hj6), ?_⟩
        rw [hpow j hj6]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr j2)
      exact hb ((z2 j).mpr ⟨hj2, by rw [hlj, decide_eq_true h7]; rfl⟩)
    rw [if_neg hb, hu]

private def vv (z : ℤ) : ℤ := max (min z 12) (z - 12)

/-- Pair the elements of a finite set by an involution. -/
private theorem pair_sum {β : Type*} [DecidableEq β] (Z : Finset β) (P : β → Prop) [DecidablePred P] (τ : β → β) (f : β → ℤ)
    (h1 : ∀ q ∈ Z, τ q ∈ Z) (h2 : ∀ q ∈ Z, τ (τ q) = q) (h3 : ∀ q ∈ Z, P (τ q) ↔ ¬ P q) :
    ∑ q ∈ Z, f q = ∑ q ∈ Z.filter P, (f q + f (τ q)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not Z P]
  congr 1
  symm
  refine sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, fun h => (h3 q a).mp h b⟩
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, (h3 q a).mpr b⟩
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q _; rfl

/-- Exchange of `k` and `a` in a set. -/
private def fl (k a : α) (S : Finset α) : Finset α := S.map (Equiv.swap k a).toEmbedding

private theorem mem_fl {k a : α} {S : Finset α} {x : α} : x ∈ fl k a S ↔ Equiv.swap k a x ∈ S := by
  rw [fl, mem_map_equiv, Equiv.symm_swap]
private theorem fl_card (k a : α) (S : Finset α) : (fl k a S).card = S.card := card_map _
private theorem fl_fl (k a : α) (S : Finset α) : fl k a (fl k a S) = S := by
  ext x; rw [mem_fl, mem_fl, Equiv.swap_apply_self]
private theorem fl_eq {k a : α} {S : Finset α} (ha : a ∈ S) (hk : k ∉ S) : fl k a S = insert k (S.erase a) := by
  have hka : k ≠ a := fun e => hk (e ▸ ha)
  ext x
  rw [mem_fl, mem_insert, mem_erase]
  by_cases h1 : x = k
  · subst h1; simp [ha]
  · by_cases h2 : x = a
    · subst h2; simp [hk, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
private theorem mem_fl_ne {k a : α} {S : Finset α} {x : α} (h1 : x ≠ k) (h2 : x ≠ a) : x ∈ fl k a S ↔ x ∈ S := by
  rw [mem_fl, Equiv.swap_apply_of_ne_of_ne h1 h2]
private theorem mem_fl_left {k a : α} {S : Finset α} : k ∈ fl k a S ↔ a ∈ S := by rw [mem_fl, Equiv.swap_apply_left]
private theorem mem_fl_right {k a : α} {S : Finset α} : a ∈ fl k a S ↔ k ∈ S := by rw [mem_fl, Equiv.swap_apply_right]

/-- The halves of the cube of a matching. -/
private def Hf (I U : Finset α) (ι : α → α) (q : Finset α × Finset α) : Prop :=
  q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = I ∧ q.1 ∪ q.2 = U ∧ ∀ x ∈ U \ I, (x ∈ q.1 ↔ ι x ∉ q.1)

private def tf (k a : α) (q : Finset α × Finset α) : Finset α × Finset α := (fl k a q.1, fl k a q.2)

private theorem Hf.not2 {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q) {x : α}
    (hx : x ∈ U \ I) : x ∈ q.2 ↔ x ∉ q.1 := by
  obtain ⟨_, _, h3, h4, _⟩ := h
  obtain ⟨a, b⟩ := mem_sdiff.mp hx
  rw [← h3, mem_inter] at b
  rw [← h4, mem_union] at a
  tauto

private theorem Hf.flip {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q)
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) {k : α} (hk : k ∈ U \ I) : Hf I U ι (tf k (ι k) q) := by
  have hq := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hkk⟩ := hι k hk
  have sw : ∀ x ∈ U \ I, Equiv.swap k (ι k) x ∈ U \ I ∧ ι (Equiv.swap k (ι k) x) = Equiv.swap k (ι k) (ι x) := by
    intro x hx
    by_cases e1 : x = k
    · subst e1; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact ⟨ha, hkk⟩
    · by_cases e2 : x = ι k
      · subst e2; rw [Equiv.swap_apply_right, hkk, Equiv.swap_apply_left]; exact ⟨hk, rfl⟩
      · have e3 : ι x ≠ k := fun e => e2 (by rw [← e, (hι x hx).2])
        have e4 : ι x ≠ ι k := fun e => e1 (by rw [← (hι x hx).2, e, hkk])
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e3 e4]; exact ⟨hx, rfl⟩
  have fixI : ∀ x, x ∉ U \ I → Equiv.swap k (ι k) x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hk)) fun e => hx (e ▸ ha)
  have hIU : I ⊆ U := by rw [← h3, ← h4]; exact inter_subset_left.trans subset_union_left
  have mI : ∀ x, Equiv.swap k (ι k) x ∈ I ↔ x ∈ I := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun h => absurd h (mem_sdiff.mp (sw x hx).1).2, fun h => absurd h (mem_sdiff.mp hx).2⟩
    · rw [fixI x hx]
  have mU : ∀ x, Equiv.swap k (ι k) x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun _ => (mem_sdiff.mp hx).1, fun _ => (mem_sdiff.mp (sw x hx).1).1⟩
    · rw [fixI x hx]
  refine ⟨(fl_card _ _ _).trans h1, (fl_card _ _ _).trans h2, ?_, ?_, fun x hx => ?_⟩
  · ext x
    rw [← mI x, ← h3, tf, mem_inter, mem_fl, mem_fl, mem_inter]
  · ext x
    rw [← mU x, ← h4, tf, mem_union, mem_fl, mem_fl, mem_union]
  · rw [tf, mem_fl, mem_fl, ← (sw x hx).2]
    exact h5 _ (sw x hx).1

private theorem tf_tf (k a : α) (q : Finset α × Finset α) : tf k a (tf k a q) = q := by
  rw [tf, tf, fl_fl, fl_fl]

private theorem vv_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ vv z := by rw [vv]; omega
private theorem vv_low {z : ℤ} (h : -12 ≤ z) : -12 ≤ vv z := by rw [vv]; omega
private theorem vv_two {z : ℤ} (h : 1 ≤ z) : 2 ≤ vv (2 * z) := by rw [vv]; omega
private theorem vv_four {z : ℤ} (h : 2 ≤ z) : 4 ≤ vv (2 * z) := by rw [vv]; omega

private theorem fl2 {k k' a a' : α} {Q : Finset α} (ha : a ∈ Q) (ha' : a' ∈ Q) (hne : a ≠ a') (hk : k ∉ Q) (hk' : k' ∉ Q)
    (hkk : k ≠ k') : fl k a (fl k' a' Q) = insert k (insert k' ((Q.erase a).erase a')) := by
  have h1 : a ≠ k' := fun e => hk' (e ▸ ha)
  rw [fl_eq ha' hk', fl_eq (mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)), erase_insert_of_ne h1.symm, erase_right_comm]
  rw [mem_insert, mem_erase]
  rintro (e | e)
  · exact hkk e
  · exact hk e.2

/-- Three dead points: the eight halves obtained by flips of three matched pairs. -/
private theorem eight {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {I U : Finset α} {ι : α → α}
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) (hI : I.card ≤ 2) {k₁ k₂ k₃ : α}
    (h1 : k₁ ∈ U \ I) (h2 : k₂ ∈ U \ I) (h3 : k₃ ∈ U \ I) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (d3 : {k₃} ∉ D)
    (n12 : k₁ ≠ k₂) (n13 : k₁ ≠ k₃) (n23 : k₂ ≠ k₃) {q : Finset α × Finset α} (hq : Hf I U ι q)
    (a1 : ι k₁ ∈ q.1) (a2 : ι k₂ ∈ q.1) (a3 : ι k₃ ∈ q.1) :
    0 ≤ (vv (GG D R q) + vv (GG D R (tf k₁ (ι k₁) q)) +
        (vv (GG D R (tf k₂ (ι k₂) q)) + vv (GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) q))))) +
      (vv (GG D R (tf k₃ (ι k₃) q)) + vv (GG D R (tf k₁ (ι k₁) (tf k₃ (ι k₃) q))) +
        (vv (GG D R (tf k₂ (ι k₂) (tf k₃ (ι k₃) q))) + vv (GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) (tf k₃ (ι k₃) q)))))) := by
  have inj : ∀ x ∈ U \ I, ∀ y ∈ U \ I, x ≠ y → ι x ≠ ι y := fun x hx y hy hn e =>
    hn (by rw [← (hι x hx).2, e, (hι y hy).2])
  have m12 := inj _ h1 _ h2 n12
  have m13 := inj _ h1 _ h3 n13
  have m23 := inj _ h2 _ h3 n23
  have o1 : k₁ ∉ q.1 := fun h => (hq.2.2.2.2 _ h1).mp h a1
  have o2 : k₂ ∉ q.1 := fun h => (hq.2.2.2.2 _ h2).mp h a2
  have o3 : k₃ ∉ q.1 := fun h => (hq.2.2.2.2 _ h3).mp h a3
  have p1 := hq.flip hι h1
  have p2 := hq.flip hι h2
  have p3 := hq.flip hι h3
  have p12 := p2.flip hι h1
  have p13 := p3.flip hι h1
  have p23 := p3.flip hι h2
  have p123 := p23.flip hι h1
  have e1 : (tf k₁ (ι k₁) q).1 = insert k₁ (q.1.erase (ι k₁)) := fl_eq a1 o1
  have e2 : (tf k₂ (ι k₂) q).1 = insert k₂ (q.1.erase (ι k₂)) := fl_eq a2 o2
  have e3 : (tf k₃ (ι k₃) q).1 = insert k₃ (q.1.erase (ι k₃)) := fl_eq a3 o3
  have e12 : (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).1 = _ := fl2 a1 a2 m12 o1 o2 n12
  have e13 : (tf k₁ (ι k₁) (tf k₃ (ι k₃) q)).1 = _ := fl2 a1 a3 m13 o1 o3 n13
  have e23 : (tf k₂ (ι k₂) (tf k₃ (ι k₃) q)).1 = _ := fl2 a2 a3 m23 o2 o3 n23
  have two : ∀ p, Hf I U ι p → ∀ k ∈ U \ I, {k} ∉ D → k ∉ p.1 → GG D R p = 2 * xs D R p.1 := fun p hp k hk hd hkp =>
    GG_two (not_lt.mpr (deadpos F hp.2.1 ((hp.not2 hk).mpr hkp) hd))
  have w0 := two _ hq _ h1 d1 o1
  have w1 := two _ p1 _ h2 d2 (by rw [e1]; simp [n12.symm, o2])
  have w2 := two _ p2 _ h1 d1 (by rw [e2]; simp [n12, o1])
  have w3 := two _ p3 _ h1 d1 (by rw [e3]; simp [n13, o1])
  have w12 := two _ p12 _ h3 d3 (by rw [e12]; simp [n13.symm, n23.symm, o3])
  have w13 := two _ p13 _ h2 d2 (by rw [e13]; simp [n12.symm, n23, o2])
  have w23 := two _ p23 _ h1 d1 (by rw [e23]; simp [n12, n13, o1])
  have b1 : 0 ≤ xs D R (tf k₁ (ι k₁) q).1 := deadpos F p1.1 (by rw [e1]; exact mem_insert_self _ _) d1
  have b2 : 0 ≤ xs D R (tf k₂ (ι k₂) q).1 := deadpos F p2.1 (by rw [e2]; exact mem_insert_self _ _) d2
  have b3 : 0 ≤ xs D R (tf k₃ (ι k₃) q).1 := deadpos F p3.1 (by rw [e3]; exact mem_insert_self _ _) d3
  have b12 : 0 ≤ xs D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).1 := deadpos F p12.1 (by rw [e12]; exact mem_insert_self _ _) d1
  have b13 : 0 ≤ xs D R (tf k₁ (ι k₁) (tf k₃ (ι k₃) q)).1 := deadpos F p13.1 (by rw [e13]; exact mem_insert_self _ _) d1
  have b23 : 0 ≤ xs D R (tf k₂ (ι k₂) (tf k₃ (ι k₃) q)).1 := deadpos F p23.1 (by rw [e23]; exact mem_insert_self _ _) d2
  have b123 : 0 ≤ GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) (tf k₃ (ι k₃) q))) := by
    have ne : ∀ x ∈ q.1, x ≠ k₁ ∧ x ≠ k₂ ∧ x ≠ k₃ := fun x hx =>
      ⟨fun e => o1 (e ▸ hx), fun e => o2 (e ▸ hx), fun e => o3 (e ▸ hx)⟩
    refine low3 F p123.1 p123.2.1 (by rw [p123.2.2.1]; exact hI) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) ?_ ?_ ?_ d1 d2 d3 n12 n13 n23
    · refine mem_fl_left.mpr ?_
      rw [e23]
      simp [m12, m13, a1]
    · refine (mem_fl_ne n12.symm (ne _ a1).2.1.symm).mpr ?_
      rw [e23]; exact mem_insert_self _ _
    · refine (mem_fl_ne n13.symm (ne _ a1).2.2.symm).mpr ?_
      rw [e23]; exact mem_insert_of_mem (mem_insert_self _ _)
  rw [w0, w1, w2, w3, w12, w13, w23]
  have c1 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₁ (ι k₁) q).1)
  have c2 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₂ (ι k₂) q).1)
  have c3 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₃ (ι k₃) q).1)
  have c12 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).1)
  have c13 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₁ (ι k₁) (tf k₃ (ι k₃) q)).1)
  have c23 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (tf k₂ (ι k₂) (tf k₃ (ι k₃) q)).1)
  have c123 := vv_nonneg b123
  by_cases hx : xs D R q.1 < 0
  swap
  · have c0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R q.1)
    linarith
  obtain ⟨_, _, hs, hlow, _⟩ := centre F hq.1 hx
  have c0 := vv_low (by omega : -12 ≤ 2 * xs D R q.1)
  have s1 := vv_two (e1 ▸ flip1 F hq.1 hx a1 d1)
  have s2 := vv_two (e2 ▸ flip1 F hq.1 hx a2 d2)
  have s3 := vv_two (e3 ▸ flip1 F hq.1 hx a3 d3)
  have t12 := fun h => vv_four (e12 ▸ flip2 F hq.1 hx a1 a2 m12 d1 d2 h)
  have t13 := fun h => vv_four (e13 ▸ flip2 F hq.1 hx a1 a3 m13 d1 d3 h)
  have t23 := fun h => vv_four (e23 ▸ flip2 F hq.1 hx a2 a3 m23 d2 d3 h)
  have sub : ∀ {T : Finset α} {k k' a a' x}, T ⊆ insert k (insert k' ((q.1.erase a).erase a')) → x ∈ T →
      x = k ∨ x = k' ∨ x ∈ q.1 := fun h hx => by
    rcases mem_insert.mp (h hx) with e | e
    · exact Or.inl e
    · rcases mem_insert.mp e with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (mem_of_mem_erase (mem_of_mem_erase e)))
  have no : ∀ {T T' : Finset α} {k}, T ∈ D → T' ∈ D → k ∈ T → k ∈ T' → {k} ∉ D →
      (∀ x, x ∈ T → x ∈ T' → x = k ∨ x ∈ q.1) → False := fun hT hT' hk hk' hd h =>
    nodead F (F.cl _ hT _ hT') (mem_inter.mpr ⟨hk, hk'⟩) hd fun x hx hxk =>
      hs x ((h x (mem_inter.mp hx).1 (mem_inter.mp hx).2).resolve_left hxk)
  by_cases j12 : ∃ T ∈ D, T ⊆ insert k₁ (insert k₂ ((q.1.erase (ι k₁)).erase (ι k₂))) ∧ k₁ ∈ T ∧ k₂ ∈ T
  · obtain ⟨T, hT, hTs, u1, u2⟩ := j12
    have r13 := t13 fun T' hT' hTs' v1 v3 => no hT hT' u1 v1 d1 fun x hx hx' => by
      rcases sub hTs hx with e | e | e
      · exact Or.inl e
      · rcases sub hTs' hx' with e' | e' | e'
        · exact Or.inl e'
        · exact absurd (e.symm.trans e') n23
        · exact Or.inr e'
      · exact Or.inr e
    have r23 := t23 fun T' hT' hTs' v2 v3 => no hT hT' u2 v2 d2 fun x hx hx' => by
      rcases sub hTs hx with e | e | e
      · rcases sub hTs' hx' with e' | e' | e'
        · exact Or.inl e'
        · exact absurd (e.symm.trans e') n13
        · exact Or.inr e'
      · exact Or.inl e
      · exact Or.inr e
    linarith
  · have r12 := t12 fun T hT hTs u1 u2 => j12 ⟨T, hT, hTs, u1, u2⟩
    by_cases j13 : ∃ T ∈ D, T ⊆ insert k₁ (insert k₃ ((q.1.erase (ι k₁)).erase (ι k₃))) ∧ k₁ ∈ T ∧ k₃ ∈ T
    · obtain ⟨T, hT, hTs, u1, u3⟩ := j13
      have r23 := t23 fun T' hT' hTs' v2 v3 => no hT hT' u3 v3 d3 fun x hx hx' => by
        rcases sub hTs hx with e | e | e
        · rcases sub hTs' hx' with e' | e' | e'
          · exact absurd (e.symm.trans e') n12
          · exact Or.inl e'
          · exact Or.inr e'
        · exact Or.inl e
        · exact Or.inr e
      linarith
    · have r13 := t13 fun T hT hTs u1 u3 => j13 ⟨T, hT, hTs, u1, u3⟩
      linarith

/-- The cube total is nonnegative if three matched points are not members. -/
private theorem dead3 {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {I U : Finset α} {ι : α → α}
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) (hI : I.card ≤ 2) {k₁ k₂ k₃ : α}
    (h1 : k₁ ∈ U \ I) (h2 : k₂ ∈ U \ I) (h3 : k₃ ∈ U \ I) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (d3 : {k₃} ∉ D)
    (n12 : k₁ ≠ k₂) (n13 : k₁ ≠ k₃) (n23 : k₂ ≠ k₃) (l1 : {ι k₁} ∈ D) (l2 : {ι k₂} ∈ D) (l3 : {ι k₃} ∈ D)
    (Z : Finset (Finset α × Finset α)) (hZ : ∀ q ∈ Z, Hf I U ι q) (hZ' : ∀ q, Hf I U ι q → q ∈ Z) :
    0 ≤ ∑ q ∈ Z, vv (GG D R q) := by
  have inj : ∀ x ∈ U \ I, ∀ y ∈ U \ I, x ≠ y → ι x ≠ ι y := fun x hx y hy hn e =>
    hn (by rw [← (hι x hx).2, e, (hι y hy).2])
  have ne : ∀ {k k'}, {ι k} ∈ D → {k'} ∉ D → ι k ≠ k' := fun h h' e => h' (e ▸ h)
  have st : ∀ k ∈ U \ I, ∀ q ∈ Z, tf k (ι k) q ∈ Z := fun k hk q hq => hZ' _ ((hZ q hq).flip hι hk)
  have own : ∀ k ∈ U \ I, ∀ q ∈ Z, ι k ∈ (tf k (ι k) q).1 ↔ ¬ ι k ∈ q.1 := fun k hk q hq =>
    mem_fl_right.trans ((hZ q hq).2.2.2.2 k hk)
  rw [pair_sum Z (fun q => ι k₁ ∈ q.1) (tf k₁ (ι k₁)) _ (st _ h1) (fun q _ => tf_tf _ _ q) (own _ h1),
    pair_sum (Z.filter fun q => ι k₁ ∈ q.1) (fun q => ι k₂ ∈ q.1) (tf k₂ (ι k₂)) _
      (fun q hq => ?_) (fun q _ => tf_tf _ _ q) (fun q hq => own _ h2 q (mem_filter.mp hq).1),
    pair_sum ((Z.filter fun q => ι k₁ ∈ q.1).filter fun q => ι k₂ ∈ q.1) (fun q => ι k₃ ∈ q.1) (tf k₃ (ι k₃)) _
      (fun q hq => ?_) (fun q _ => tf_tf _ _ q) (fun q hq => own _ h3 q (mem_filter.mp (mem_filter.mp hq).1).1)]
  · refine sum_nonneg fun q hq => ?_
    obtain ⟨hq, a3⟩ := mem_filter.mp hq
    obtain ⟨hq, a2⟩ := mem_filter.mp hq
    obtain ⟨hq, a1⟩ := mem_filter.mp hq
    exact eight F hι hI h1 h2 h3 d1 d2 d3 n12 n13 n23 (hZ q hq) a1 a2 a3
  · obtain ⟨hq, a2⟩ := mem_filter.mp hq
    obtain ⟨hq, a1⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨st _ h3 q hq, (mem_fl_ne (ne l1 d3) (inj _ h1 _ h3 n13)).mpr a1⟩,
      (mem_fl_ne (ne l2 d3) (inj _ h2 _ h3 n23)).mpr a2⟩
  · obtain ⟨hq, a1⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨st _ h2 q hq, (mem_fl_ne (ne l1 d2) (inj _ h1 _ h2 n12)).mpr a1⟩

end Dead

/-- Cube total: two common points, exactly one point of `M` is not a member. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ)
    (g : Finset (Fin n) → Finset (Fin n) → ℤ) (ι : Fin n → Fin n),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    (∀ Q M, g Q M = ∑ k ∈ Q.filter (· ∈ R), u M k * e Q k) →
    ∀ N M : Finset (Fin n), N.card = 6 → M.card = 6 → (N ∩ M).card = 2 → (∃ k ∈ M, {k} ∉ D ∧ ∀ k₂ ∈ M, {k₂} ∉ D → k₂ = k) →
      ∑ k ∈ N.filter (· ∈ R), e N k < 0 → g N M + g M N < 0 → N ⊆ R → N ∈ D → (∀ k ∈ N, {k} ∈ D) →
      (∃ c ∈ N ∩ M, e N c < 0 ∧ ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2) →
      (∀ k ∈ (N ∪ M) \ (N ∩ M), ι k ∈ (N ∪ M) \ (N ∩ M) ∧ ι (ι k) = k ∧ (k ∈ N ↔ ι k ∉ N)) →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = N ∩ M ∧ q.1 ∪ q.2 = N ∪ M ∧
            ∀ k ∈ (N ∪ M) \ (N ∩ M), (k ∈ q.1 ↔ ι k ∉ q.1)),
        max (min (g q.1 q.2) 12) (g q.1 q.2 - 12)

/-- Cube total: two common points, exactly two points of `M` are not members. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ)
    (g : Finset (Fin n) → Finset (Fin n) → ℤ) (ι : Fin n → Fin n),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    (∀ Q M, g Q M = ∑ k ∈ Q.filter (· ∈ R), u M k * e Q k) →
    ∀ N M : Finset (Fin n), N.card = 6 → M.card = 6 → (N ∩ M).card = 2 → (∃ k ∈ M, ∃ k₂ ∈ M, k ≠ k₂ ∧ {k} ∉ D ∧ {k₂} ∉ D ∧
        ∀ k₃ ∈ M, {k₃} ∉ D → k₃ = k ∨ k₃ = k₂) →
      ∑ k ∈ N.filter (· ∈ R), e N k < 0 → g N M + g M N < 0 → N ⊆ R → N ∈ D → (∀ k ∈ N, {k} ∈ D) →
      (∃ c ∈ N ∩ M, e N c < 0 ∧ ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2) →
      (∀ k ∈ (N ∪ M) \ (N ∩ M), ι k ∈ (N ∪ M) \ (N ∩ M) ∧ ι (ι k) = k ∧ (k ∈ N ↔ ι k ∉ N)) →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = N ∩ M ∧ q.1 ∪ q.2 = N ∪ M ∧
            ∀ k ∈ (N ∪ M) \ (N ∩ M), (k ∈ q.1 ↔ ι k ∉ q.1)),
        max (min (g q.1 q.2) 12) (g q.1 q.2 - 12)

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro l₁ l₂ n D R e u g ι h0 hD h6 hat hrep huni he hu hg N M hN hM hI hl hx hneg hNR hND hNs hc hι
  obtain ⟨k₁, m1, d1⟩ := hl
  by_cases A : ∀ k₂ ∈ M, {k₂} ∉ D → k₂ = k₁
  · exact l₁ n D R e u g ι h0 hD h6 hat hrep huni he hu hg N M hN hM hI ⟨k₁, m1, d1, A⟩ hx hneg hNR hND hNs hc hι
  push Not at A
  obtain ⟨k₂, m2, d2, n12⟩ := A
  by_cases B : ∀ k₃ ∈ M, {k₃} ∉ D → k₃ = k₁ ∨ k₃ = k₂
  · exact l₂ n D R e u g ι h0 hD h6 hat hrep huni he hu hg N M hN hM hI ⟨k₁, m1, k₂, m2, n12.symm, d1, d2, B⟩
      hx hneg hNR hND hNs hc hι
  push Not at B
  obtain ⟨k₃, m3, d3, n13, n23⟩ := B
  have F : Fam D R := ⟨h0, hD, hat, hrep, huni⟩
  obtain rfl : e = ee D := funext fun Q => funext fun k => he Q k
  obtain rfl : u = uu D R := funext fun Q => funext fun k => hu Q k
  have hgg : ∀ q : Finset (Fin n) × Finset (Fin n), max (min (g q.1 q.2) 12) (g q.1 q.2 - 12) = vv (GG D R q) :=
    fun q => by rw [hg q.1 q.2]; rfl
  have mem : ∀ k ∈ M, {k} ∉ D → k ∈ (N ∪ M) \ (N ∩ M) ∧ {ι k} ∈ D := by
    intro k hk hd
    have hkN : k ∉ N := fun h => hd (hNs k h)
    have hkU : k ∈ (N ∪ M) \ (N ∩ M) :=
      mem_sdiff.mpr ⟨mem_union_right _ hk, fun h => hkN (mem_inter.mp h).1⟩
    refine ⟨hkU, hNs _ ?_⟩
    by_contra h
    exact hkN ((hι k hkU).2.2.mpr h)
  rw [sum_congr rfl fun q _ => hgg q]
  refine dead3 F (I := N ∩ M) (U := N ∪ M) (ι := ι) (fun x hx => ⟨(hι x hx).1, (hι x hx).2.1⟩) (by omega)
    (mem k₁ m1 d1).1 (mem k₂ m2 d2).1 (mem k₃ m3 d3).1 d1 d2 d3 n12.symm n13.symm n23.symm
    (mem k₁ m1 d1).2 (mem k₂ m2 d2).2 (mem k₃ m3 d3).2 _ (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨a, b⟩ := mem_filter.mp hq
    obtain ⟨a1, a2⟩ := mem_product.mp a
    exact ⟨(mem_powersetCard.mp a1).2, (mem_powersetCard.mp a2).2, b.1, b.2.1, b.2.2⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hq.1⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hq.2.1⟩⟩, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩

end OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

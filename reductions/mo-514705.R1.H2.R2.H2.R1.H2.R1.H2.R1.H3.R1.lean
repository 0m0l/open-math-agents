import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1 of step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3
-- Credit: @bigdegenenergy

/-!
# Local totals over pairs of six-point sets: the disjoint case

The target has at most three common points. The case without common points is proved here. The totals are
then `2 * ∑ x(Q)` over the halves `Q` of a set of twelve points, where `x(Q)` is the total of `e Q`.

* `classify`: a set with negative total has one of 381 families; a branch and bound search over the
  families closed under intersection finds them (`srch`, `run_sound`). So `x(Q) ≥ -6`, all the points of
  `Q` are members, and there is a centre `c`: a member inside `Q` without `c` has at most two points.
* `exchange`: if the centre of a negative set is replaced by a point outside it, the total is at least six.
* `core0`: each negative half has six such exchanges. A half is the exchange of at most six negative
  halves, one for each of its points: two negative sets which agree without their centres are equal, or
  else their intersection is a member with five points and without the centre. So there are at least as many
  halves with total at least six as negative halves.

What is left: `H1` with three common points, and `H2` with one or two. In these cases the centre can be a
common point, and the factor `u` matters.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1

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

/-- The centre is replaced by a new point: the total is at least six. -/
private theorem exchange {D : Finset (Finset α)} {R N : Finset α} (F : Fam D R) (hN : N.card = 6) (hR : N ⊆ R)
    (hND : N ∈ D) (hs : ∀ k ∈ N, {k} ∈ D) {c : α} (hc : c ∈ N)
    (hc2 : ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2) {b : α} (hb : b ∉ N) :
    6 ≤ xs D R (insert b (N.erase c)) := by
  set Q := insert b (N.erase c) with hQ
  have hbe : b ∉ N.erase c := fun h => hb (mem_of_mem_erase h)
  have h5 : (N.erase c).card = 5 := by rw [card_erase_of_mem hc, hN]
  have hQR : 5 ≤ (Q ∩ R).card := by
    rw [← h5]
    exact card_le_card fun k hk => mem_inter.mpr ⟨mem_insert_of_mem hk, hR (mem_of_mem_erase hk)⟩
  have hT (T) (hT : T ∈ D) (hTQ : T ⊆ Q) : 2 * (T ∩ R).card ≤ (Q ∩ R).card := by
    have h1 : (T ∩ N).card ≤ 2 := by
      refine hc2 _ (F.cl T hT N hND) inter_subset_right fun h => ?_
      rcases mem_insert.mp (hTQ (mem_inter.mp h).1) with e | e
      · exact hb (e ▸ hc)
      · exact notMem_erase c N e
    by_cases hbR : b ∈ R
    · have h2 : (Q ∩ R).card = 6 := by
        have : Q ∩ R = Q := inter_eq_left.mpr fun k hk => by
          rcases mem_insert.mp hk with rfl | hk
          · exact hbR
          · exact hR (mem_of_mem_erase hk)
        rw [this, hQ, card_insert_of_notMem hbe, h5]
      have h3 : T ∩ R ⊆ insert b (T ∩ N) := fun k hk => by
        obtain ⟨a, _⟩ := mem_inter.mp hk
        rcases mem_insert.mp (hTQ a) with rfl | e
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨a, mem_of_mem_erase e⟩)
      have := (card_le_card h3).trans (card_insert_le _ _)
      omega
    · have h3 : T ∩ R ⊆ T ∩ N := fun k hk => by
        obtain ⟨a, a'⟩ := mem_inter.mp hk
        rcases mem_insert.mp (hTQ a) with rfl | e
        · exact absurd a' hbR
        · exact mem_inter.mpr ⟨a, mem_of_mem_erase e⟩
      have := card_le_card h3
      omega
  obtain ⟨t, ht⟩ : (N.erase c).Nonempty := card_pos.mp (by omega)
  have htD := hs t (mem_of_mem_erase ht)
  have hsub : ({∅, {t}} : Finset (Finset α)) ⊆ D.filter (· ⊆ Q) := by
    intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · exact mem_filter.mpr ⟨F.zero, empty_subset _⟩
    · rw [mem_singleton.mp hT]
      exact mem_filter.mpr ⟨htD, singleton_subset_iff.mpr (mem_insert_of_mem ht)⟩
  rw [xs_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun T hT' _ => ?_)
  · rw [sum_pair (singleton_ne_empty t).symm]
    have h1 : (({t} : Finset α) ∩ R).card ≤ 1 := (card_le_card inter_subset_left).trans (card_singleton t).le
    rw [empty_inter, card_empty]
    push_cast
    have a1 : (5 : ℤ) ≤ (Q ∩ R).card := by exact_mod_cast hQR
    have a2 : ((({t} : Finset α) ∩ R).card : ℤ) ≤ 1 := by exact_mod_cast h1
    linarith
  · obtain ⟨a, a'⟩ := mem_filter.mp hT'
    have : (2 * (T ∩ R).card : ℤ) ≤ (Q ∩ R).card := by exact_mod_cast hT T a a'
    linarith

private theorem core0 [Fintype α] {D : Finset (Finset α)} {R P P' : Finset α} (F : Fam D R) (hI : P ∩ P' = ∅) :
    0 ≤ ∑ q ∈ (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'), GG D R q := by
  classical
  rw [hI]
  set S := (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = ∅ ∧ q.1 ∪ q.2 = P ∪ P') with hS
  have mS (q : Finset α × Finset α) : q ∈ S ↔ q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = ∅ ∧ q.1 ∪ q.2 = P ∪ P' := by
    simp [hS, mem_powersetCard, and_assoc]
  have hdis (q) (hq : q ∈ S) (k) (h1 : k ∈ q.1) (h2 : k ∈ q.2) : False := by
    have := mem_inter.mpr ⟨h1, h2⟩
    rw [((mS q).mp hq).2.2.1] at this
    exact notMem_empty k this
  have ext1 (q q') (hq : q ∈ S) (hq' : q' ∈ S) (e : q.1 = q'.1) : q = q' := by
    refine Prod.ext e ?_
    ext k
    have h1 : k ∈ q.1 ∪ q.2 ↔ k ∈ q'.1 ∪ q'.2 := by rw [((mS q).mp hq).2.2.2, ((mS q').mp hq').2.2.2]
    have h2 := hdis q hq k
    have h3 := hdis q' hq' k
    rw [mem_union, mem_union, e] at h1
    rw [e] at h2
    constructor
    · intro h; exact (h1.mp (Or.inr h)).resolve_left fun h' => h2 h' h
    · intro h; exact (h1.mpr (Or.inr h)).resolve_left fun h' => h3 h' h
  have hG : ∑ q ∈ S, GG D R q = 2 * ∑ q ∈ S, xs D R q.1 := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [GG, xs, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [uu, if_neg fun h => not_lt.mpr (ee_nonneg fun h' => hdis q hq k (mem_filter.mp hk).1 h') h.2]
  rw [hG]
  let A := S.filter fun q => xs D R q.1 < 0
  let B := S.filter fun q => 6 ≤ xs D R q.1
  have cen : ∀ q ∈ A, ∃ c ∈ q.1, ∀ T ∈ D, T ⊆ q.1 → c ∉ T → T.card ≤ 2 := fun q hq =>
    (centre F ((mS q).mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2).2.2.2.2
  have hne : ∀ q ∈ A, Nonempty α := fun q hq => ⟨(cen q hq).choose⟩
  by_cases hA : A = ∅
  · refine mul_nonneg (by norm_num) (sum_nonneg fun q hq => ?_)
    by_contra h
    have : q ∈ A := mem_filter.mpr ⟨hq, not_le.mp h⟩
    rw [hA] at this; exact notMem_empty q this
  obtain ⟨q0, hq0⟩ := nonempty_iff_ne_empty.mpr hA
  have := hne q0 hq0
  choose! c c1 c2 using cen
  let r : Finset α × Finset α → Finset α × Finset α → Prop := fun q q' => ∃ b ∈ q.2, q'.1 = insert b (q.1.erase (c q))
  have key : A.card * 6 ≤ B.card * 6 := by
    refine card_mul_le_card_mul r (fun q hq => ?_) fun q' hq' => ?_
    · obtain ⟨hqS, hqx⟩ := mem_filter.mp hq
      obtain ⟨u1, u2, u3, u4⟩ := (mS q).mp hqS
      obtain ⟨hR, hND, hs, _, _⟩ := centre F u1 hqx
      have hcq := c1 q hq
      have hb1 (b) (hb : b ∈ q.2) : b ∉ q.1 := fun h => hdis q hqS b h hb
      have hcq2 : c q ∉ q.2 := fun h => hdis q hqS _ hcq h
      have inj : Set.InjOn (fun b => (insert b (q.1.erase (c q)), insert (c q) (q.2.erase b))) (q.2 : Set α) := by
        intro b hb b' hb' e
        have e1 : insert b (q.1.erase (c q)) = insert b' (q.1.erase (c q)) := congrArg Prod.fst e
        have : b ∈ insert b' (q.1.erase (c q)) := e1 ▸ mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right fun h => hb1 b hb (mem_of_mem_erase h)
      rw [← u2, ← card_image_of_injOn inj]
      refine card_le_card fun q' hq' => ?_
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hq'
      have hbN := hb1 b hb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mS _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩, b, hb, rfl⟩
      · change (insert b (q.1.erase (c q))).card = 6
        rw [card_insert_of_notMem fun h => hbN (mem_of_mem_erase h), card_erase_of_mem hcq, u1]
      · change (insert (c q) (q.2.erase b)).card = 6
        rw [card_insert_of_notMem fun h => hcq2 (mem_of_mem_erase h), card_erase_of_mem hb, u2]
      · refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
        obtain ⟨k1, k2⟩ := mem_inter.mp hk
        rcases mem_insert.mp k1 with rfl | k1 <;> rcases mem_insert.mp k2 with k2 | k2
        · exact hbN (k2 ▸ hcq)
        · exact notMem_erase _ _ k2
        · exact (mem_erase.mp k1).1 k2
        · exact hdis q hqS k (mem_of_mem_erase k1) (mem_of_mem_erase k2)
      · rw [← u4]
        ext k
        simp only [mem_union, mem_insert, mem_erase]
        by_cases e1 : k = b
        · subst e1; simp [hb]
        · by_cases e2 : k = c q
          · subst e2; simp [hcq]
          · simp [e1, e2]
      · exact exchange F u1 hR hND hs hcq (c2 q hq) hbN
    · obtain ⟨hqS, _⟩ := mem_filter.mp hq'
      rw [← ((mS q').mp hqS).1]
      have ex : ∀ q ∈ A.bipartiteBelow r q', ∃ b ∈ q.2, q'.1 = insert b (q.1.erase (c q)) :=
        fun q hq => (mem_filter.mp hq).2
      choose! g g1 g2 using ex
      refine card_le_card_of_injOn g (fun q hq => ?_) fun q hq p hp e => ?_
      · rw [mem_coe, g2 q hq]; exact mem_insert_self _ _
      · have hqA := (mem_filter.mp hq).1
        have hpA := (mem_filter.mp hp).1
        obtain ⟨hqS, hqx⟩ := mem_filter.mp hqA
        obtain ⟨hpS, hpx⟩ := mem_filter.mp hpA
        have a1 : q'.1.erase (g q) = q.1.erase (c q) := by
          rw [g2 q hq, erase_insert fun h => hdis q hqS _ (mem_of_mem_erase h) (g1 q hq)]
        have a2 : q'.1.erase (g p) = p.1.erase (c p) := by
          rw [g2 p hp, erase_insert fun h => hdis p hpS _ (mem_of_mem_erase h) (g1 p hp)]
        have a3 : q.1.erase (c q) = p.1.erase (c p) := by rw [← a1, ← a2, e]
        refine ext1 q p hqS hpS ?_
        by_cases hcc : c q = c p
        · rw [← insert_erase (c1 q hqA), ← insert_erase (c1 p hpA), a3, hcc]
        · exfalso
          have u1 := ((mS q).mp hqS).1
          have h1 : c q ∉ q.1 ∩ p.1 := fun h => by
            have := mem_erase.mpr ⟨hcc, (mem_inter.mp h).2⟩
            rw [← a3] at this
            exact notMem_erase _ _ this
          have h2 := c2 q hqA _ (F.cl _ (centre F u1 hqx).2.1 _ (centre F ((mS p).mp hpS).1 hpx).2.1)
            inter_subset_left h1
          have h3 : q.1.erase (c q) ⊆ q.1 ∩ p.1 := fun k hk =>
            mem_inter.mpr ⟨mem_of_mem_erase hk, mem_of_mem_erase (a3 ▸ hk)⟩
          have h4 := card_le_card h3
          rw [card_erase_of_mem (c1 q hqA), u1] at h4
          omega
  have key' : (A.card : ℤ) ≤ B.card := by exact_mod_cast Nat.le_of_mul_le_mul_right key (by norm_num)
  have low : ∑ q ∈ S, ((if 6 ≤ xs D R q.1 then (6 : ℤ) else 0) - (if xs D R q.1 < 0 then (6 : ℤ) else 0)) ≤
      ∑ q ∈ S, xs D R q.1 := by
    refine sum_le_sum fun q hq => ?_
    by_cases h : xs D R q.1 < 0
    · have := (centre F ((mS q).mp hq).1 h).2.2.2.1
      rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg h]; split_ifs <;> omega
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at low
  simp only [nsmul_eq_mul] at low
  change (B.card : ℤ) * 6 - (A.card : ℤ) * 6 ≤ _ at low
  linarith

end Points

/-- Local totals, three common points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 → (P ∩ P').card = 3 →
      ∑ k ∈ P.filter (· ∈ R), e P k < 0 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k

/-- Local totals, one or two common points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 → 1 ≤ (P ∩ P').card → (P ∩ P').card ≤ 2 →
      ∑ k ∈ P.filter (· ∈ R), e P k < 0 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro l₁ l₂ n D R e u h0 hD h6 hat hrep huni he hu P P' hP hP' hI hx
  by_cases h3 : (P ∩ P').card = 3
  · exact l₁ n D R e u h0 hD h6 hat hrep huni he hu P P' hP hP' h3 hx
  by_cases h1 : 1 ≤ (P ∩ P').card
  · exact l₂ n D R e u h0 hD h6 hat hrep huni he hu P P' hP hP' h1 (by omega) hx
  have F : Fam D R := ⟨h0, hD, hat, hrep, huni⟩
  refine (core0 F (P := P) (P' := P') (card_eq_zero.mp (by omega))).trans_eq (sum_congr rfl fun q _ => ?_)
  refine sum_congr rfl fun k _ => ?_
  have e1 : ∀ Q k, ee D Q k = e Q k := fun Q k => (he Q k).symm
  rw [hu, uu, xs]
  simp only [e1]

end OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1

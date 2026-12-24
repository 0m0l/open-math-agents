import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Local totals over pairs of six-point sets with four or more common points

Let `Q`, `Q'` be six-point sets with at least four common points. It is sufficient to consider one
unordered pair at a time. If neither set has a negative total, the pair gives twice the totals.

* `classify`: a set with negative total has one of 381 families (`tab`), and all its points are members.
  This is a branch and bound search over the families closed under intersection (`srch`, `run_sound`).
* `pair`: the inequality for a negative set and a second set. If both are negative, they have the same
  centres (`centres`). If not, the claim is linear in the second family and the same search proves it.
* The pair can fail only if there are four common points and the two other points of the second set are
  in no member inside it. Then the two mixed pairs give the missing amount (`special`, `half`, `core`).
-/

namespace OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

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
private def key4 : List (ℕ × ℕ × ℕ) := [
  (279, 0, 0), (279, 2, 0), (279, 4, 0), (279, 4, 1),
  (279, 4, 2), (279, 4, 4), (279, 4, 8), (287, 2, 0),
  (287, 4, 0), (311, 2, 0), (311, 4, 0), (319, 4, 0),
  (343, 2, 0), (343, 4, 0), (351, 4, 0), (375, 4, 0),
  (791, 2, 0), (791, 4, 0), (799, 4, 0), (823, 4, 0),
  (855, 4, 0), (1303, 2, 0), (1303, 4, 0), (1311, 4, 0),
  (1335, 4, 0), (1367, 4, 0), (1815, 4, 0), (4375, 2, 0),
  (4375, 4, 0), (4383, 4, 0), (4407, 4, 0), (4439, 4, 0),
  (4887, 4, 0), (5399, 4, 0), (35231, 4, 3), (41399, 4, 5),
  (43799, 4, 9), (43967, 0, 1), (43967, 2, 1), (43967, 4, 1),
  (44031, 2, 1), (44031, 4, 1), (44991, 2, 1), (44991, 4, 1),
  (45055, 4, 1), (48063, 2, 1), (48063, 4, 1), (48127, 4, 1),
  (49087, 4, 1), (49623, 4, 6), (52503, 4, 10), (52703, 0, 2),
  (52703, 2, 2), (52703, 4, 2), (52735, 2, 2), (52735, 4, 2),
  (53215, 2, 2), (53215, 4, 2), (53247, 4, 2), (56799, 2, 2),
  (56799, 4, 2), (56831, 4, 2), (57311, 4, 2), (61719, 4, 12),
  (61943, 0, 4), (61943, 2, 4), (61943, 4, 4), (61951, 2, 4),
  (61951, 4, 4), (62455, 2, 4), (62455, 4, 4), (62463, 4, 4),
  (62967, 2, 4), (62967, 4, 4), (62975, 4, 4), (63479, 4, 4),
  (65303, 0, 8), (65303, 2, 8), (65303, 4, 8), (65311, 2, 8),
  (65311, 4, 8), (65335, 2, 8), (65335, 4, 8), (65343, 4, 8),
  (65367, 2, 8), (65367, 4, 8), (65375, 4, 8), (65399, 4, 8)]
private def key5 : List (ℕ × ℕ × ℕ) := [
  (65815, 0, 0), (65815, 4, 0), (65815, 4, 1), (65815, 4, 2),
  (65815, 4, 4), (65815, 4, 8), (65815, 4, 16), (65823, 2, 0),
  (65847, 2, 0), (65855, 4, 0), (65879, 2, 0), (65887, 4, 0),
  (65911, 4, 0), (66327, 2, 0), (66335, 4, 0), (66359, 4, 0),
  (66391, 4, 0), (66839, 2, 0), (66847, 4, 0), (66871, 4, 0),
  (66903, 4, 0), (67351, 4, 0), (69911, 2, 0), (69919, 4, 0),
  (69943, 4, 0), (69975, 4, 0), (70423, 4, 0), (70935, 4, 0),
  (196887, 2, 0), (196895, 4, 0), (196919, 4, 0), (196951, 4, 0),
  (197399, 4, 0), (197911, 4, 0), (200983, 4, 0), (327959, 2, 0),
  (327967, 4, 0), (327991, 4, 0), (328023, 4, 0), (328471, 4, 0),
  (328983, 4, 0), (332055, 4, 0), (459031, 4, 0), (1114391, 2, 0),
  (1114399, 4, 0), (1114423, 4, 0), (1114455, 4, 0), (1114903, 4, 0),
  (1115415, 4, 0), (1118487, 4, 0), (1245463, 4, 0), (1376535, 4, 0),
  (16843031, 2, 0), (16843039, 4, 0), (16843063, 4, 0), (16843095, 4, 0),
  (16843543, 4, 0), (16844055, 4, 0), (16847127, 4, 0), (16974103, 4, 0),
  (17105175, 4, 0), (17891607, 4, 0), (715893695, 4, 1), (1288555999, 4, 2),
  (1894904311, 4, 4), (2130837271, 4, 8), (2147418391, 4, 16), (2290715039, 4, 3),
  (2694947255, 4, 5), (2852236055, 4, 9), (2863333655, 4, 17), (2863377343, 0, 1),
  (2863377343, 2, 1), (2863377343, 4, 1), (2863377407, 2, 1), (2863377407, 4, 1),
  (2863378367, 2, 1), (2863378367, 4, 1), (2863378431, 4, 1), (2863381439, 2, 1),
  (2863381439, 4, 1), (2863381503, 4, 1), (2863382463, 4, 1), (2863639487, 2, 1),
  (2863639487, 4, 1), (2863639551, 4, 1), (2863640511, 4, 1), (2863643583, 4, 1),
  (2864425919, 2, 1), (2864425919, 4, 1), (2864425983, 4, 1), (2864426943, 4, 1),
  (2864430015, 4, 1), (2864688063, 4, 1), (2880154559, 2, 1), (2880154559, 4, 1),
  (2880154623, 4, 1), (2880155583, 4, 1), (2880158655, 4, 1), (2880416703, 4, 1),
  (2881203135, 4, 1), (3233923543, 4, 6), (3422670103, 4, 10), (3435987223, 4, 18),
  (3436039647, 0, 2), (3436039647, 2, 2), (3436039647, 4, 2), (3436039679, 2, 2),
  (3436039679, 4, 2), (3436040159, 2, 2), (3436040159, 4, 2), (3436040191, 4, 2),
  (3436043743, 2, 2), (3436043743, 4, 2), (3436043775, 4, 2), (3436044255, 4, 2),
  (3436170719, 2, 2), (3436170719, 4, 2), (3436170751, 4, 2), (3436171231, 4, 2),
  (3436174815, 4, 2), (3437088223, 2, 2), (3437088223, 4, 2), (3437088255, 4, 2),
  (3437088735, 4, 2), (3437092319, 4, 2), (3437219295, 4, 2), (3452816863, 2, 2),
  (3452816863, 4, 2), (3452816895, 4, 2), (3452817375, 4, 2), (3452820959, 4, 2),
  (3452947935, 4, 2), (3453865439, 4, 2), (4026659095, 4, 12), (4042326295, 4, 20),
  (4042387959, 0, 4), (4042387959, 2, 4), (4042387959, 4, 4), (4042387967, 2, 4),
  (4042387967, 4, 4), (4042388471, 2, 4), (4042388471, 4, 4), (4042388479, 4, 4),
  (4042388983, 2, 4), (4042388983, 4, 4), (4042388991, 4, 4), (4042389495, 4, 4),
  (4042519031, 2, 4), (4042519031, 4, 4), (4042519039, 4, 4), (4042519543, 4, 4),
  (4042520055, 4, 4), (4042650103, 2, 4), (4042650103, 4, 4), (4042650111, 4, 4),
  (4042650615, 4, 4), (4042651127, 4, 4), (4042781175, 4, 4), (4059165175, 2, 4),
  (4059165175, 4, 4), (4059165183, 4, 4), (4059165687, 4, 4), (4059166199, 4, 4),
  (4059296247, 4, 4), (4059427319, 4, 4), (4278255895, 4, 24), (4278320919, 0, 8),
  (4278320919, 2, 8), (4278320919, 4, 8), (4278320927, 2, 8), (4278320927, 4, 8),
  (4278320951, 2, 8), (4278320951, 4, 8), (4278320959, 4, 8), (4278320983, 2, 8),
  (4278320983, 4, 8), (4278320991, 4, 8), (4278321015, 4, 8), (4278451991, 2, 8),
  (4278451991, 4, 8), (4278451999, 4, 8), (4278452023, 4, 8), (4278452055, 4, 8),
  (4278583063, 2, 8), (4278583063, 4, 8), (4278583071, 4, 8), (4278583095, 4, 8),
  (4278583127, 4, 8), (4278714135, 4, 8), (4279369495, 2, 8), (4279369495, 4, 8),
  (4279369503, 4, 8), (4279369527, 4, 8), (4279369559, 4, 8), (4279500567, 4, 8),
  (4279631639, 4, 8), (4294902039, 0, 16), (4294902039, 2, 16), (4294902039, 4, 16),
  (4294902047, 2, 16), (4294902047, 4, 16), (4294902071, 2, 16), (4294902071, 4, 16),
  (4294902079, 4, 16), (4294902103, 2, 16), (4294902103, 4, 16), (4294902111, 4, 16),
  (4294902135, 4, 16), (4294902551, 2, 16), (4294902551, 4, 16), (4294902559, 4, 16),
  (4294902583, 4, 16), (4294902615, 4, 16), (4294903063, 2, 16), (4294903063, 4, 16),
  (4294903071, 4, 16), (4294903095, 4, 16), (4294903127, 4, 16), (4294903575, 4, 16),
  (4294906135, 2, 16), (4294906135, 4, 16), (4294906143, 4, 16), (4294906167, 4, 16),
  (4294906199, 4, 16), (4294906647, 4, 16), (4294907159, 4, 16)]
private def three4 : List ℕ := [7, 11, 13, 14]
private def three5 : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]
private def runB (i rho r A x z : ℕ) : Bool :=
  run (fun t => 2 * r + 2 * pc (Nat.land t z)) (fun t => pc z + 4 * pc t) (fun _ => false)
    (fun t => cond (Nat.blt t (2 ^ i)) (bt A t) (cond (Nat.beq (pc t) 1) (Nat.beq (Nat.land t rho) t) false))
    (fun t => cond (Nat.blt t (2 ^ i)) false (cond (Nat.ble 2 (pc t)) (cond (Nat.beq (Nat.land t rho) t)
      (cond (bt A (Nat.land t (2 ^ i - 1))) (Nat.blt (2 * r + 2 * pc (Nat.land t z)) (pc z + 4 * pc t)) false) false) false)) (2 * x) 12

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
private def sh (s : ℕ) : ℕ := cond (Nat.blt s 16) s (s + 16)
private def ngs (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (tot M + a) a) 0
private def ngi (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (2 * inn M k + a) a) 0
private def kt1 (M : ℕ) : Bool := key4.elem (M % 65536, xx M, zm M 4) && key5.elem (M % 4294967296, xx M, zm M 5)
private def kt2 (M : ℕ) : Bool := bt M 63 && Nat.blt (6 * tot M) (2 * sin M) && Nat.ble (2 * sin M) (6 * tot M + 6) &&
  (List.range 6).all (fun j => bt M (2 ^ j)) && Nat.ble (4 * sin M + ngs M) (12 * tot M + ngi M)
private def kt4 (M : ℕ) : Bool := (!bt M 15 || (Nat.beq (zm M 6) (tri (M % 65536) three4) && !ng M 4 && !ng M 5)) &&
  (!bt M 31 || (Nat.beq (zm M 6) (tri (M % 4294967296) three5) && !ng M 5))
private def sp1 (M z : ℕ) : ℕ := (List.range 16).foldr (fun s a => cond (bt M s) (8 + 2 * pc (Nat.land s z) + a) a) 0
private def sp2 (M z : ℕ) : ℕ := (List.range 16).foldr (fun s a => cond (bt M s) (pc z + 4 * pc s + a) a) 0
private def sp3 (M : ℕ) : ℕ := (List.range 32).foldr (fun s a => cond (bt M s) (5 + a) a) 0
private def sp4 (M : ℕ) : ℕ := (List.range 32).foldr (fun s a => cond (bt M s) (2 * pc s + a) a) 0
private def sp5 (M : ℕ) : ℕ := (List.range 32).foldr (fun s a => cond (bt M (sh s)) (5 + a) a) 0
private def sp6 (M : ℕ) : ℕ := (List.range 32).foldr (fun s a => cond (bt M (sh s)) (2 * pc s + a) a) 0
private def kt5 (M : ℕ) : Bool := Nat.ble (4 * sin M + sp2 M (zm M 4) + 2 * sp4 M + 2 * sp6 M)
  (12 * tot M + sp1 M (zm M 4) + 2 * sp3 M + 2 * sp5 M)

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
    (key4.all (fun k => cond (runB 4 31 5 k.1 k.2.1 k.2.2) (runB 4 47 5 k.1 k.2.1 k.2.2) false) = true) ∧
    (key5.all (fun k => cond (runB 5 31 5 k.1 k.2.1 k.2.2) (runB 5 63 6 k.1 k.2.1 k.2.2) false) = true) ∧
    (key4.all (fun k => runB 4 63 6 k.1 k.2.1 k.2.2) = true) ∧
    (tab.all (fun M => kt1 M && (kt2 M && (kt4 M && kt5 M))) = true) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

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

private theorem kB4 : key4.all (fun k => cond (runB 4 31 5 k.1 k.2.1 k.2.2) (runB 4 47 5 k.1 k.2.1 k.2.2) false) = true :=
  checks.2.2.2.2.2.1

private theorem kB5 : key5.all (fun k => cond (runB 5 31 5 k.1 k.2.1 k.2.2) (runB 5 63 6 k.1 k.2.1 k.2.2) false) = true :=
  checks.2.2.2.2.2.2.1

private theorem kB6 : key4.all (fun k => runB 4 63 6 k.1 k.2.1 k.2.2) = true :=
  checks.2.2.2.2.2.2.2.1

private theorem kT (M : ℕ) (hM : M ∈ tab) : kt1 M = true ∧ kt2 M = true ∧ kt4 M = true ∧ kt5 M = true := by
  have h := List.all_eq_true.mp checks.2.2.2.2.2.2.2.2 M hM
  simpa only [Bool.and_eq_true] using h
private theorem k1 : tab.all kt1 = true := List.all_eq_true.mpr fun M hM => (kT M hM).1
private theorem k2 : tab.all kt2 = true := List.all_eq_true.mpr fun M hM => (kT M hM).2.1
private theorem k4 : tab.all kt4 = true := List.all_eq_true.mpr fun M hM => (kT M hM).2.2.1
private theorem k5 : tab.all kt5 = true := List.all_eq_true.mpr fun M hM => (kT M hM).2.2.2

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

private theorem range_nd (n : ℕ) : (List.range n).Nodup := List.nodup_range
private theorem range_fin (n : ℕ) : (List.range n).toFinset = range n := by
  ext; simp

private theorem mod_eq {b b' : ℕ → Bool} {M M' : ℕ} (h : ∀ s < 64, b s = bt M s) (h' : ∀ s < 64, b' s = bt M' s)
    {k : ℕ} (hk : k ≤ 64) (e : ∀ s < k, b' s = b s) : M % 2 ^ k = M' % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun s => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hs : s < k
  · rw [← bt_iff, ← bt_iff, ← h s (by omega), ← h' s (by omega), e s hs]
  · simp [hs]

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

/-- Two negative sets with at least four common points have the same centres. -/
private theorem centres {b b' : ℕ → Bool} {M M' : ℕ} (hM : M ∈ tab) (hM' : M' ∈ tab)
    (h : ∀ s < 64, b s = bt M s) (h' : ∀ s < 64, b' s = bt M' s) (i : ℕ) (hi : i = 4 ∨ i = 5)
    (e : ∀ s < 2 ^ i, b' s = b s) (hI : b (2 ^ i - 1) = true) :
    ∀ j < 6, (EE b j < 0 ↔ EE b' j < 0) ∧ (EE b j < 0 → j < i) := by
  have hI' : b' (2 ^ i - 1) = true := by rw [e _ (by rcases hi with rfl | rfl <;> norm_num)]; exact hI
  have g := List.all_eq_true.mp k4 M hM
  have g' := List.all_eq_true.mp k4 M' hM'
  simp only [kt4, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at g g'
  have z := (zm_spec M 6 le_rfl).2
  have z' := (zm_spec M' 6 le_rfl).2
  have fin : zm M 6 = zm M' 6 → (∀ j < 6, ng M j = true → j < i) →
      ∀ j < 6, (EE b j < 0 ↔ EE b' j < 0) ∧ (EE b j < 0 → j < i) := by
    intro e1 e2 j hj
    rw [← ng_iff h, ← ng_iff h']
    refine ⟨⟨fun a => ?_, fun a => ?_⟩, e2 j hj⟩
    · have := (z j).mpr ⟨hj, a⟩
      rw [e1] at this
      exact ((z' j).mp this).2
    · have := (z' j).mpr ⟨hj, a⟩
      rw [← e1] at this
      exact ((z j).mp this).2
  rcases hi with rfl | rfl
  · have m := mod_eq h h' (k := 16) (by norm_num) e
    norm_num at hI hI' m
    rw [h 15 (by norm_num)] at hI
    rw [h' 15 (by norm_num)] at hI'
    obtain ⟨⟨a1, a2⟩, a3⟩ := g.1.resolve_left (by rw [hI]; exact Bool.noConfusion)
    obtain ⟨⟨b1, _⟩, _⟩ := g'.1.resolve_left (by rw [hI']; exact Bool.noConfusion)
    refine fin (by rw [beq_iff'.mp a1, beq_iff'.mp b1, m]) fun j hj hn => ?_
    by_contra hc
    have : j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl
    · rw [a2] at hn; exact Bool.false_ne_true hn
    · rw [a3] at hn; exact Bool.false_ne_true hn
  · have m := mod_eq h h' (k := 32) (by norm_num) e
    norm_num at hI hI' m
    rw [h 31 (by norm_num)] at hI
    rw [h' 31 (by norm_num)] at hI'
    obtain ⟨a1, a2⟩ := g.2.resolve_left (by rw [hI]; exact Bool.noConfusion)
    obtain ⟨b1, _⟩ := g'.2.resolve_left (by rw [hI']; exact Bool.noConfusion)
    refine fin (by rw [beq_iff'.mp a1, beq_iff'.mp b1, m]) fun j hj hn => ?_
    by_contra hc
    have : j = 5 := by omega
    subst this
    rw [a2] at hn; exact Bool.false_ne_true hn

private def X1 (b : ℕ → Bool) : ℤ := ∑ s ∈ range 32, if b s = true then (5 - 2 * (pc s : ℤ)) else 0
private def X2 (b : ℕ → Bool) : ℤ := ∑ s ∈ range 32, if b (sh s) = true then (5 - 2 * (pc s : ℤ)) else 0

/-- The search result for a table entry. -/
private theorem runB_sound {b g : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s)
    {rho : Finset ℕ} (hg : Cod g rho) (i : ℕ) (hi : i = 4 ∨ i = 5)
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

private theorem special {b : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s) :
    0 ≤ 2 * ∑ j ∈ range 6, EE b j + (∑ s ∈ range 16, if b s = true then
      (((2 * 4 + 2 * pc (Nat.land s (zm M 4)) : ℕ) : ℤ) - ((pc (zm M 4) + 4 * pc s : ℕ) : ℤ)) else 0) +
        2 * (X1 b + X2 b) := by
  have k := ble_iff.mp (List.all_eq_true.mp k5 M hM)
  have e1 := fold_sum (bt M) (fun s => 8 + 2 * pc (Nat.land s (zm M 4))) _ (range_nd 16)
  have e2 := fold_sum (bt M) (fun s => pc (zm M 4) + 4 * pc s) _ (range_nd 16)
  have e3 := fold_sum (bt M) (fun _ => 5) _ (range_nd 32)
  have e4 := fold_sum (bt M) (fun s => 2 * pc s) _ (range_nd 32)
  have e5 := fold_sum (fun s => bt M (sh s)) (fun _ => 5) _ (range_nd 32)
  have e6 := fold_sum (fun s => bt M (sh s)) (fun s => 2 * pc s) _ (range_nd 32)
  rw [range_fin] at e1 e2 e3 e4 e5 e6
  change sp1 M (zm M 4) = _ at e1
  change sp2 M (zm M 4) = _ at e2
  change sp3 M = _ at e3
  change sp4 M = _ at e4
  change sp5 M = _ at e5
  change sp6 M = _ at e6
  have f1 : (∑ s ∈ range 16, if b s = true then
      (((2 * 4 + 2 * pc (Nat.land s (zm M 4)) : ℕ) : ℤ) - ((pc (zm M 4) + 4 * pc s : ℕ) : ℤ)) else 0) =
      ((sp1 M (zm M 4) : ℕ) : ℤ) - ((sp2 M (zm M 4) : ℕ) : ℤ) := by
    rw [e1, e2, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [h s (by have := mem_range.mp hs; omega)]
    split_ifs <;> push_cast <;> ring
  have f2 : X1 b = ((sp3 M : ℕ) : ℤ) - ((sp4 M : ℕ) : ℤ) := by
    rw [e3, e4, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, X1]
    refine sum_congr rfl fun s hs => ?_
    rw [h s (by have := mem_range.mp hs; omega)]
    split_ifs <;> push_cast <;> ring
  have f3 : X2 b = ((sp5 M : ℕ) : ℤ) - ((sp6 M : ℕ) : ℤ) := by
    rw [e5, e6, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, X2]
    refine sum_congr rfl fun s hs => ?_
    have h64 : sh s < 64 := (by decide +kernel : ∀ s < 32, sh s < 64) s (mem_range.mp hs)
    rw [h _ h64]
    split_ifs <;> push_cast <;> ring
  rw [f1, f2, f3, EE_sum h]
  have k' : (4 * (sin M : ℤ) + sp2 M (zm M 4) + 2 * sp4 M + 2 * sp6 M) ≤
    12 * tot M + sp1 M (zm M 4) + 2 * sp3 M + 2 * sp5 M := by exact_mod_cast k
  linarith

/-- The local inequality for a pair of sets on labelled points; the first `i` points are common. -/
private theorem pair (i : ℕ) (hi : i = 4 ∨ i = 5) {b g : ℕ → Bool} {rho : Finset ℕ} (hb : Cod b (range 6))
    (hneg : ∑ j ∈ range 6, EE b j < 0) (hg : Cod g rho) (hr : range i ⊆ rho)
    (h1 : ∀ s < 2 ^ i, g s = b s) (h2 : ∀ s < 64, g s = true → b (Nat.land s (2 ^ i - 1)) = true) :
    0 ≤ ∑ j ∈ range 6, (if (∑ k ∈ rho, EE g k < 0 ∧ EE g j < 0) ∧ j < i then (1 : ℤ) else 2) * EE b j +
        ∑ j ∈ rho, (if EE b j < 0 ∧ j < i then (1 : ℤ) else 2) * EE g j ∨
      i = 4 ∧ g 16 = false ∧ g 32 = false ∧ 0 ≤
        ∑ j ∈ range 6, (if (∑ k ∈ rho, EE g k < 0 ∧ EE g j < 0) ∧ j < i then (1 : ℤ) else 2) * EE b j +
        ∑ j ∈ rho, (if EE b j < 0 ∧ j < i then (1 : ℤ) else 2) * EE g j + 2 * (X1 b + X2 b) := by
  obtain ⟨M, hM, h⟩ := classify hb hneg
  obtain ⟨F1, F2, F3, F4⟩ := facts hM h
  have hi6 : i ≤ 6 := by omega
  obtain ⟨z1, z2⟩ := zm_spec M i hi6
  have hi1 : 2 ^ i < 64 ∧ 1 ≤ 2 ^ i := by rcases hi with rfl | rfl <;> norm_num
  by_cases hx : ∑ k ∈ rho, EE g k < 0
  · left
    obtain ⟨M', hM', h'⟩ := classify hg hx
    obtain ⟨G1, G2, G3, G4⟩ := facts hM' h'
    have hrho : rho = range 6 := by
      refine Finset.Subset.antisymm hg.sub fun j hj => ?_
      by_contra hc
      have hj' := mem_range.mp hj
      exact hg.dead j hj' hc (2 ^ j) (by interval_cases j <;> norm_num) (G2 j hj') (bt_pow' j hj')
    have hI : b (2 ^ i - 1) = true := by
      have := h2 63 (by norm_num) G1
      rcases hi with rfl | rfl <;> exact this
    have hc := centres hM hM' h h' i hi h1 hI
    subst hrho
    refine add_nonneg (F4.trans_eq (sum_congr rfl fun j hj => ?_)) (G4.trans_eq (sum_congr rfl fun j hj => ?_))
    · obtain ⟨c1, c2⟩ := hc j (mem_range.mp hj)
      congr 1
      exact if_congr ⟨fun a => ⟨⟨hx, c1.mp a⟩, c2 a⟩, fun a => c1.mpr a.1.2⟩ rfl rfl
    · obtain ⟨c1, c2⟩ := hc j (mem_range.mp hj)
      congr 1
      exact if_congr ⟨fun a => ⟨c1.mpr a, c2 (c1.mpr a)⟩, fun a => c1.mp a.1⟩ rfl rfl
  · have e1 : ∑ j ∈ range 6, (if (∑ k ∈ rho, EE g k < 0 ∧ EE g j < 0) ∧ j < i then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [if_neg fun a => hx a.1.1]
    have e2 : ∑ j ∈ rho, (if EE b j < 0 ∧ j < i then (1 : ℤ) else 2) * EE g j = WW g rho.card (zm M i) := by
      rw [← second hg (zm M i) (by omega) fun j hj => hr (mem_range.mpr ((z2 j).mp hj).1)]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      rw [z2, ng_iff h, and_comm]
    rw [e1, e2]
    obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
    have hlow : ∀ j < i, bt l j = true := fun j hj => by
      rw [l1 j (by omega), h1 _ (Nat.pow_lt_pow_right (by norm_num) hj)]
      exact F2 j (by omega)
    have done : runB i l (pc l) (M % 2 ^ 2 ^ i) (xx M) (zm M i) = true →
        0 ≤ 2 * ∑ j ∈ range 6, EE b j + WW g rho.card (zm M i) := fun hr' =>
      (runB_sound hM h hg i hi h1 h2 l hl l1 l2 hr').trans (add_le_add_right (WW_mono l3) _)
    have hk1 := List.all_eq_true.mp k1 M hM
    rw [kt1, Bool.and_eq_true] at hk1
    rcases hi with rfl | rfl
    · have hl4 : l = 15 ∨ l = 31 ∨ l = 47 ∨ l = 63 :=
        (by decide +kernel : ∀ l < 64, (∀ j < 4, bt l j = true) → l = 15 ∨ l = 31 ∨ l = 47 ∨ l = 63) l hl hlow
      have hk := List.elem_iff.mp hk1.1
      have k31 := List.all_eq_true.mp kB4 _ hk
      have k63 := List.all_eq_true.mp kB6 _ hk
      rw [show ∀ x y : Bool, cond x y false = (x && y) by decide, Bool.and_eq_true] at k31
      rcases hl4 with rfl | rfl | rfl | rfl
      · right
        have n4 : g 16 = false := by
          rw [← Bool.not_eq_true, show (16 : ℕ) = 2 ^ 4 by norm_num, ← l1 4 (by norm_num)]
          decide +kernel
        have n5 : g 32 = false := by
          rw [← Bool.not_eq_true, show (32 : ℕ) = 2 ^ 5 by norm_num, ← l1 5 (by norm_num)]
          decide +kernel
        refine ⟨rfl, n4, n5, (special hM h).trans (add_le_add_left (add_le_add_right ?_ _) _)⟩
        refine le_trans (le_of_eq ?_) (WW_mono l3)
        rw [WW, show pc 15 = 4 by decide +kernel]
        have hs : range 16 ⊆ range 64 := range_subset_range.mpr (by norm_num)
        rw [← sum_subset hs]
        · refine sum_congr rfl fun s hs => ?_
          rw [h1 s (mem_range.mp hs)]
        · intro s hs hs'
          refine if_neg fun a => hs' (mem_range.mpr ?_)
          rw [← l2 s (mem_range.mp hs) a]
          exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
      · exact Or.inl (done k31.1)
      · exact Or.inl (done k31.2)
      · exact Or.inl (done k63)
    · have hl4 : l = 31 ∨ l = 63 :=
        (by decide +kernel : ∀ l < 64, (∀ j < 5, bt l j = true) → l = 31 ∨ l = 63) l hl hlow
      have hk := List.elem_iff.mp hk1.2
      have k31 := List.all_eq_true.mp kB5 _ hk
      rw [show ∀ x y : Bool, cond x y false = (x && y) by decide, Bool.and_eq_true] at k31
      rcases hl4 with rfl | rfl
      · exact Or.inl (done k31.1)
      · exact Or.inl (done k31.2)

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

/-- One negative set `N` and another set `N'` with the common points listed first. -/
private theorem pair_abs {D : Finset (Finset α)} {R N N' : Finset α} (F : Fam D R) {f f' : ℕ → α}
    (h : En N f) (h' : En N' f') (i : ℕ) (hi : i = 4 ∨ i = 5) (hc : ∀ j < i, f' j = f j)
    (hI : ∀ j < 6, i ≤ j → f j ∉ N' ∧ f' j ∉ N) (hx : xs D R N < 0) :
    0 ≤ GG D R (N, N') + GG D R (N', N) ∨
      i = 4 ∧ code D R N' f' 16 = false ∧ code D R N' f' 32 = false ∧
        0 ≤ GG D R (N, N') + GG D R (N', N) + 2 * (X1 (code D R N f) + X2 (code D R N f)) := by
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
  refine pair i hi cb hneg cg (fun j hj => ?_) h1 h2
  have hj' := mem_range.mp hj
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (hc j hj').symm ▸ hR (h.mem (by omega))⟩

/-- Exchange of the last point for a point which is not live. -/
private theorem half {D : Finset (Finset α)} {R N Q : Finset α} (F : Fam D R) {f f' : ℕ → α}
    (h : En N f) (h' : En Q f') (hs : ∀ k ∈ N, {k} ∈ D) (σ : ℕ → ℕ) (hσ : ∀ s < 32, emb f' s = emb f (σ s))
    (h5 : ∀ j < 5, f' j ∈ N) (h6 : f' 5 ∉ N) (h7 : {f' 5} ∉ D) :
    ∑ s ∈ range 32, (if code D R N f (σ s) = true then (5 - 2 * (pc s : ℤ)) else 0) ≤ xs D R Q := by
  have cb := code_cod F h'
  have hR : N ⊆ R := fun k hk => F.sing (hs k hk)
  have hno : ∀ s < 64, code D R Q f' s = true → ¬ bt s 5 = true := by
    by_cases hr : f' 5 ∈ R
    · rcases cb.live 5 (mem_filter.mpr ⟨by simp, hr⟩) with a | a
      · exfalso
        obtain ⟨T, k1, k2, k3⟩ := code_iff.mp a
        have : T = {f' 5} := by
          refine h'.ext k2 (singleton_subset_iff.mpr (h'.mem (by norm_num))) fun j hj => ?_
          have e : f' j ∈ T ∩ R ↔ bt (2 ^ 5) j = true := by rw [k3, h'.mem_emb hj]
          rw [mem_singleton]
          by_cases hj5 : j = 5
          · subst hj5
            exact ⟨fun _ => rfl, fun _ => (mem_inter.mp (e.mpr (bt_pow' 5 hj))).1⟩
          · refine iff_of_false (fun b => ?_) fun b => hj5 (h'.inj j hj 5 (by norm_num) b)
            exact hj5 (bt_pow 5 (by norm_num) j hj (e.mp (mem_inter.mpr ⟨b, hR (h5 j (by omega))⟩)))
        exact h7 (this ▸ k1)
      · exact a
    · exact cb.dead 5 (by norm_num) fun a => hr (mem_filter.mp a).2
  have hcard : 5 ≤ ((range 6).filter fun j => f' j ∈ R).card := by
    have : range 5 ⊆ (range 6).filter fun j => f' j ∈ R := fun j hj => by
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hR (h5 j this)⟩
    simpa using card_le_card this
  have hcard' : (5 : ℤ) ≤ (((range 6).filter fun j => f' j ∈ R).card : ℤ) := by exact_mod_cast hcard
  rw [xs_code F h', cb.sum]
  have hsub : range 32 ⊆ range 64 := range_subset_range.mpr (by norm_num)
  rw [← sum_subset hsub]
  · refine sum_le_sum fun s hs' => ?_
    have e := hσ s (mem_range.mp hs')
    have hl : ∀ k ∈ emb f (σ s), {k} ∈ D := fun k hk => hs k (h.emb_sub _ hk)
    have : code D R N f (σ s) = true ↔ code D R Q f' s = true := by
      rw [code_live F hl (h.emb_sub _), code_live F (e.symm ▸ hl) (h'.emb_sub _), e]
    rw [if_congr this rfl rfl]
    split_ifs <;> linarith
  · intro s hs1 hs2
    refine if_neg fun a => ?_
    have h1 := mem_range.mp hs1
    refine hno s h1 a ?_
    exact (by decide +kernel : ∀ s < 64, ¬ s < 32 → bt s 5 = true) s h1 fun b => hs2 (mem_range.mpr b)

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

/-- The pair inequality, with the exceptional case of two points which are not live. -/
private theorem loc {D : Finset (Finset α)} {R N N' : Finset α} (F : Fam D R) (hN : N.card = 6) (hN' : N'.card = 6)
    (hI : 4 ≤ (N ∩ N').card) (hx : xs D R N < 0) :
    0 ≤ HH D R (N, N') ∨ ∃ f f' : ℕ → α, En N f ∧ En N' f' ∧ (N ∩ N').card = 4 ∧ (∀ j < 4, f' j = f j) ∧
      (∀ j < 6, 4 ≤ j → f j ∉ N' ∧ f' j ∉ N) ∧ code D R N' f' 16 = false ∧ code D R N' f' 32 = false ∧
        0 ≤ HH D R (N, N') + 2 * (X1 (code D R N f) + X2 (code D R N f)) := by
  obtain ⟨a, a1, a2, a3⟩ := listing (N ∩ N') (card_pos.mp (by omega : 0 < N.card)).choose
  obtain ⟨f, f1, f2, f3⟩ := listing2 inter_subset_left hN a1 a2 a3
  obtain ⟨f', g1, g2, g3⟩ := listing2 inter_subset_right hN' a1 a2 a3
  have hle : (N ∩ N').card ≤ 6 := hN ▸ card_le_card inter_subset_left
  by_cases h6 : (N ∩ N').card = 6
  · left
    have e1 : N ∩ N' = N := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : N ∩ N' = N' := eq_of_subset_of_card_le inter_subset_right (by omega)
    have e : N' = N := e2.symm.trans e1
    rw [e]
    have h0 : 0 ≤ GG D R (N, N) := by
      obtain ⟨_, hR, _⟩ := full F f1 hx
      have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
        filter_true_of_mem fun j hj => hR (f1.mem (mem_range.mp hj))
      have cb := code_cod F f1
      have hneg := hx
      rw [xs_code F f1] at hneg
      obtain ⟨M, hM, hb⟩ := classify cb hneg
      refine (facts hM hb).2.2.2.trans_eq ?_
      rw [GG, f1.sum, hrho]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      change _ = uu D R N (f j) * ee D N (f j)
      rw [uu, ee_code F f1 hj' (hR (f1.mem hj'))]
      congr 1
      exact if_congr (by simp [hx]) rfl rfl
    exact add_nonneg h0 h0
  · have hc : ∀ j < (N ∩ N').card, f' j = f j := fun j hj => (g2 j hj).trans (f2 j hj).symm
    have hd : ∀ j < 6, (N ∩ N').card ≤ j → f j ∉ N' ∧ f' j ∉ N := fun j hj hj' =>
      ⟨fun h => (mem_sdiff.mp (f3 j hj hj')).2 (mem_inter.mpr ⟨(mem_sdiff.mp (f3 j hj hj')).1, h⟩),
       fun h => (mem_sdiff.mp (g3 j hj hj')).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp (g3 j hj hj')).1⟩)⟩
    rcases pair_abs F f1 g1 (N ∩ N').card (by omega) hc hd hx with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · rw [h1] at hc hd
      exact Or.inr ⟨f, f', f1, g1, h1, hc, hd, h2, h3, h4⟩

private def mix (f : ℕ → α) (y : α) (τ : ℕ → ℕ) (j : ℕ) : α := if j = 5 then y else f (τ j)
private def t2 (j : ℕ) : ℕ := if j = 4 then 5 else j

private theorem mix_en {N : Finset α} {f : ℕ → α} (h : En N f) {y : α} (hy : y ∉ N) {τ : ℕ → ℕ}
    (h1 : ∀ i < 5, τ i < 6) (h2 : ∀ i < 5, ∀ j < 5, τ i = τ j → i = j) :
    En ((range 6).image (mix f y τ)) (mix f y τ) := by
  refine ⟨fun i hi j hj e => ?_, rfl⟩
  by_cases hi' : i = 5 <;> by_cases hj' : j = 5
  · omega
  · exfalso; rw [mix, mix, if_pos hi', if_neg hj'] at e
    exact hy (e ▸ h.mem (h1 j (by omega)))
  · exfalso; rw [mix, mix, if_neg hi', if_pos hj'] at e
    exact hy (e ▸ h.mem (h1 i (by omega)))
  · rw [mix, mix, if_neg hi', if_neg hj'] at e
    exact h2 i (by omega) j (by omega) (h.inj _ (h1 i (by omega)) _ (h1 j (by omega)) e)

private theorem mix_emb (f : ℕ → α) (y : α) (τ σ : ℕ → ℕ)
    (H : ∀ s < 32, ((range 6).filter fun j => bt s j = true).image τ = (range 6).filter fun j => bt (σ s) j = true) :
    ∀ s < 32, emb (mix f y τ) s = emb f (σ s) := by
  intro s hs
  rw [emb, emb, ← H s hs, image_image]
  refine image_congr fun j hj => ?_
  refine if_neg fun h5 => ?_
  subst h5
  have := (mem_filter.mp (mem_coe.mp hj)).2
  exact (by decide +kernel : ∀ s < 32, ¬ bt s 5 = true) s hs this

private theorem gen1 (i a b c d : Prop) : ((i ∨ a ∨ c) ∨ (i ∨ b ∨ d)) ↔ ((i ∨ a ∨ b) ∨ (i ∨ c ∨ d)) := by
  constructor <;> (rintro ((h | h | h) | (h | h | h)) <;> simp [h])

private theorem gen2 {a b c : Prop} (h : a ∧ b ↔ a ∧ c) (h' : a ∨ b ↔ a ∨ c) : b ↔ c := by
  by_cases a <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem core [Fintype α] {D : Finset (Finset α)} {R P P' : Finset α} (F : Fam D R)
    (hI : 4 ≤ (P ∩ P').card) :
    0 ≤ ∑ q ∈ (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'), GG D R q := by
  set S := (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
      (fun q : Finset α × Finset α => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P') with hS
  have mS (q : Finset α × Finset α) : q ∈ S ↔ q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P' := by
    simp [hS, mem_powersetCard, and_assoc]
  have sS (q) (hq : q ∈ S) : q.swap ∈ S := by
    obtain ⟨a, b, c, d⟩ := (mS q).mp hq
    exact (mS _).mpr ⟨b, a, (inter_comm _ _).trans c, (union_comm _ _).trans d⟩
  have e1 : ∑ q ∈ S, GG D R q.swap = ∑ q ∈ S, GG D R q :=
    sum_nbij' Prod.swap Prod.swap sS sS (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) fun _ _ => rfl
  have e2 : ∑ q ∈ S, HH D R q = 2 * ∑ q ∈ S, GG D R q := by
    simp only [HH]
    rw [sum_add_distrib, e1]; ring
  suffices h : 0 ≤ ∑ q ∈ S, HH D R q by linarith
  by_cases hall : ∀ q ∈ S, 0 ≤ HH D R q
  · exact sum_nonneg hall
  push Not at hall
  obtain ⟨q, hq, hqn⟩ := hall
  have wl : ∃ q ∈ S, HH D R q < 0 ∧ xs D R q.1 < 0 := by
    rcases HH_neg hqn with h | h
    · exact ⟨q, hq, hqn, h⟩
    · exact ⟨q.swap, sS q hq, by rwa [HH_swap], h⟩
  clear hqn hq q
  obtain ⟨⟨N, N'⟩, hq, hqn, hx⟩ := wl
  obtain ⟨c1, c2, c3, c4⟩ := (mS _).mp hq
  simp only at c1 c2 c3 c4 hx
  rcases loc F c1 c2 (c3 ▸ hI) hx with h | ⟨f, f', f1, g1, h4, hc, hd, n4, n5, hsp⟩
  · exact absurd h (not_le.mpr hqn)
  obtain ⟨hs, hR, _⟩ := full F f1 hx
  have dead : ∀ j < 6, code D R N' f' (2 ^ j) = false → {f' j} ∉ D := by
    intro j hj h h'
    rw [← Bool.not_eq_true] at h
    refine h (code_iff.mpr ⟨_, h', singleton_subset_iff.mpr (g1.mem hj), ?_⟩)
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr (F.sing h'))]
    refine g1.ext (singleton_subset_iff.mpr (g1.mem hj)) (g1.emb_sub _) fun i hi => ?_
    rw [g1.mem_emb hi, mem_singleton]
    exact ⟨fun e => by rw [g1.inj i hi j hj e]; exact bt_pow' j hj, fun hb => by rw [bt_pow j hj i hi hb]⟩
  have d4 := dead 4 (by norm_num) n4
  have d5 := dead 5 (by norm_num) n5
  -- membership
  have m1 (k) : k ∈ N ↔ k ∈ N ∩ N' ∨ k = f 4 ∨ k = f 5 := by
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := f1.ex hk
      by_cases h : j < 4
      · exact Or.inl (mem_inter.mpr ⟨hk, hc j h ▸ g1.mem hj⟩)
      · have : j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl <;> simp
    · rintro (h | rfl | rfl)
      · exact (mem_inter.mp h).1
      · exact f1.mem (by norm_num)
      · exact f1.mem (by norm_num)
  have m2 (k) : k ∈ N' ↔ k ∈ N ∩ N' ∨ k = f' 4 ∨ k = f' 5 := by
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := g1.ex hk
      by_cases h : j < 4
      · exact Or.inl (mem_inter.mpr ⟨(hc j h).symm ▸ f1.mem hj, hk⟩)
      · have : j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl <;> simp
    · rintro (h | rfl | rfl)
      · exact (mem_inter.mp h).2
      · exact g1.mem (by norm_num)
      · exact g1.mem (by norm_num)
  have mI (k) : k ∈ N ∩ N' ↔ ∃ j < 4, f j = k := by
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := f1.ex (mem_inter.mp hk).1
      refine ⟨j, ?_, rfl⟩
      by_contra h
      exact (hd j hj (by omega)).1 (mem_inter.mp hk).2
    · rintro ⟨j, hj, rfl⟩
      exact mem_inter.mpr ⟨f1.mem (by omega), hc j hj ▸ g1.mem (by omega)⟩
  obtain ⟨a4, b4⟩ := hd 4 (by norm_num) le_rfl
  obtain ⟨a5, b5⟩ := hd 5 (by norm_num) (by norm_num)
  have ne1 : f 4 ≠ f 5 := fun h => absurd (f1.inj 4 (by norm_num) 5 (by norm_num) h) (by norm_num)
  have ne2 : f' 4 ≠ f' 5 := fun h => absurd (g1.inj 4 (by norm_num) 5 (by norm_num) h) (by norm_num)
  have ne3 : f 4 ≠ f' 4 := fun h => b4 (h ▸ f1.mem (by norm_num))
  have ne4 : f 4 ≠ f' 5 := fun h => b5 (h ▸ f1.mem (by norm_num))
  have ne5 : f 5 ≠ f' 4 := fun h => b4 (h ▸ f1.mem (by norm_num))
  have ne6 : f 5 ≠ f' 5 := fun h => b5 (h ▸ f1.mem (by norm_num))
  have en1 := mix_en f1 b4 (τ := id) (fun i hi => by simp only [id]; omega) fun i _ j _ e => e
  have en2 := mix_en f1 b5 (τ := t2) (by decide +kernel) (by decide +kernel)
  set Q1 := (range 6).image (mix f (f' 4) id) with hQ1
  set Q2 := (range 6).image (mix f (f' 5) t2) with hQ2
  have q1 (k) : k ∈ Q1 ↔ k ∈ N ∩ N' ∨ k = f 4 ∨ k = f' 4 := by
    rw [mI]
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := en1.ex hk
      by_cases h : j < 4
      · exact Or.inl ⟨j, h, by rw [mix, if_neg (by omega), id]⟩
      · have : j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl <;> simp [mix]
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · have := en1.mem (show j < 6 by omega)
        rwa [mix, if_neg (by omega), id] at this
      · have := en1.mem (show 4 < 6 by omega)
        rwa [mix, if_neg (by omega), id] at this
      · have := en1.mem (show 5 < 6 by omega)
        rwa [mix, if_pos rfl] at this
  have q2 (k) : k ∈ Q2 ↔ k ∈ N ∩ N' ∨ k = f 5 ∨ k = f' 5 := by
    rw [mI]
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := en2.ex hk
      by_cases h : j < 4
      · exact Or.inl ⟨j, h, by rw [mix, if_neg (by omega), t2, if_neg (by omega)]⟩
      · have : j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl <;> simp [mix, t2]
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · have := en2.mem (show j < 6 by omega)
        rwa [mix, if_neg (by omega), t2, if_neg (by omega)] at this
      · have := en2.mem (show 4 < 6 by omega)
        rwa [mix, if_neg (by omega), t2, if_pos rfl] at this
      · have := en2.mem (show 5 < 6 by omega)
        rwa [mix, if_pos rfl] at this
  have card1 : Q1.card = 6 := by
    rw [hQ1, card_image_of_injOn fun i hi j hj e => en1.inj i (mem_range.mp hi) j (mem_range.mp hj) e, card_range]
  have card2 : Q2.card = 6 := by
    rw [hQ2, card_image_of_injOn fun i hi j hj e => en2.inj i (mem_range.mp hi) j (mem_range.mp hj) e, card_range]
  have n4I : f 4 ∉ N ∩ N' := fun h => a4 (mem_inter.mp h).2
  have n5I : f 5 ∉ N ∩ N' := fun h => a5 (mem_inter.mp h).2
  have n4I' : f' 4 ∉ N ∩ N' := fun h => b4 (mem_inter.mp h).1
  have n5I' : f' 5 ∉ N ∩ N' := fun h => b5 (mem_inter.mp h).1
  have hQ : (Q1, Q2) ∈ S := by
    refine (mS _).mpr ⟨card1, card2, ?_, ?_⟩
    · rw [← c3]
      ext k
      rw [mem_inter, q1, q2]
      constructor
      · rintro ⟨h | h | h, h' | h' | h'⟩
        · exact h
        · exact h
        · exact h
        · exact h'
        · exact absurd (h.symm.trans h') ne1
        · exact absurd (h.symm.trans h') ne4
        · exact h'
        · exact absurd (h'.symm.trans h) ne5
        · exact absurd (h.symm.trans h') ne2
      · exact fun h => ⟨Or.inl h, Or.inl h⟩
    · rw [← c4]
      ext k
      rw [mem_union, mem_union, q1, q2, m1, m2]
      exact gen1 _ _ _ _ _
  have negN (K : Finset α) (hK : K.card = 6) (hKU : K ⊆ N ∪ N') (hKx : xs D R K < 0) : K = N := by
    obtain ⟨_, k1, _, _⟩ := listing2 (empty_subset K) hK (a := f) (by simp) (by simp) (by simp)
    have hs' := (full F k1 hKx).1
    refine eq_of_subset_of_card_le (fun k hk => ?_) (by omega)
    rcases mem_union.mp (hKU hk) with h | h
    · exact h
    · rcases (m2 k).mp h with h | rfl | rfl
      · exact (mem_inter.mp h).1
      · exact absurd (hs' _ hk) d4
      · exact absurd (hs' _ hk) d5
  have hU1 : Q1 ⊆ N ∪ N' := ((mS _).mp hQ).2.2.2.trans c4.symm ▸ subset_union_left
  have hU2 : Q2 ⊆ N ∪ N' := ((mS _).mp hQ).2.2.2.trans c4.symm ▸ subset_union_right
  have x1 : ¬ xs D R Q1 < 0 := fun h => b4 (negN Q1 card1 hU1 h ▸ (q1 _).mpr (Or.inr (Or.inr rfl)))
  have x2 : ¬ xs D R Q2 < 0 := fun h => b5 (negN Q2 card2 hU2 h ▸ (q2 _).mpr (Or.inr (Or.inr rfl)))
  have y1 : X1 (code D R N f) ≤ xs D R Q1 := by
    refine half F f1 en1 hs id (mix_emb f _ id id fun s _ => image_id) (fun j hj => ?_) ?_ ?_
    · rw [mix, if_neg (by omega)]; exact f1.mem (by simp only [id]; omega)
    · rw [mix, if_pos rfl]; exact b4
    · rw [mix, if_pos rfl]; exact d4
  have y2 : X2 (code D R N f) ≤ xs D R Q2 := by
    refine half F f1 en2 hs sh (mix_emb f _ t2 sh (by decide +kernel)) (fun j hj => ?_) ?_ ?_
    · rw [mix, if_neg (by omega)]; exact f1.mem ((by decide +kernel : ∀ j < 5, t2 j < 6) j hj)
    · rw [mix, if_pos rfl]; exact b5
    · rw [mix, if_pos rfl]; exact d5
  have hH : HH D R (Q1, Q2) = 2 * xs D R Q1 + 2 * xs D R Q2 := by
    have h1 := GG_two (D := D) (R := R) (q := (Q1, Q2)) x2
    have h2 := GG_two (D := D) (R := R) (q := (Q2, Q1)) x1
    rw [HH, h1, Prod.swap_prod_mk, h2]
  -- four pairs
  have f4N : f 4 ∈ N := f1.mem (by norm_num)
  have g4N : f' 4 ∈ N' := g1.mem (by norm_num)
  have f4Q : f 4 ∈ Q1 := (q1 _).mpr (Or.inr (Or.inl rfl))
  have g4Q : f' 4 ∈ Q1 := (q1 _).mpr (Or.inr (Or.inr rfl))
  have f4Q' : f 4 ∉ Q2 := fun h => by
    rcases (q2 _).mp h with h | h | h
    · exact n4I h
    · exact ne1 h
    · exact ne4 h
  have g4Q' : f' 4 ∉ Q2 := fun h => by
    rcases (q2 _).mp h with h | h | h
    · exact n4I' h
    · exact ne5 h.symm
    · exact ne2 h
  have r1 : N ≠ N' := fun h => a4 (h ▸ f4N)
  have r2 : N ≠ Q1 := fun h => b4 (h ▸ g4Q)
  have r3 : N ≠ Q2 := fun h => f4Q' (h ▸ f4N)
  have r4 : N' ≠ Q1 := fun h => a4 (h ▸ f4Q)
  have r5 : N' ≠ Q2 := fun h => g4Q' (h ▸ g4N)
  have r6 : Q1 ≠ Q2 := fun h => f4Q' (h ▸ f4Q)
  let E : Finset (Finset α × Finset α) := {(N, N'), (N', N), (Q1, Q2), (Q2, Q1)}
  have hE : E ⊆ S := by
    intro q hq'
    simp only [E, mem_insert, mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl
    · exact hq
    · exact sS _ hq
    · exact hQ
    · exact sS _ hQ
  have sE : ∑ q ∈ E, HH D R q = 2 * HH D R (N, N') + 2 * HH D R (Q1, Q2) := by
    have s1 : HH D R (N', N) = HH D R (N, N') := HH_swap D R (N, N')
    have s2 : HH D R (Q2, Q1) = HH D R (Q1, Q2) := HH_swap D R (Q1, Q2)
    rw [sum_insert, sum_insert, sum_insert, sum_singleton, s1, s2]
    · ring
    · simp only [mem_singleton, Prod.mk.injEq, not_and]; exact fun h => absurd h r6
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun h => absurd h r4, fun h => absurd h r5⟩
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun h => absurd h r1, fun h => absurd h r2, fun h => absurd h r3⟩
  have rest : ∀ q ∈ S, q ∉ E → 0 ≤ HH D R q := by
    intro q hq1 hq2
    by_contra hn
    obtain ⟨u1, u2, u3, u4⟩ := (mS q).mp hq1
    have other (B : Finset α) (h1 : N ∩ B = P ∩ P') (h2 : N ∪ B = P ∪ P') : B = N' := by
      ext k
      have h3 : k ∈ N ∩ B ↔ k ∈ N ∩ N' := by rw [h1, c3]
      have h4 : k ∈ N ∪ B ↔ k ∈ N ∪ N' := by rw [h2, c4]
      simp only [mem_inter, mem_union] at h3 h4
      exact gen2 h3 h4
    rcases HH_neg (not_le.mp hn) with h | h
    · have e : q.1 = N := negN q.1 u1 (c4 ▸ u4 ▸ subset_union_left) h
      have e' : q.2 = N' := other q.2 (e ▸ u3) (e ▸ u4)
      exact hq2 (by simp only [E, mem_insert]; exact Or.inl (Prod.ext e e'))
    · have e : q.2 = N := negN q.2 u2 (c4 ▸ u4 ▸ subset_union_right) h
      have e' : q.1 = N' := other q.1 (by rw [inter_comm, ← e]; exact u3) (by rw [union_comm, ← e]; exact u4)
      exact hq2 (by simp only [E, mem_insert]; exact Or.inr (Or.inl (Prod.ext e' e)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hE rest)
  rw [sE, hH]
  linarith

end Points

end OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n D R e u h0 hD _ hat hrep huni he hu P P' _ _ hI _
  have F : OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.Fam D R := ⟨h0, hD, hat, hrep, huni⟩
  refine (OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.core F (P := P) (P' := P') (le_trans (by norm_num) hI)).trans_eq (Finset.sum_congr rfl fun q _ => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∀ Q k, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.ee D Q k = e Q k := fun Q k => (he Q k).symm
  rw [hu, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.uu, OMA.P_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.xs]
  simp only [e1]

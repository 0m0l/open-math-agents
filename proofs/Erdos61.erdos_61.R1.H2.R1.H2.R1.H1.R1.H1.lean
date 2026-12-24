import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1

/-!
Step H1 of the reduction by MBimrose: every prime graph on 4 vertices is the path P4,
and every prime graph on 5 vertices is C5, P5, the bull, or the complement of P5.
Proof: each graph is coded as a number; a kernel check runs over all 2^6 and 2^10 graphs,
finding either a nontrivial module or a listed relabelling of one of the target graphs.
-/

namespace S44E61

open SimpleGraph

/-- Bit n*u+v of A, read as the adjacency of u and v. -/
def bit (n A : ℕ) (u v : Fin n) : Bool := A.testBit (n * u.val + v.val)

/-- The vertex list S is a module of the graph coded by A. -/
def isMod (n A : ℕ) (V S : List (Fin n)) : Bool :=
  V.all fun u => S.contains u || S.all fun v => S.all fun w => bit n A u v == bit n A u w

theorem mod_sound (n A : ℕ) (V S : List (Fin n)) (hV : ∀ u, u ∈ V) (h : isMod n A V S = true) :
    ∀ u ∉ S.toFinset, ∀ v ∈ S.toFinset, ∀ w ∈ S.toFinset,
      (bit n A u v = true ↔ bit n A u w = true) := by
  intro u hu v hv w hw
  simp only [isMod, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rw [List.mem_toFinset] at hu hv hw
  rcases h u (hV u) with h1 | h1
  · exact absurd h1 hu
  · rw [h1 v hv w hw]

def V4 : List (Fin 4) := [0, 1, 2, 3]
def V5 : List (Fin 5) := [0, 1, 2, 3, 4]
theorem mem_V4 (u : Fin 4) : u ∈ V4 := by fin_cases u <;> simp [V4]
theorem mem_V5 (u : Fin 5) : u ∈ V5 := by fin_cases u <;> simp [V5]

def subs4 : List (List (Fin 4)) := [[0, 1], [0, 2], [1, 2], [0, 1, 2], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3]]
def subs5 : List (List (Fin 5)) := [[0, 1], [0, 2], [1, 2], [0, 1, 2], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]]

def subs4_card : ∀ S ∈ subs4, 2 ≤ S.toFinset.card ∧ S.toFinset.card < 4 := by
  decide +kernel
def subs5_card : ∀ S ∈ subs5, 2 ≤ S.toFinset.card ∧ S.toFinset.card < 5 := by
  decide +kernel

def tP4 (x y : Fin 4) : Bool := decide (x.val + 1 = y.val ∨ y.val + 1 = x.val)
def tP5 (x y : Fin 5) : Bool := decide (x.val + 1 = y.val ∨ y.val + 1 = x.val)
def tC5 (x y : Fin 5) : Bool := decide ((x - y).val = 1 ∨ (y - x).val = 1)
def tHo (x y : Fin 5) : Bool := decide (x ≠ y ∧ ¬ (x.val + 1 = y.val ∨ y.val + 1 = x.val))
def tBu (x y : Fin 5) : Bool := decide (x ≠ y ∧
  ((x.val, y.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ)) ∨
   (y.val, x.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ))))

def isoP4 : List (ℕ × (Fin 4 → Fin 4)) :=
  [(19026, ![0, 1, 2, 3]),
   (26770, ![0, 1, 3, 2]),
   (9156, ![0, 2, 1, 3]),
   (13000, ![0, 2, 3, 1]),
   (27012, ![0, 3, 1, 2]),
   (23112, ![0, 3, 2, 1]),
   (18710, ![1, 0, 2, 3]),
   (22554, ![1, 0, 3, 2]),
   (8598, ![1, 2, 0, 3]),
   (4698, ![1, 2, 3, 0]),
   (12684, ![1, 3, 0, 2]),
   (4940, ![1, 3, 2, 0])]

def isoC5 : List (ℕ × (Fin 5 → Fin 5)) :=
  [(10102962, ![0, 1, 2, 3, 4]),
   (13158570, ![0, 1, 2, 4, 3]),
   (5464370, ![0, 1, 3, 2, 4]),
   (6480426, ![0, 1, 3, 4, 2]),
   (13190438, ![0, 1, 4, 2, 3]),
   (11150886, ![0, 1, 4, 3, 2]),
   (10030484, ![0, 2, 1, 3, 4]),
   (11046540, ![0, 2, 1, 4, 3]),
   (5360024, ![0, 2, 3, 1, 4]),
   (3320472, ![0, 2, 3, 4, 1]),
   (6407948, ![0, 2, 4, 1, 3]),
   (3352340, ![0, 2, 4, 3, 1])]

def isoP5 : List (ℕ × (Fin 5 → Fin 5)) :=
  [(9054370, ![0, 1, 2, 3, 4]),
   (13125794, ![0, 1, 2, 4, 3]),
   (4415778, ![0, 1, 3, 2, 4]),
   (6447650, ![0, 1, 3, 4, 2]),
   (13189410, ![0, 1, 4, 2, 3]),
   (11149858, ![0, 1, 4, 3, 2]),
   (8981892, ![0, 2, 1, 3, 4]),
   (11013764, ![0, 2, 1, 4, 3]),
   (4311432, ![0, 2, 3, 1, 4]),
   (3287696, ![0, 2, 3, 4, 1]),
   (6406920, ![0, 2, 4, 1, 3]),
   (3351312, ![0, 2, 4, 3, 1]),
   (2303748, ![0, 3, 1, 2, 4]),
   (6375172, ![0, 3, 1, 4, 2]),
   (2271880, ![0, 3, 2, 1, 4]),
   (5327248, ![0, 3, 2, 4, 1]),
   (11045512, ![0, 3, 4, 1, 2]),
   (10029456, ![0, 3, 4, 2, 1]),
   (11150852, ![0, 4, 1, 2, 3]),
   (13190404, ![0, 4, 1, 3, 2]),
   (6480392, ![0, 4, 2, 1, 3]),
   (5464336, ![0, 4, 2, 3, 1]),
   (13158536, ![0, 4, 3, 1, 2]),
   (10102928, ![0, 4, 3, 2, 1]),
   (9053222, ![1, 0, 2, 3, 4]),
   (13124646, ![1, 0, 2, 4, 3]),
   (4382762, ![1, 0, 3, 2, 4]),
   (5398578, ![1, 0, 3, 4, 2]),
   (13156394, ![1, 0, 4, 2, 3]),
   (10100786, ![1, 0, 4, 3, 2]),
   (8979750, ![1, 2, 0, 3, 4]),
   (11011622, ![1, 2, 0, 4, 3]),
   (4245674, ![1, 2, 3, 0, 4]),
   (1190066, ![1, 2, 3, 4, 0]),
   (6341162, ![1, 2, 4, 0, 3]),
   (1253682, ![1, 2, 4, 3, 0]),
   (2197260, ![1, 3, 0, 2, 4]),
   (3213076, ![1, 3, 0, 4, 2]),
   (2133644, ![1, 3, 2, 0, 4]),
   (1117588, ![1, 3, 2, 4, 0]),
   (3181208, ![1, 3, 4, 0, 2]),
   (1149336, ![1, 3, 4, 2, 0]),
   (11044364, ![1, 4, 0, 2, 3]),
   (10028308, ![1, 4, 0, 3, 2]),
   (6342156, ![1, 4, 2, 0, 3]),
   (1254676, ![1, 4, 2, 3, 0]),
   (5294232, ![1, 4, 3, 0, 2]),
   (1222808, ![1, 4, 3, 2, 0]),
   (8948876, ![2, 0, 1, 3, 4]),
   (9964692, ![2, 0, 1, 4, 3]),
   (4310284, ![2, 0, 3, 1, 4]),
   (3286548, ![2, 0, 3, 4, 1]),
   (5357848, ![2, 0, 4, 1, 3]),
   (3318296, ![2, 0, 4, 3, 1]),
   (8947882, ![2, 1, 0, 3, 4]),
   (9963698, ![2, 1, 0, 4, 3]),
   (4277542, ![2, 1, 3, 0, 4]),
   (2237990, ![2, 1, 3, 4, 0]),
   (5325106, ![2, 1, 4, 0, 3]),
   (2269738, ![2, 1, 4, 3, 0])]

def isoBu : List (ℕ × (Fin 5 → Fin 5)) :=
  [(2133678, ![0, 1, 2, 3, 4]),
   (1117622, ![0, 1, 2, 4, 3]),
   (2197294, ![0, 1, 3, 2, 4]),
   (3213110, ![0, 1, 3, 4, 2]),
   (1149370, ![0, 1, 4, 2, 3]),
   (3181242, ![0, 1, 4, 3, 2]),
   (4246702, ![0, 2, 1, 3, 4]),
   (1191094, ![0, 2, 1, 4, 3]),
   (9012526, ![0, 2, 3, 1, 4]),
   (12060214, ![0, 2, 3, 4, 1]),
   (1286458, ![0, 2, 4, 1, 3]),
   (7389754, ![0, 2, 4, 3, 1]),
   (4383790, ![0, 3, 1, 2, 4]),
   (5399606, ![0, 3, 1, 4, 2]),
   (9085998, ![0, 3, 2, 1, 4]),
   (14173238, ![0, 3, 2, 4, 1]),
   (10133562, ![0, 3, 4, 1, 2]),
   (14204986, ![0, 3, 4, 2, 1]),
   (1223836, ![0, 4, 1, 2, 3]),
   (5295260, ![0, 4, 1, 3, 2]),
   (1287452, ![0, 4, 2, 1, 3]),
   (7390748, ![0, 4, 2, 3, 1]),
   (10061084, ![0, 4, 3, 1, 2]),
   (12092956, ![0, 4, 3, 2, 1]),
   (4279718, ![2, 0, 1, 3, 4]),
   (2240166, ![2, 0, 1, 4, 3]),
   (9013674, ![2, 0, 3, 1, 4]),
   (12061362, ![2, 0, 3, 4, 1]),
   (2335530, ![2, 0, 4, 1, 3]),
   (7422770, ![2, 0, 4, 3, 1]),
   (9088140, ![2, 3, 0, 1, 4]),
   (14175380, ![2, 3, 0, 4, 1]),
   (4449548, ![2, 3, 1, 0, 4]),
   (7497236, ![2, 3, 1, 4, 0]),
   (14270744, ![2, 3, 4, 0, 1]),
   (12231192, ![2, 3, 4, 1, 0]),
   (4417954, ![3, 0, 1, 2, 4]),
   (6449826, ![3, 0, 1, 4, 2]),
   (9120162, ![3, 0, 2, 1, 4]),
   (15223458, ![3, 0, 2, 4, 1]),
   (11215650, ![3, 0, 4, 1, 2]),
   (15287074, ![3, 0, 4, 2, 1]),
   (2305924, ![3, 1, 0, 2, 4]),
   (6377348, ![3, 1, 0, 4, 2]),
   (2337672, ![3, 1, 2, 0, 4]),
   (7424912, ![3, 1, 2, 4, 0]),
   (11111304, ![3, 1, 4, 0, 2]),
   (12127120, ![3, 1, 4, 2, 0]),
   (9121156, ![3, 2, 0, 1, 4]),
   (15224452, ![3, 2, 0, 4, 1]),
   (4450696, ![3, 2, 1, 0, 4]),
   (7498384, ![3, 2, 1, 4, 0]),
   (15319816, ![3, 2, 4, 0, 1]),
   (12264208, ![3, 2, 4, 1, 0]),
   (13329668, ![3, 4, 0, 1, 2]),
   (15361540, ![3, 4, 0, 2, 1]),
   (13297800, ![3, 4, 1, 0, 2]),
   (14313616, ![3, 4, 1, 2, 0]),
   (15393288, ![3, 4, 2, 0, 1]),
   (14377232, ![3, 4, 2, 1, 0])]

def isoHo : List (ℕ × (Fin 5 → Fin 5)) :=
  [(7456540, ![0, 1, 2, 3, 4]),
   (3385116, ![0, 1, 2, 4, 3]),
   (12095132, ![0, 1, 3, 2, 4]),
   (10063260, ![0, 1, 3, 4, 2]),
   (3321500, ![0, 1, 4, 2, 3]),
   (5361052, ![0, 1, 4, 3, 2]),
   (7529018, ![0, 2, 1, 3, 4]),
   (5497146, ![0, 2, 1, 4, 3]),
   (12199478, ![0, 2, 3, 1, 4]),
   (13223214, ![0, 2, 3, 4, 1]),
   (10103990, ![0, 2, 4, 1, 3]),
   (13159598, ![0, 2, 4, 3, 1]),
   (14207162, ![0, 3, 1, 2, 4]),
   (10135738, ![0, 3, 1, 4, 2]),
   (14239030, ![0, 3, 2, 1, 4]),
   (11183662, ![0, 3, 2, 4, 1]),
   (5465398, ![0, 3, 4, 1, 2]),
   (6481454, ![0, 3, 4, 2, 1]),
   (5360058, ![0, 4, 1, 2, 3]),
   (3320506, ![0, 4, 1, 3, 2]),
   (10030518, ![0, 4, 2, 1, 3]),
   (11046574, ![0, 4, 2, 3, 1]),
   (3352374, ![0, 4, 3, 1, 2]),
   (6407982, ![0, 4, 3, 2, 1]),
   (7457688, ![1, 0, 2, 3, 4]),
   (3386264, ![1, 0, 2, 4, 3]),
   (12128148, ![1, 0, 3, 2, 4]),
   (11112332, ![1, 0, 3, 4, 2]),
   (3354516, ![1, 0, 4, 2, 3]),
   (6410124, ![1, 0, 4, 3, 2]),
   (7531160, ![1, 2, 0, 3, 4]),
   (5499288, ![1, 2, 0, 4, 3]),
   (12265236, ![1, 2, 3, 0, 4]),
   (15320844, ![1, 2, 3, 4, 0]),
   (10169748, ![1, 2, 4, 0, 3]),
   (15257228, ![1, 2, 4, 3, 0]),
   (14313650, ![1, 3, 0, 2, 4]),
   (13297834, ![1, 3, 0, 4, 2]),
   (14377266, ![1, 3, 2, 0, 4]),
   (15393322, ![1, 3, 2, 4, 0]),
   (13329702, ![1, 3, 4, 0, 2]),
   (15361574, ![1, 3, 4, 2, 0]),
   (5466546, ![1, 4, 0, 2, 3]),
   (6482602, ![1, 4, 0, 3, 2]),
   (10168754, ![1, 4, 2, 0, 3]),
   (15256234, ![1, 4, 2, 3, 0]),
   (11216678, ![1, 4, 3, 0, 2]),
   (15288102, ![1, 4, 3, 2, 0]),
   (7562034, ![2, 0, 1, 3, 4]),
   (6546218, ![2, 0, 1, 4, 3]),
   (12200626, ![2, 0, 3, 1, 4]),
   (13224362, ![2, 0, 3, 4, 1]),
   (11153062, ![2, 0, 4, 1, 3]),
   (13192614, ![2, 0, 4, 3, 1]),
   (7563028, ![2, 1, 0, 3, 4]),
   (6547212, ![2, 1, 0, 4, 3]),
   (12233368, ![2, 1, 3, 0, 4]),
   (14272920, ![2, 1, 3, 4, 0]),
   (11185804, ![2, 1, 4, 0, 3]),
   (14241172, ![2, 1, 4, 3, 0])]

def isoP4_ok : ∀ x ∈ isoP4, (∀ u v, bit 4 x.1 u v = tP4 (x.2 u) (x.2 v)) ∧ Function.Injective x.2 := by
  decide +kernel
def isoC5_ok : ∀ x ∈ isoC5, (∀ u v, bit 5 x.1 u v = tC5 (x.2 u) (x.2 v)) ∧ Function.Injective x.2 := by
  decide +kernel
def isoP5_ok : ∀ x ∈ isoP5, (∀ u v, bit 5 x.1 u v = tP5 (x.2 u) (x.2 v)) ∧ Function.Injective x.2 := by
  decide +kernel
def isoBu_ok : ∀ x ∈ isoBu, (∀ u v, bit 5 x.1 u v = tBu (x.2 u) (x.2 v)) ∧ Function.Injective x.2 := by
  decide +kernel
def isoHo_ok : ∀ x ∈ isoHo, (∀ u v, bit 5 x.1 u v = tHo (x.2 u) (x.2 v)) ∧ Function.Injective x.2 := by
  decide +kernel

def enc4 (a b c d e f : Bool) : ℕ :=
  cond a 18 0 +
  cond b 260 0 +
  cond c 4104 0 +
  cond d 576 0 +
  cond e 8320 0 +
  cond f 18432 0

def enc5 (a b c d e f g h i j : Bool) : ℕ :=
  cond a 34 0 +
  cond b 1028 0 +
  cond c 32776 0 +
  cond d 1048592 0 +
  cond e 2176 0 +
  cond f 65792 0 +
  cond g 2097664 0 +
  cond h 139264 0 +
  cond i 4210688 0 +
  cond j 8912896 0

def M4 (a b c d e f : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, a, b, c], ![a, false, d, e], ![b, d, false, f], ![c, e, f, false]]
def M5 (a b c d e f g h i j : Bool) : Fin 5 → Fin 5 → Bool := ![![false, a, b, c, d], ![a, false, e, f, g], ![b, e, false, h, i], ![c, f, h, false, j], ![d, g, i, j, false]]

def ok4 (A : ℕ) : Bool := subs4.any (isMod 4 A V4) || isoP4.any (fun x => x.1 == A)
def ok5 (A : ℕ) : Bool :=
  subs5.any (isMod 5 A V5) || isoC5.any (fun x => x.1 == A) || isoP5.any (fun x => x.1 == A) ||
    isoBu.any (fun x => x.1 == A) || isoHo.any (fun x => x.1 == A)

def ok4_all : ∀ a b c d e f : Bool, ok4 (enc4 a b c d e f) = true := by
  decide +kernel

def bit4_all : ∀ a b c d e f : Bool, ∀ u v : Fin 4,
    bit 4 (enc4 a b c d e f) u v = M4 a b c d e f u v := by
  decide +kernel

def both5_x0 : ∀ d e f g h i j : Bool, ok5 (enc5 false false false d e f g h i j) = true ∧
    (bit 5 (enc5 false false false d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 0 1 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 0 2 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 0 3 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 false false false d e f g h i j) 1 0 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 false false false d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 false false false d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 false false false d e f g h i j) 2 0 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 false false false d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 false false false d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 false false false d e f g h i j) 3 0 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 false false false d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 false false false d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 false false false d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 false false false d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 false false false d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 false false false d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 false false false d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 false false false d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x1 : ∀ d e f g h i j : Bool, ok5 (enc5 true false false d e f g h i j) = true ∧
    (bit 5 (enc5 true false false d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 0 1 = true ∧
     bit 5 (enc5 true false false d e f g h i j) 0 2 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 0 3 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 true false false d e f g h i j) 1 0 = true ∧
     bit 5 (enc5 true false false d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 true false false d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 true false false d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 true false false d e f g h i j) 2 0 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 true false false d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 true false false d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 true false false d e f g h i j) 3 0 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 true false false d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 true false false d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 true false false d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 true false false d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 true false false d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 true false false d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 true false false d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 true false false d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x2 : ∀ d e f g h i j : Bool, ok5 (enc5 false true false d e f g h i j) = true ∧
    (bit 5 (enc5 false true false d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 0 1 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 0 2 = true ∧
     bit 5 (enc5 false true false d e f g h i j) 0 3 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 false true false d e f g h i j) 1 0 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 false true false d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 false true false d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 false true false d e f g h i j) 2 0 = true ∧
     bit 5 (enc5 false true false d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 false true false d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 false true false d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 false true false d e f g h i j) 3 0 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 false true false d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 false true false d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 false true false d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 false true false d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 false true false d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 false true false d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 false true false d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 false true false d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x3 : ∀ d e f g h i j : Bool, ok5 (enc5 true true false d e f g h i j) = true ∧
    (bit 5 (enc5 true true false d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 0 1 = true ∧
     bit 5 (enc5 true true false d e f g h i j) 0 2 = true ∧
     bit 5 (enc5 true true false d e f g h i j) 0 3 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 true true false d e f g h i j) 1 0 = true ∧
     bit 5 (enc5 true true false d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 true true false d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 true true false d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 true true false d e f g h i j) 2 0 = true ∧
     bit 5 (enc5 true true false d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 true true false d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 true true false d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 true true false d e f g h i j) 3 0 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 true true false d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 true true false d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 true true false d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 true true false d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 true true false d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 true true false d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 true true false d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 true true false d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x4 : ∀ d e f g h i j : Bool, ok5 (enc5 false false true d e f g h i j) = true ∧
    (bit 5 (enc5 false false true d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 0 1 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 0 2 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 0 3 = true ∧
     bit 5 (enc5 false false true d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 false false true d e f g h i j) 1 0 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 false false true d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 false false true d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 false false true d e f g h i j) 2 0 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 false false true d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 false false true d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 false false true d e f g h i j) 3 0 = true ∧
     bit 5 (enc5 false false true d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 false false true d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 false false true d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 false false true d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 false false true d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 false false true d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 false false true d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 false false true d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 false false true d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x5 : ∀ d e f g h i j : Bool, ok5 (enc5 true false true d e f g h i j) = true ∧
    (bit 5 (enc5 true false true d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 0 1 = true ∧
     bit 5 (enc5 true false true d e f g h i j) 0 2 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 0 3 = true ∧
     bit 5 (enc5 true false true d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 true false true d e f g h i j) 1 0 = true ∧
     bit 5 (enc5 true false true d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 true false true d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 true false true d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 true false true d e f g h i j) 2 0 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 true false true d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 true false true d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 true false true d e f g h i j) 3 0 = true ∧
     bit 5 (enc5 true false true d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 true false true d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 true false true d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 true false true d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 true false true d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 true false true d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 true false true d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 true false true d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 true false true d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x6 : ∀ d e f g h i j : Bool, ok5 (enc5 false true true d e f g h i j) = true ∧
    (bit 5 (enc5 false true true d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 0 1 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 0 2 = true ∧
     bit 5 (enc5 false true true d e f g h i j) 0 3 = true ∧
     bit 5 (enc5 false true true d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 false true true d e f g h i j) 1 0 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 false true true d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 false true true d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 false true true d e f g h i j) 2 0 = true ∧
     bit 5 (enc5 false true true d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 false true true d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 false true true d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 false true true d e f g h i j) 3 0 = true ∧
     bit 5 (enc5 false true true d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 false true true d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 false true true d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 false true true d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 false true true d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 false true true d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 false true true d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 false true true d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 false true true d e f g h i j) 4 4 = false) := by
  decide +kernel

def both5_x7 : ∀ d e f g h i j : Bool, ok5 (enc5 true true true d e f g h i j) = true ∧
    (bit 5 (enc5 true true true d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 true true true d e f g h i j) 0 1 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 0 2 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 0 3 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 true true true d e f g h i j) 1 0 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 true true true d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 true true true d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 true true true d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 true true true d e f g h i j) 2 0 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 true true true d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 true true true d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 true true true d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 true true true d e f g h i j) 3 0 = true ∧
     bit 5 (enc5 true true true d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 true true true d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 true true true d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 true true true d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 true true true d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 true true true d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 true true true d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 true true true d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 true true true d e f g h i j) 4 4 = false) := by
  decide +kernel

theorem both5 (a b c d e f g h i j : Bool) : ok5 (enc5 a b c d e f g h i j) = true ∧
    (bit 5 (enc5 a b c d e f g h i j) 0 0 = false ∧
     bit 5 (enc5 a b c d e f g h i j) 0 1 = a ∧
     bit 5 (enc5 a b c d e f g h i j) 0 2 = b ∧
     bit 5 (enc5 a b c d e f g h i j) 0 3 = c ∧
     bit 5 (enc5 a b c d e f g h i j) 0 4 = d ∧
     bit 5 (enc5 a b c d e f g h i j) 1 0 = a ∧
     bit 5 (enc5 a b c d e f g h i j) 1 1 = false ∧
     bit 5 (enc5 a b c d e f g h i j) 1 2 = e ∧
     bit 5 (enc5 a b c d e f g h i j) 1 3 = f ∧
     bit 5 (enc5 a b c d e f g h i j) 1 4 = g ∧
     bit 5 (enc5 a b c d e f g h i j) 2 0 = b ∧
     bit 5 (enc5 a b c d e f g h i j) 2 1 = e ∧
     bit 5 (enc5 a b c d e f g h i j) 2 2 = false ∧
     bit 5 (enc5 a b c d e f g h i j) 2 3 = h ∧
     bit 5 (enc5 a b c d e f g h i j) 2 4 = i ∧
     bit 5 (enc5 a b c d e f g h i j) 3 0 = c ∧
     bit 5 (enc5 a b c d e f g h i j) 3 1 = f ∧
     bit 5 (enc5 a b c d e f g h i j) 3 2 = h ∧
     bit 5 (enc5 a b c d e f g h i j) 3 3 = false ∧
     bit 5 (enc5 a b c d e f g h i j) 3 4 = j ∧
     bit 5 (enc5 a b c d e f g h i j) 4 0 = d ∧
     bit 5 (enc5 a b c d e f g h i j) 4 1 = g ∧
     bit 5 (enc5 a b c d e f g h i j) 4 2 = i ∧
     bit 5 (enc5 a b c d e f g h i j) 4 3 = j ∧
     bit 5 (enc5 a b c d e f g h i j) 4 4 = false) := by
  cases a <;> cases b <;> cases c
  exacts [both5_x0 d e f g h i j, both5_x4 d e f g h i j, both5_x2 d e f g h i j, both5_x6 d e f g h i j, both5_x1 d e f g h i j, both5_x5 d e f g h i j, both5_x3 d e f g h i j, both5_x7 d e f g h i j]

theorem ok5_all (a b c d e f g h i j : Bool) : ok5 (enc5 a b c d e f g h i j) = true :=
  (both5 a b c d e f g h i j).1

theorem bit5_all (a b c d e f g h i j : Bool) (u v : Fin 5) :
    bit 5 (enc5 a b c d e f g h i j) u v = M5 a b c d e f g h i j u v := by
  obtain ⟨-, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24,
    h30, h31, h32, h33, h34, h40, h41, h42, h43, h44⟩ := both5 a b c d e f g h i j
  fin_cases u <;> fin_cases v <;> assumption

theorem tP4_spec (x y : Fin 4) : tP4 x y = true ↔ (pathGraph 4).Adj x y := by
  rw [pathGraph_adj]; simp [tP4]
theorem tP5_spec (x y : Fin 5) : tP5 x y = true ↔ (pathGraph 5).Adj x y := by
  rw [pathGraph_adj]; simp [tP5]
theorem tC5_spec (x y : Fin 5) : tC5 x y = true ↔ (cycleGraph 5).Adj x y := by
  rw [cycleGraph_adj']; simp [tC5]
theorem tHo_spec (x y : Fin 5) : tHo x y = true ↔ (pathGraph 5)ᶜ.Adj x y := by
  rw [compl_adj, pathGraph_adj]; simp [tHo]
theorem tBu_spec (x y : Fin 5) : tBu x y = true ↔
    (SimpleGraph.fromRel fun u v : Fin 5 =>
      (u.val, v.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ))).Adj x y := by
  simp [tBu, fromRel_adj]

theorem four (H : SimpleGraph (Fin 4))
    (hH : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card < 4 →
        ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) :
    ∃ σ : Equiv.Perm (Fin 4), H = (pathGraph 4).comap σ := by
  classical
  set A := enc4 (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3)) (decide (H.Adj 1 2))
      (decide (H.Adj 1 3)) (decide (H.Adj 2 3)) with hAdef
  have hA : ∀ u v, H.Adj u v ↔ bit 4 A u v = true := by
    intro u v
    rw [hAdef, bit4_all]
    fin_cases u <;> fin_cases v <;> simp [M4] <;> exact H.adj_comm _ _
  have hk := ok4_all (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3)) (decide (H.Adj 1 2))
      (decide (H.Adj 1 3)) (decide (H.Adj 2 3))
  rw [← hAdef] at hk
  simp only [ok4, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨S, hS, hm⟩ | ⟨x, hx, hxA⟩
  · exfalso
    refine hH S.toFinset (subs4_card S hS).1 (subs4_card S hS).2 ?_
    intro u hu v hv w hw
    rw [hA, hA]
    exact mod_sound 4 A V4 S mem_V4 hm u hu v hv w hw
  · obtain ⟨hb, hinj⟩ := isoP4_ok x hx
    refine ⟨Equiv.ofBijective x.2 (Finite.injective_iff_bijective.mp hinj), ?_⟩
    ext u v
    rw [comap_adj, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hA, ← hxA, hb, tP4_spec]

theorem five (H : SimpleGraph (Fin 5))
    (hH : ∀ S : Finset (Fin 5), 2 ≤ S.card → S.card < 5 →
        ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) :
    (∃ σ : Equiv.Perm (Fin 5), H = (cycleGraph 5).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H = (pathGraph 5).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H =
        (SimpleGraph.fromRel fun u v : Fin 5 =>
          (u.val, v.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ))).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H = ((pathGraph 5)ᶜ).comap σ) := by
  classical
  set A := enc5 (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3)) (decide (H.Adj 0 4)) (decide (H.Adj 1 2))
      (decide (H.Adj 1 3)) (decide (H.Adj 1 4)) (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4)) with hAdef
  have hA : ∀ u v, H.Adj u v ↔ bit 5 A u v = true := by
    intro u v
    rw [hAdef, bit5_all]
    fin_cases u <;> fin_cases v <;> simp [M5] <;> exact H.adj_comm _ _
  have hk := ok5_all (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3)) (decide (H.Adj 0 4)) (decide (H.Adj 1 2))
      (decide (H.Adj 1 3)) (decide (H.Adj 1 4)) (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4))
  rw [← hAdef] at hk
  simp only [ok5, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hk
  rcases hk with ((((⟨S, hS, hm⟩ | ⟨x, hx, hxA⟩) | ⟨x, hx, hxA⟩) | ⟨x, hx, hxA⟩) | ⟨x, hx, hxA⟩)
  · exfalso
    refine hH S.toFinset (subs5_card S hS).1 (subs5_card S hS).2 ?_
    intro u hu v hv w hw
    rw [hA, hA]
    exact mod_sound 5 A V5 S mem_V5 hm u hu v hv w hw
  · left
    obtain ⟨hb, hinj⟩ := isoC5_ok x hx
    refine ⟨Equiv.ofBijective x.2 (Finite.injective_iff_bijective.mp hinj), ?_⟩
    ext u v
    rw [comap_adj, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hA, ← hxA, hb, tC5_spec]
  · right; left
    obtain ⟨hb, hinj⟩ := isoP5_ok x hx
    refine ⟨Equiv.ofBijective x.2 (Finite.injective_iff_bijective.mp hinj), ?_⟩
    ext u v
    rw [comap_adj, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hA, ← hxA, hb, tP5_spec]
  · right; right; left
    obtain ⟨hb, hinj⟩ := isoBu_ok x hx
    refine ⟨Equiv.ofBijective x.2 (Finite.injective_iff_bijective.mp hinj), ?_⟩
    ext u v
    rw [comap_adj, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hA, ← hxA, hb, tBu_spec]
  · right; right; right
    obtain ⟨hb, hinj⟩ := isoHo_ok x hx
    refine ⟨Equiv.ofBijective x.2 (Finite.injective_iff_bijective.mp hinj), ?_⟩
    ext u v
    rw [comap_adj, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hA, ← hxA, hb, tHo_spec]

end S44E61

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1.H1 :=
  ⟨S44E61.four, S44E61.five⟩

import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3

-- Credit: @longvvy

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open SimpleGraph

/-!
# Three longest paths at cyclomatic rank at most seven

If no vertex is common to the three longest paths, each pair must share
at least three connected components. Counting edges and vertices then
forces exactly three components per pair and cyclomatic rank seven.
We reconstruct the corresponding subpaths and verify every exchange
inside the graph. The final proof is in `Segments.Replay.complete`.

The counting argument and the finite certificates are independent.
For the latter, a common segment has two ports. The ports have the same
location for a singleton. The three path orders determine which gaps
can be reconnected. The surviving layouts are ruled out by exact
comparisons of lists of edges, including multiplicity.
-/

namespace RankSeven
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b c d e f : V}

theorem outside_bound {rank : ℕ} (hg : G.Connected)
    (hr : G.edgeSet.ncard + 1 ≤ Fintype.card V + rank)
    (S : Finset V) (ha : a ∈ S) (E : Finset (Sym2 V))
    (he : ∀ x ∈ E, x ∈ G.edgeSet)
    (hs : ∀ x ∈ E, ∀ y ∈ x, y ∈ S) :
    E.card + 1 ≤ S.card + rank := by
  classical
  have get (v : V) (hv : v ∉ S) : ∃ w : V, G.Adj v w ∧ G.dist w a < G.dist v a := by
    obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist v a
    cases p with
    | nil => exact (hv ha).elim
    | cons h q =>
      refine ⟨_,h,?_⟩
      rw [← hp, Walk.length_cons]
      exact Nat.lt_succ_of_le (dist_le q)
  choose! g h using get
  let T := Finset.univ \ S
  let F (v : V) := s(v, g v)
  have ho {v} (hv : v ∈ T) : v ∉ S := (Finset.mem_sdiff.mp hv).2
  have hi : Set.InjOn F ↑T := by
    intro x hx y hy heq
    rcases Sym2.eq_iff.mp heq with hxy|⟨h1,h2⟩
    · exact hxy.1
    have h3 := (h x (ho hx)).2
    have h4 := (h y (ho hy)).2
    rw [h2] at h3
    rw [← h1] at h4
    omega
  have hd : Disjoint E (T.image F) := by
    rw [Finset.disjoint_left]
    intro x hx ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact ho hv (hs _ hx v (Sym2.mem_mk_left v (g v)))
  have hk : E ∪ T.image F ⊆ G.edgeSet.toFinset := by
    intro x hx
    rw [Set.mem_toFinset]
    rcases Finset.mem_union.mp hx with hx|hx
    · exact he x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (h v (ho hv)).1
  have hb := Finset.card_le_card hk
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hi,
    ← Set.ncard_eq_toFinset_card'] at hb
  have hT : T.card + S.card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

theorem union_three {α : Type} [DecidableEq α] (A B C : Finset α)
    (h : ∀ x ∈ A, x ∈ B → x ∉ C) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (B ∩ C).card + (C ∩ A).card =
      A.card + B.card + C.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 : (A ∪ B) ∩ C = B ∩ C ∪ C ∩ A := by ext; simp; tauto
  have hd : Disjoint (B ∩ C) (C ∩ A) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact h x (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  rw [h3,Finset.card_union_of_disjoint hd] at h2
  omega

theorem bound {rank : ℕ} (hg : G.Connected) (hr : G.edgeSet.ncard + 1 ≤ Fintype.card V + rank)
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hp : p.IsPath) (hq : q.IsPath) (hs : r.IsPath)
    (hn : ∀ v ∈ p.support, v ∈ q.support → v ∉ r.support) :
    (p.support.toFinset ∩ q.support.toFinset).card +
    (q.support.toFinset ∩ r.support.toFinset).card +
    (r.support.toFinset ∩ p.support.toFinset).card ≤
    (p.edges.toFinset ∩ q.edges.toFinset).card +
    (q.edges.toFinset ∩ r.edges.toFinset).card +
    (r.edges.toFinset ∩ p.edges.toFinset).card + rank + 2 := by
  have h1 := union_three p.support.toFinset q.support.toFinset r.support.toFinset
    (by simpa only [List.mem_toFinset] using hn)
  have h2 := union_three p.edges.toFinset q.edges.toFinset r.edges.toFinset (by
    simp only [List.mem_toFinset]
    rintro x hp' hq' hr'
    induction x using Sym2.inductionOn with
    | _ i j => exact hn i (p.fst_mem_support_of_mem_edges hp') (q.fst_mem_support_of_mem_edges hq') (r.fst_mem_support_of_mem_edges hr'))
  have h3 := outside_bound hg hr (p.support.toFinset ∪ q.support.toFinset ∪ r.support.toFinset)
    (a := a) (by exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr p.start_mem_support))) (p.edges.toFinset ∪ q.edges.toFinset ∪ r.edges.toFinset)
    (by
      simp only [Finset.mem_union,List.mem_toFinset]
      rintro x ((h|h)|h)
      · exact p.edges_subset_edgeSet h
      · exact q.edges_subset_edgeSet h
      · exact r.edges_subset_edgeSet h)
    (by
      simp only [Finset.mem_union,List.mem_toFinset]
      rintro x ((h|h)|h) v hv
      · exact Or.inl (Or.inl (Walk.mem_support_of_mem_edges h hv))
      · exact Or.inl (Or.inr (Walk.mem_support_of_mem_edges h hv))
      · exact Or.inr (Walk.mem_support_of_mem_edges h hv))
  rw [List.toFinset_card_of_nodup hp.support_nodup,
      List.toFinset_card_of_nodup hq.support_nodup, List.toFinset_card_of_nodup hs.support_nodup,
      Walk.length_support, Walk.length_support, Walk.length_support] at h1
  rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup),
      List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hq.support_nodup),
      List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hs.support_nodup),
      Walk.length_edges, Walk.length_edges, Walk.length_edges] at h2
  omega
end RankSeven

namespace RankSeven

def digit (n i : ℕ) := (n >>> (i * 2)) &&& 3
def contacts (x : ℕ) : ℕ :=
  (1440631076180055055549478 >>> (9 * x)) &&& 511
def blocked (x : ℕ) : ℕ :=
  (665354696162411311141297818301650279324391442187247440705044628894384969009906843373042209513462557364635125884933316933751092797358338358976289796915506749521510261766048596001120235177517795138017123081312273262965172738930928598 >>> (16 * x)) &&& 65535
def west (x : ℕ) : ℕ :=
  (10509738338093072 >>> (6 * x)) &&& 63
def east (x : ℕ) : ℕ :=
  (16030168614612670 >>> (6 * x)) &&& 63
def perm (x : ℕ) : ℕ :=
  (6746936868 >>> (6 * x)) &&& 63
def unperm (x : ℕ) : ℕ :=
  (6598301220 >>> (6 * x)) &&& 63
def balance (x : ℕ) : ℕ :=
  (158713004596731589699765846143847759201091642051696326202486299698129588693922772961375269875561879025058948386339946202165924002111754989489986871268548097424081644575107716277373022306065261565173651792522048247080055861829940534585981921276337737407010466922466250640936080957404412800496111940585039917340897125337293483818025016892366730669517013029338339717039581239456627257027205827890283508979868767186437633999523137216448469627077766112486775123960959860713443206056052417380115706986333908836822237143599662676491620066421649715019619205834710924744512908189298295211073401386868123014189133431177952229347615158468848373118480759149235739953156783457797976989277302100088639182208220352654283238767863282550518983419577182549531395320348176212812640286286527674850188744143250776971050722849161271303207790137947446667529638728811240542584602635925310404046092858008789917016347198520141260094669290720599709880494797086212837350932974739495354099259576237959686087863430644268905332194291373749562891495834461759025440109059757683833103545157775669925635271234377723264415822306887799173978185034806920614983021739846302087437034897947954862265255671627776 >>> (81 * x)) &&& 2417851639229258349412351

def bits (n : ℕ) : ℕ := (1 <<< n) - 1
def alt (n : ℕ) (f : ℕ → ℕ) : ℕ := n.rec 0 (fun i acc => acc ||| f i)
def axis (width count : ℕ) (ds : List ℕ) (i : ℕ) : ℕ :=
  let go := fun (p : ℕ × ℕ) (k : ℕ) => (p.1 * k, alt k fun j => p.2 <<< (p.1 * j))
  (ds.foldl go (width * count, bits width <<< (width * i))).2

def wa := axis 1 9 [9,9,6,6,6]
def wb := axis 9 9 [9,6,6,6]
def wc := axis 81 9 [6,6,6]
def pt := axis 729 6 [6,6]
def pu := axis 4374 6 [6]
def pv := axis 26244 6 []
def pick (w : ℕ → ℕ) (f : ℕ → Bool) := alt 9 fun i => if f i then w i else 0
def hit (w : ℕ → ℕ) (d : ℕ → ℕ) (x i : ℕ) := pick w fun a => digit (d a) x == i
def place (w d p g : ℕ → ℕ) (x i : ℕ) :=
  alt 6 fun t => p t &&& hit w d (digit (g t) x) i
def linked (a b c u v : ℕ → ℕ) (i j : ℕ) :=
  alt 3 fun x => place a west v unperm x i &&& (alt 3 fun y =>
    place b east u perm y j &&& pick c (fun z => (contacts z).testBit (x*3+y)))
def excludes (a b c u v : ℕ → ℕ) (r : ℕ) :=
  alt 16 fun d => if (blocked r).testBit d then 0 else linked a b c u v (d/4) (d%4)
def passes (a b : ℕ → ℕ) (t : ℕ) :=
  alt 9 fun x => a x &&& pick b fun y => (balance t).testBit (9*x+y)
def okay (a b c t u v : ℕ → ℕ) (j : ℕ) :=
  let z := t (j / 8) &&& passes a b j
  z ^^^ (z &&& excludes a b c u v j)
def allowed (a b c t u v : ℕ → ℕ) :=
  alt 48 (okay a b c t u v)
def sorted := alt 9 fun x =>
  wa x &&& pick wb (x ≤ ·) &&& pick wc (x ≤ ·)
def one := okay wa wb wc pt pu pv
def two := okay wb wc wa pu pv pt
def three := okay wc wa wb pv pt pu
def alive := sorted &&& (alt 48 one) &&& (alt 48 two) &&& (alt 48 three)
def pos (a b c t u v : ℕ) := a + 9*b + 81*c + 729*(t/8) + 4374*(u/8) + 26244*(v/8)
def s1 := 1 <<< pos 7 7 7 34 34 34
def s2 := 1 <<< pos 2 2 2 33 33 33
def s3 := 1 <<< pos 2 4 7 18 9 35
def restrictRows (r : ℕ → ℕ) (i j k l : ℕ) := alt 48 fun z =>
  (r z &&& (if z == i then 0 else s1)) ||| (r z &&& (if z == j then 0 else s2)) |||
  (r z &&& (if z == k || z == l then 0 else s3))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem packing :
    alive = s1 ||| s2 ||| s3 ∧
    restrictRows one 34 33 18 18 = 0 ∧
    restrictRows two 34 33 9 9 = 0 ∧
    restrictRows three 34 33 35 39 = 0 := by decide +kernel
end RankSeven

namespace RankSeven
theorem bit_alt (n : ℕ) (f : ℕ → ℕ) (z : ℕ) :
    (alt n f).testBit z = true ↔ ∃ i < n, (f i).testBit z = true := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    change (alt n f ||| f n).testBit z = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    exact (Nat.exists_lt_succ_right).symm

def Reads (k z x : ℕ) (f : ℕ → ℕ) := ∀ i < k, (f i).testBit z = true ↔ i = x

def repeatAxis (p : ℕ × ℕ) (k : ℕ) :=
  (p.1 * k, alt k fun j => p.2 <<< (p.1 * j))

theorem initial (n k a z : ℕ) (hz : z < n) :
    ∀ i < k, (bits n <<< (n*i)).testBit (z+n*a) = true ↔ i = a := by
  intro i _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bits,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    rcases lt_trichotomy i a with h'|h'|h'
    · have := Nat.mul_le_mul_left n h'
      rw [Nat.mul_succ] at this
      omega
    · exact h'
    · have := Nat.mul_le_mul_left n h'
      rw [Nat.mul_succ] at this
      omega
  · rintro rfl
    omega

theorem bit_pick (z x : ℕ) (w : ℕ → ℕ) (hw : Reads 9 z x w) (hx : x < 9)
    (f : ℕ → Bool) : (pick w f).testBit z = true ↔ f x = true := by
  simp only [pick,bit_alt]
  constructor
  · rintro ⟨i,hi0,hi⟩
    split at hi
    · rwa [← (hw i hi0).mp hi]
    · simp at hi
  · intro h
    exact ⟨x,hx,by rw [if_pos h, hw x hx]⟩

theorem bit_place (z a t : ℕ) (w p d g : ℕ → ℕ) (hw : Reads 9 z a w)
    (hp : Reads 6 z t p) (ha : a < 9) (ht : t < 6) (x i : ℕ) :
    (place w d p g x i).testBit z = true ↔ digit (d a) (digit (g t) x) = i := by
  simp only [place,bit_alt,Nat.testBit_and,Bool.and_eq_true, hit, bit_pick z a w hw ha,
    beq_iff_eq]
  constructor
  · rintro ⟨j,hj,hj1,hj2⟩
    rwa [← (hp j hj).mp hj1]
  · exact fun h => ⟨t,ht,(hp t ht).mpr rfl,h⟩

def Compatible (a b c t u v : ℕ) : Prop :=
  (balance t).testBit (9*a+b) = true ∧
  ∀ x < 3, ∀ y < 3, (contacts c).testBit (x*3+y) = true →
    (blocked t).testBit
      (digit (west a) (digit (unperm (v/8)) x)*4 + digit (east b) (digit (perm (u/8)) y)) = true

theorem bit_okay {z a b c t u v : ℕ} {A B C T U V : ℕ → ℕ}
    (ha : a < 9) (hb : b < 9) (hc : c < 9) (htt : t < 48) (hu : u < 48) (hv : v < 48)
    (ra : Reads 9 z a A) (rb : Reads 9 z b B) (rc : Reads 9 z c C)
    (rt : Reads 6 z (t/8) T) (ru : Reads 6 z (u/8) U) (rv : Reads 6 z (v/8) V)
    (h : Compatible a b c t u v) :
    (okay A B C T U V t).testBit z = true := by
  have hp : (passes A B t).testBit z = true := by
    rw [passes,bit_alt]
    exact ⟨a,ha,by rw [Nat.testBit_and, Bool.and_eq_true, ra a ha, bit_pick z b B rb hb]
                   exact ⟨rfl,h.1⟩⟩
  have hn : (excludes A B C U V t).testBit z ≠ true := by
    rw [Ne, excludes, bit_alt]
    rintro ⟨d,_,hd⟩
    split at hd
    · simp at hd
    · rename_i hbad
      simp only [linked,bit_alt,Nat.testBit_and,Bool.and_eq_true,bit_pick z c C rc hc,
        bit_place z a (v/8) A V west unperm ra rv ha (by omega),
        bit_place z b (u/8) B U east perm rb ru hb (by omega)] at hd
      obtain ⟨x,hx,h1,y,hy,h2,h3⟩ := hd
      have hh := h.2 x hx y hy h3
      rw [h1,h2, show d / 4 * 4 + d % 4 = d by omega] at hh
      exact hbad hh
  have ht := (rt (t/8) (by omega)).mpr rfl
  simp [okay,hp,ht,Bool.eq_false_iff.mpr hn]


def Cell (k x z n : ℕ) (p : ℕ → ℕ × ℕ) : Prop :=
  ∀ i < k, (p i).1 = n ∧ (∀ r ≥ n, (p i).2.testBit r ≠ true) ∧
    ((p i).2.testBit z = true ↔ i = x)

theorem cell0 (n k a z : ℕ) (hz : z < n) :
    Cell k a (z+n*a) (n*k) (fun i => (n*k, bits n <<< (n*i))) := by
  intro i hi
  refine ⟨rfl, ?_, initial n k a z hz i hi⟩
  intro r hr
  change ¬ (bits n <<< (n*i)).testBit r = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bits,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have h := Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at h
  omega

theorem cellNext {k x z n : ℕ} {p : ℕ → ℕ × ℕ} (h : Cell k x z n p)
    {y j : ℕ} (hz : z < n) (hj : j < y) :
    Cell k x (z+n*j) (n*y) (fun i => repeatAxis (p i) y) := by
  intro i hi
  obtain ⟨he,hb,ht⟩ := h i hi
  simp only [repeatAxis, he, true_and, Ne,bit_alt,Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro r hr ⟨s,hs,_,h'⟩
    have := Nat.mul_le_mul_left n hs
    rw [Nat.mul_succ] at this
    exact hb _ (by omega) h'
  constructor
  · rintro ⟨s,_,h1,h2⟩
    rcases lt_trichotomy s j with h'|h'|h'
    · have := Nat.mul_le_mul_left n h'
      rw [Nat.mul_succ] at this
      exact (hb _ (by omega) h2).elim
    · subst s
      rw [Nat.add_sub_cancel] at h2
      exact ht.mp h2
    · have := Nat.mul_le_mul_left n h'
      rw [Nat.mul_succ] at this
      omega
  · intro e
    exact ⟨j,hj, by omega,by rw [Nat.add_sub_cancel,ht]; exact e⟩

theorem cellRead {k x z n : ℕ} {p : ℕ → ℕ × ℕ} (h : Cell k x z n p) :
    Reads k z x (fun i => (p i).2) := fun i hi => (h i hi).2.2

set_option maxHeartbeats 580000 in
theorem axes {a b c t u v : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (ht : t < 48) (hu : u < 48) (hv : v < 48) :
    let z := pos a b c t u v
    Reads 9 z a wa ∧ Reads 9 z b wb ∧ Reads 9 z c wc ∧
    Reads 6 z (t/8) pt ∧ Reads 6 z (u/8) pu ∧ Reads 6 z (v/8) pv := by
  have ht' : t/8 < 6 := by omega
  have hu' : u/8 < 6 := by omega
  have hv' : v/8 < 6 := by omega
  dsimp only [pos]
  rw [show a + 9*b = 0+1*a + 9*b from by omega]
  unfold wa wb wc pt pu pv axis
  simp only [List.foldl_cons,List.foldl_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cellRead (cellNext (cellNext (cellNext (cellNext (cellNext (cell0 1 9 a (0) (by omega)) (by omega) hb) (by omega) hc) (by omega) ht') (by omega) hu') (by omega) hv')
  · exact cellRead (cellNext (cellNext (cellNext (cellNext (cell0 9 9 b (0+1*a) (by omega)) (by omega) hc) (by omega) ht') (by omega) hu') (by omega) hv')
  · exact cellRead (cellNext (cellNext (cellNext (cell0 81 9 c (0+1*a+9*b) (by omega)) (by omega) ht') (by omega) hu') (by omega) hv')
  · exact cellRead (cellNext (cellNext (cell0 729 6 (t/8) (0+1*a+9*b+81*c) (by omega)) (by omega) hu') (by omega) hv')
  · exact cellRead (cellNext (cell0 4374 6 (u/8) (0+1*a+9*b+81*c+729*(t/8)) (by omega)) (by omega) hv')
  · exact cellRead (cell0 26244 6 (v/8) (0+1*a+9*b+81*c+729*(t/8)+4374*(u/8)) (by omega))
end RankSeven

namespace RankSeven

theorem liveRow {r : ℕ → ℕ} {i j k l x z : ℕ}
    (e : restrictRows r i j k l = 0) (h : x < 48) (b : (r x).testBit z = true) :
    (s1.testBit z = true → x = i) ∧ (s2.testBit z = true → x = j) ∧
    (s3.testBit z = true → x = k ∨ x = l) := by
  have hn : ¬(restrictRows r i j k l).testBit z = true := by rw [e]; simp
  rw [restrictRows,bit_alt] at hn
  have hn' := fun y => hn ⟨x, h, y⟩
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true, b,
    true_and] at hn'
  refine ⟨fun h1 => ?_,fun h2 => ?_,fun h3 => ?_⟩
  · by_contra hi
    apply hn'
    exact Or.inl (Or.inl (by simpa [hi] using h1))
  · by_contra hj
    apply hn'
    exact Or.inl (Or.inr (by simpa [hj] using h2))
  · by_contra hk
    apply hn'
    exact Or.inr (by simpa [not_or.mp hk |>.1, not_or.mp hk |>.2] using h3)

theorem posEq {m n : ℕ} (h : ((1 : ℕ) <<< m).testBit n = true) : m = n := by
  rwa [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h

set_option maxHeartbeats 1300000 in
theorem selection {a b c t u v : ℕ}
    (hab : a ≤ b) (hac : a ≤ c) (hb : b < 9) (hc : c < 9)
    (ht : t < 48) (hu : u < 48) (hv : v < 48)
    (hx : Compatible a b c t u v)
    (hy : Compatible b c a u v t)
    (hz : Compatible c a b v t u) :
    (a = 7 ∧ b = 7 ∧ c = 7 ∧ t = 34 ∧ u = 34 ∧ v = 34) ∨
    (a = 2 ∧ b = 2 ∧ c = 2 ∧ t = 33 ∧ u = 33 ∧ v = 33) ∨
    (a = 2 ∧ b = 4 ∧ c = 7 ∧ t = 18 ∧ u = 9 ∧ (v = 35 ∨ v = 39)) := by
  have ha := lt_of_le_of_lt hab hb
  let z := pos a b c t u v
  obtain ⟨ra,rb,rc,rt,ru,rv⟩ := axes ha hb hc ht hu hv
  have h1 : (one t).testBit z = true := bit_okay ha hb hc ht hu hv ra rb rc rt ru rv hx
  have h2 : (two u).testBit z = true := bit_okay hb hc ha hu hv ht rb rc ra ru rv rt hy
  have h3 : (three v).testBit z = true := bit_okay hc ha hb hv ht hu rc ra rb rv rt ru hz
  obtain ⟨e,p,q,r⟩ := packing
  have f := liveRow p ht h1
  have g := liveRow q hu h2
  have h := liveRow r hv h3
  have hal : alive.testBit z = true := by
    simp only [alive,sorted, Nat.testBit_and,Bool.and_eq_true,bit_alt]
    refine ⟨⟨⟨⟨a,ha,⟨(ra a ha).mpr rfl, ?_⟩, ?_⟩,t,ht,h1⟩,u,hu,h2⟩,v,hv,h3⟩
    · rw [bit_pick z b wb rb hb, decide_eq_true_eq]; exact hab
    · rw [bit_pick z c wc rc hc, decide_eq_true_eq]; exact hac
  rw [e, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true,Bool.or_eq_true] at hal
  rcases hal with (h0|h0)|h0
  · have hz' := posEq h0
    refine Or.inl ⟨?_,?_,?_,f.1 h0,g.1 h0,h.1 h0⟩ <;> unfold z pos at hz' <;> omega
  · have hz' := posEq h0
    refine Or.inr (Or.inl ⟨?_,?_,?_,f.2.1 h0,g.2.1 h0,h.2.1 h0⟩) <;>
      unfold z pos at hz' <;> omega
  · have hz' := posEq h0
    refine Or.inr (Or.inr ⟨?_,?_,?_,or_self_iff.mp (f.2.2 h0),
      or_self_iff.mp (g.2.2 h0),h.2.2 h0⟩) <;> unfold z pos at hz' <;> omega

end RankSeven

namespace RankSeven

-- Each digit is an oriented gap. The low bit reverses its direction.
def code (j e : ℕ) : ℕ := (j >>> (5*e)) &&& 31
def side (t i : ℕ) :=
  2 * digit (perm (t/8)) i + (if t.testBit (2-i) then 1 else 0)

-- Ordinary labels 0 to 5 are the two ends of each common segment.
-- A new connecting path has ends 6 and 7. Labels 8 to 11 are the four leaves.
def boundary (t d r : ℕ) :=
  let n := if d < 16 then 5 else 4
  let b := (r/2)/n
  let i := (r/2)%n
  let j := if b == 0 then d/4 else d%4
  let a := i - (if d < 16 && j < i then 1 else 0)
  let pt := fun z => if b == 0 then 2*z else side t z
  if r%2 == 0 then
    if d < 16 && i == j+1 then 6+b else
    if a == 0 then 8+b*2 else (pt (a-1)) ^^^ 1
  else
    if d < 16 && i == j then 6+b else
    if a == 3 then 9+b*2 else pt a

def anyMask (n : ℕ) (f : ℕ → ℕ) := alt n (fun i => 1 <<< f i)

def traceOK (t d w off : ℕ) : Bool :=
  let k := if d < 16 then 4 else 3
  let p := fun i => code w (off+i)
  let stop := fun i => boundary t d (p i ^^^ 1)
  8 ≤ boundary t d (p 0) && 8 ≤ stop k &&
  anyMask k (fun i => (stop i)/2) == bits k &&
  (List.range k).all (fun i => (stop i ^^^ 1) == boundary t d (p (i+1)))

def pairOK (t d w : ℕ) : Bool :=
  let n := if d < 16 then 5 else 4
  anyMask (2*n) (fun i => code w i / 2) == bits (2*n) &&
    traceOK t d w 0 && traceOK t d w n

def countAt (a i : ℕ) : ℕ :=
  let x := if i < 4 then west a else east a
  ((List.range 3).filter (fun j => digit x j == i%4)).length

def balancedAt (w a b : ℕ) : Bool :=
  let piece := fun j => code w j / 2
  ((List.range 4).map (fun j => countAt (if piece j < 4 then a else b) (piece j))).sum == 3
def exchanges : List (List ℕ) := [
  [321492815936, 485675446336, 321224388672, 493996937536, 312902881600, 485407011136, 312634454336],
  [321224388672, 493996937536, 312634454336],
  [321492815936, 485407011136, 312634454336],
  [312634454336],
  [321492815936, 485675446336, 321224388672],
  [321224388672],
  [321492815936],
  [],
  [312634454336],
  [312634454336],
  [312634454336],
  [486749189184, 312869328192, 312634454336],
  [],
  [],
  [],
  [486749189184],
  [321492815936],
  [],
  [321492815936],
  [],
  [321492815936],
  [],
  [321492815936, 494030492000, 311829139808],
  [494030492000],
  [494064052288],
  [494064052288, 484634301856, 484432981408],
  [],
  [484432981408],
  [],
  [484432981408],
  [],
  [484432981408],
  [483527954816],
  [],
  [],
  [],
  [494264422464, 483527954816, 483527004544],
  [494264422464],
  [494264422464],
  [494264422464],
  [],
  [484432981408],
  [494096657472],
  [494096657472, 484601696672, 484432981408],
  [494264422464],
  [494264422464, 484433931680, 484432981408],
  [494264422464, 494097607744, 494096657472],
  [494264422464, 494097607744, 494096657472, 484601696672, 484600746400, 484433931680, 484432981408]]
def joins : List ℕ := [
  2379944869464254265689488424421441969175748665545504774835070540567755064104476215543651614062425192263019562572306369797106469312264372831345997505379490769562578050674373128741612370617315947552395997842884218314070266323862748677839982976,
  2379944869464257640116875826720089518859669913835572655000516218554386287684319581776554328319954384771731178336050754367469529188503512798623905828123430169954154599508705588392834414745164038316287706971564675846793516434992725189797810560,
  2379944869464254265689488424421441969175748665545504774835070540567755064104476215543651615955392078755165728488125393284766224452119135716964711823527884352058659043171330896904358093386055495568422843033290521318641337567613888979395613056,
  2379944869464257640116875826720089518859669913835572655000516218554386287684319581776554330212921271263877344251869777855129284328358275684242620146271392128291354960313545251581624866462976846411263258289649141084300005307324231949293392256,
  2379944869464254265689488424421441969175748665545504774835070540567755064104476215543651614062425192263019562572306369797106469312264372831345997505379490769562578051721125315993110585454826767289235802718012201908019169431419073478428670336,
  2379944869464257640116875826720089518859669913835572655000516218554386287684319581776554328319954384771731178336050754367469529188503512798623905828123430169954154600555457775644332629582674858053127511846692659440742419542549049990386497920,
  2379944869464254265689488424421441969175748665545504774835070540567755064104476215543651615955392078755165728488125393284766224452119135716964711823527884352058659044218083084155856308211306362670348635688775074324866428936484447054859876736,
  2379944869464257640116875826720089518859669913835572655000516218554386287684319581776554330212921271263877344251869777855129284328358275684242620146271392128291354961360297438833123081692806150465351454193366903485410884052824479565603158400,
  2379944869464257690723205449678947398376391110324234519608609968517266376927025205674983960060322133159242133973486879354026372775097777677019917880253602727406643328543134368464829427028488871166397183318747475898917116459163891692728422784,
  2379944869464257690723205449681933094571291941854625433989910571163445472407523028977009800004954150258664945627361435282280933728348246714532282184127455516662183703706452113444973065309384965947755219528805112687642981709639687986047291776,
  2379944869464254265689488424424484170736717218389900674994726784355380171610123289753547878634351229500721814094557736136883989840248233736088177438906409477319712479717400662157784874540239316156053093764162513492699911125433052214698643840,
  2379944869464254265689488424424484170736717218389900674994724432222207376740549336480725103929326521478153546925317043738441411664137823344810264791678840524225121646138804776255914399444304094259940995474487108346524010872078553592916808064,
  2379944869464257690723205449678947398376391110324234519608609968517266376927025205674983960060322133159241502802977652345566206465845005857468986742350927510446552586906382317596557634250782491588284790884468593154523261198783889361773017472,
  2379944869464257690723205449681933094571291941854625433989910571163445472407523028977009800004954150258664945627361435282280933728348246714532282184127455516662183704753204300696471280539214270001831380364605440255408538372958984013158562176,
  2379944869464254265689488424424484170736717218389900674994726784355380171610123289753547878634351229500721814358040950778595626493724712771440093525551050896919333067351309450763427476891795735751213368903521135253416410398269669848415484288,
  2379944869464254265689488424424484170736717218389900674994724432222207376740549336480725103929326521478153546925317043738441411664137823344810264791678840524225121647185556963507412614674133398314029191378204870747634889617578801218889955712,
  2379944869464254265689488424424421735776630215459360464443373490694669608625996323174653083543784611488479327993459233206002876380118394321828029681175412988831256528478944685418208197070115735301003788370608224488267928595441965751282973056,
  2379944869464257640116875826721926014989470897474873490601636764562071424978380130030364767460966570652473180189811251970807846194147665977102026056402514317047673317436260583207599896879229956354917619986414242178339416130607933873407408512,
  2379944869464254265689488424424483533503158212704091333223770329147012665924685963986840177071518294858627028492722525634277486169018439535115897786991922821981181769004964217370012983543082182147224372414512583489212281641222423097050151296,
  2379944869464257640116875826721926014989470897474873490601636764562071424978380130030364767460966570652474861285289488735255014542318340099661656859607652145818251045287883420392541505355820875867184252890907565269471813628576748613640141184,
  2379944869464254265689488424424421735776630215459360464443373490694669608625996323174653081649943635411177760568455747985283462346999065876631509933111431897541276463571267801752816765235421318264448783182828233710559370293932026646416079232,
  2379944869464257640116875826723086727821746868902865115618244597776673602681772772575825700397905928421047869222263863817947816248620247072566896189177784533702131029503973697501451294486403214595133262486933496324611050693259486141415438720,
  2379944869464254265689488424421441969175748665545504774835070540567755064104476215543651614062425192263021244643764337817326469723713740360538353336934478945524766661371412250091221816834523826583947850403049284966493205919323116419433371008,
  2379944869464257640116875826720089518859669913835572655000516218554386287684319581776554328319954384771732860407508722387689529599952880327816261659678418345916343210205744709742443860974631869982753571751373173086940267769138599043246069120,
  2379944869464257690723205449678947398376391110324234519608607616384093582057451252402161185355297425136673866804246186957041935581743353248405769620297078445769081522709957216225489897199202195955364159782670234299407877741805652526083086720,
  2379944869464257690723205449678947398376391110324234519608607616384093582057451252402161185355297425136673866804246186955583242971576999353179818199533776812897364980508302843697346645800626083446775677948353037833844889848155416983444658560,
  2379944869464257690678021269433691425470449693011545494508655322377303708716875379661130714922763414372159411905441046643468318672553469813904655213463780610128743266397921576216887838836115156854549373433013224449798891519747283811629021568,
  2379944869464257690678021269433691425470449693011545494508655322377303708716875379661130714922763414372159411905441046642009626062387115918678703792700478977257026724196267203688744587446733736982841857215485814775516484163752197452345129344,
  2379944869464257690723205449678947398376391110324234519608609980765068542613469185909477898280310271757983477125368060337559387348335893128904631265895459880186991613101791565118572328032019847910746764408847503094865397585697605639782021504,
  2379944869464257690723205449678947398376391110324234519608609053066240882136149752940206115874001653397490036904270749367304414945347701630239369141190105235978355410562103293425632952210994900676514907078610332789675973274603794113036302720,
  2379944869464254265689488424424484170736717218389900674994726782843585495497408349753034026255791037044924675413660626147368438277968540169302320754648152805976521163828105500776093683883907688824749346428552450042433567353955182241307441536,
  2379944869464254265689488424424484170736717218389900674994725868904354676819247837018770034448030749738969717025341606148696325842522961746746931360384252777889908714607656577621555582789284224995578261136702650201146463143248376821449243008,
  2379944869464254265689488424424485264323777152739393433883803729071060964601913112580533441425481940942962374711252087278055639531688849899573240728944930792840711186944206548050856297390800759948200005961308416333327330492477696230033602944,
  2379944869464257628385760234715164276090354413057914171927361924407296592017673805410051641508889810757325670169687745994915842131598135943137433960978526906105819517227164614550582652651806921522244512162711660617461439052451974947640195456,
  2379944869464257611345821622641759955620739462612314721068710432621129964169893303726526104102359248522586635548674725350142695332599392867816730325013050412642270050388026364731291226491385016838279519278778031890315738453559385411532896640,
  2379944869464257628385760234715164276090354413057914171927359573793721782383618200096878348857994470440005219934928169262769407998339338819036742902184795808102616235637363849780805926884247958581926228973792981703241984090489301453467302272,
  2379944869464254265689488424421441969175748665545504774835072892700927858971953856629033531482882089349189516721141788230097606772750568192078337811148783407709376219720779451299986189620491718304019082059527783712463663031751971849837361536,
  2379944869464256377330670656213196351881529819345397047346648917937755767834305431291388387807544702607194127593183512477544328029414537494080806387348221351994603264204752880609061427434237814719706553492480946340128607782510005034756356480,
  2379944869464256325092062338479351022589965970598026819128505627494595117700261861903721536155321806045842534164884414582633725053243696961504494588085115050099099210013136222213167367085928712134474263214934362466767399945527593133037599104,
  2379944869464256325092062338479351022589965970598026819128503275361422322832780621686274936812985908167488707863503257652797841276761514827457390221015809762853058928999772832133857255228275796668423208407077834048145221786747157898865424768,
  2379944869464254265689488424424485264323777152739393433883801376937888169734470338076020130556271616221024583036015611873978062432835024950728618846070736399379216817162673925790979294403764927108951622875440528434962159493121212424760342912,
  2379944869464254265689488424424485264323777152739393433883801376937888169734470338076020130556271616221024583036015611872519369822668671055502667425307434766507500274961019553262836043014383507237244106657913119024813145174843637676175276416,
  2379944869464254265689488424424485264323777152739393433883801376937888169732339159307710666720457232920395749692492423771529642014913219560618598226700637446978018146996344129497308551502158360940562167134098542691446715721282611315059734912,
  2379944869464254265689488424424485264323777152739393433883801376937888169732339159307710666720457232920395749692492423770070949404746865665392646805937335814106301604794689756969165300105071389988269790253974099146156341191756041689606830464,
  2379944869464254265689488424421441969175748665545504774835070540567755064104511082124520220613671764627251725045905312826020029673896743243233777871898630720640271305568725746051432665064604228395099163180286740186146130608346153945085262208,
  2379944869464254265689488424421441969175748665545504774835070540567755064104511082124520220613671764627251725045905312824561337063730389348007826451135329087768554763367071373523289413675179407770769468469700354151204773549516877009176927616,
  2379944869464254265689488424421441969175748665545504774835070540567755064102379903356210756777857381326622891702382124723571609255974937853123695308904490061846683179772917032746438443731805918543759064739258933445790705520005184369583463808,
  2379944869464254265689488424421441969175748665545504774835070540567755064102379903356210756777857381326622891702382124722112916645808583957897743888141188428974966637571262660218295192334718947591466687859134489900500330990478614744130559360]

def shifts (t : ℕ) := exchanges[t]?.getD []
def reconnect (t d : ℕ) := ((joins[t]?.getD 0) >>> (50*d)) &&& (bits 50)

def lineCheck (t : ℕ) :=
  (shifts t).all (pairOK t 16) &&
    (List.range 16).all (fun d =>
      (blocked t).testBit d || pairOK t d (reconnect t d)) &&
    (List.range 81).all (fun s =>
      (balance t).testBit s || (shifts t).any fun j => !(balancedAt j (s/9) (s%9)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
theorem allLines : (List.range 48).all lineCheck = true := by decide +kernel

end RankSeven

namespace RankSeven.Routes
abbrev Path := List ℕ
abbrev Scene := List Path

def edge (a b : ℕ) : ℕ := min a b * 32 + max a b

def routeEdges (p : Path) := (p.zip p.tail).map (fun e => edge e.1 e.2)

def edges (g : Scene) := g.flatMap routeEdges

def group (i : ℕ) : ℕ := if i < 18 then i/2 else i

-- The two ends of a shared string are permitted only as consecutive stops.
def simple : Path → Bool
  | [] => true
  | a :: p => a < 24 && p.all (· != a) && p.tail.all (fun b => group b != group a) && simple p

def valid (g : Scene) (p : Path) : Bool :=
  simple p && (routeEdges p).all (edges g |>.contains ·)

def positive (e : ℕ) := (e % 32 < 18) && (group (e/32) != group (e%32))

def proves (g test : Scene) (slack : List ℕ) : Bool :=
  g.length == test.length && test.all (valid g) &&
  slack.any positive && (edges test).isPerm (edges g ++ slack)

def cost (w : ℕ → ℕ) (p : Path) := ((routeEdges p).map w).sum

theorem sumCost (w : ℕ → ℕ) (g : Scene) :
    (g.map (cost w)).sum = ((edges g).map w).sum := by
  induction g with
  | nil => rfl
  | cons p g ih => simp [edges, cost] at ih ⊢; exact ih

theorem consequence {g test : Scene} {slack : List ℕ}
    (h : proves g test slack = true) (w : ℕ → ℕ) (L : ℕ)
    (pos : ∀ e, positive e = true → 0 < w e)
    (same : ∀ p ∈ g, cost w p = L)
    (maximal : ∀ p, valid g p = true → cost w p ≤ L) : False := by
  simp only [proves,Bool.and_eq_true, beq_iff_eq,List.all_eq_true,List.any_eq_true,
    List.isPerm_iff] at h
  obtain ⟨⟨⟨hne,good⟩,e,he,hp⟩,perm⟩ := h
  have high : 0 < (slack.map w).sum := by
    obtain ⟨a,b,rfl⟩ := List.append_of_mem he
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have := pos e hp
    omega
  have upper (m : Scene) (hm : ∀ p ∈ m, valid g p = true) :
      (m.map (cost w)).sum ≤ m.length * L := by
    induction m with
    | nil => simp
    | cons a m ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih fun p h => hm p (List.mem_cons_of_mem _ h))
        (maximal a (hm a (List.mem_cons_self ..)))
  have lower (m : Scene) (hm : ∀ p ∈ m, cost w p = L) :
      (m.map (cost w)).sum = m.length * L := by
    induction m with
    | nil => simp
    | cons a m ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm,
        ih fun p h => hm p (List.mem_cons_of_mem _ h),hm a (List.mem_cons_self ..)]
  have u := upper test good
  rw [sumCost,(perm.map w).sum_eq, List.map_append,List.sum_append,← sumCost,
    lower g same, hne] at u
  omega

def start0 : Scene := [[18,0,1,16,17,13,12,14,15,2,3,4,5,19],[20,6,7,4,5,1,0,2,3,8,9,10,11,21],[22,12,13,10,11,7,6,8,9,14,15,16,17,23],[18,0,1,16,17,13,12,14,15,2,3,4,5,19],[20,6,7,4,5,1,0,2,3,8,9,10,11,21],[22,12,13,10,11,7,6,8,9,14,15,16,17,23]]
def result0 : Scene := [[18,0,1,16,17,13,12,14,15,2,3,4,7,6,8,9,10,11,21],[18,0,1,16,17,13,12,14,15,2,3,8,9,10,11,7,4,5,19],[19,5,4,3,2,0,1,16,15,14,9,8,6,7,11,10,13,12,22],[20,6,7,4,5,1,0,2,3,8,9,10,13,12,14,15,16,17,23],[20,6,7,4,5,1,16,17,13,12,14,15,2,3,8,9,10,11,21],[22,12,13,10,11,7,6,8,9,14,15,2,3,4,5,1,16,17,23]]
def surplus0 : List ℕ := [48,48,48,529,433,397,397,398,398,463,463,79,79,67,67,100,135,135,199,200,265,265,298,298,331,104,235,133,333,37]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem checked0 : proves start0 result0 surplus0 = true := by decide +kernel

def start1 : Scene := [[18,16,17,13,12,0,1,2,3,4,5,15,14,19],[20,2,3,6,7,1,0,8,9,4,5,10,11,21],[22,12,13,6,7,10,11,9,8,14,15,16,17,23]]
def result1 : Scene := [[18,16,17,13,6,7,10,11,9,8,0,1,2,3,4,5,15,14,19],[20,2,3,6,7,1,0,12,13,17,16,15,14,8,9,4,5,10,11,21],[22,12,13,6,7,10,11,9,8,0,1,2,3,4,5,15,16,17,23]]
def surplus1 : List ℕ := [529,433,205,199,234,331,299,265,8,1,34,67,100,133,175,496]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem checked1 : proves start1 result1 surplus1 = true := by decide +kernel

def start2 : Scene := [[18,17,16,13,12,0,1,2,3,4,5,15,14,19],[20,2,3,6,7,1,0,8,9,4,5,10,11,21],[22,12,13,6,7,10,11,9,8,14,15,16,17,23]]
def result2 : Scene := [[18,17,16,13,6,7,10,11,9,8,0,1,2,3,4,5,15,14,19],[20,2,3,6,7,1,0,12,13,16,15,14,8,9,4,5,10,11,21],[22,12,13,6,7,10,11,9,8,0,1,2,3,4,5,15,16,17,23]]
def surplus2 : List ℕ := [432,205,199,234,331,299,265,8,1,34,67,100,133,175,496]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem checked2 : proves start2 result2 surplus2 = true := by decide +kernel

def start3 : Scene := [[18,16,17,12,13,0,1,2,3,4,5,15,14,19],[20,4,5,0,1,6,7,8,9,10,11,3,2,21],[22,10,11,6,7,12,13,14,15,16,17,9,8,23],[18,16,17,12,13,0,1,2,3,4,5,15,14,19],[20,4,5,0,1,6,7,8,9,10,11,3,2,21],[22,10,11,6,7,12,13,14,15,16,17,9,8,23]]
def result3 : Scene := [[18,16,17,12,13,0,1,6,7,8,9,10,11,3,4,5,15,14,19],[18,16,17,12,13,14,15,5,0,1,6,7,8,9,10,11,3,2,21],[19,14,15,5,4,3,2,1,0,13,12,17,9,8,7,6,11,10,22],[20,4,5,0,1,2,3,11,6,7,12,13,14,15,16,17,9,8,23],[20,4,5,0,1,6,7,12,13,14,15,16,17,9,10,11,3,2,21],[22,10,11,3,4,5,0,1,6,7,12,13,14,15,16,17,9,8,23]]
def surplus3 : List ℕ := [529,401,397,397,1,1,38,38,199,199,232,265,298,331,107,107,107,100,133,175,463,463,430,430,5,5,305,305,236,496]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem checked3 : proves start3 result3 surplus3 = true := by decide +kernel

end RankSeven.Routes


namespace RankSeven

def position (a b u v x y : ℕ) : ℕ :=
  digit (west a) (digit (unperm (v/8)) x)*4 + digit (east b) (digit (perm (u/8)) y)

-- Geometric interpretation of the two kinds of exchange.
structure Stable (a b c t u v : ℕ) : Prop where
  equal : ∀ j, pairOK t 16 j = true → balancedAt j a b = true
  separate : ∀ x < 3, ∀ y < 3, (contacts c).testBit (x*3+y) = true →
    ∀ j, pairOK t (position a b u v x y) j ≠ true

theorem toCompatible {a b c t u v : ℕ} (h : Stable a b c t u v)
    (ha : a < 9) (hb : b < 9) (ht : t < 48) : Compatible a b c t u v := by
  have hrow := List.all_eq_true.mp allLines t (List.mem_range.mpr ht)
  simp only [lineCheck, Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true'] at hrow
  obtain ⟨⟨sw,br⟩,ba⟩ := hrow
  constructor
  · rcases ba (9*a+b) (by omega) with ok|⟨j,hj,wrong⟩
    · exact ok
    · rw [show (9*a+b)/9 = a by omega, show (9*a+b)%9 = b by omega,
          h.equal j (sw j hj)] at wrong
      contradiction
  intro x hx y hy hit
  have small (n i : ℕ) : digit n i < 4 := by
    have h1 : digit n i ≤ 3 := Nat.and_le_right ..
    omega
  have hd : position a b u v x y < 16 := by
    unfold position
    have := small (west a) (digit (unperm (v/8)) x)
    have := small (east b) (digit (perm (u/8)) y)
    omega
  exact (br _ hd).resolve_right (h.separate x hx y hy hit _)

open Routes

def arrangement : List (List ℕ) :=
  [[0,0,1,0,1,1],[0,0,1,1,0,1],[0,0,1,1,1,0],[0,1,0,0,1,1],[0,1,0,1,0,1],
   [0,1,0,1,1,0],[0,1,1,0,0,1],[1,0,0,0,1,1],[1,0,0,1,0,1]]

def itinerary (k prev a v : ℕ) : Path :=
  let word := arrangement[a]?.getD []
  (18+2*k) :: ((word.zipIdx.flatMap fun zi =>
    let j := ((word.take zi.2).filter (· == zi.1)).length
    let p := if zi.1 == 1 then 6*k + 2*j else 6*prev + side v j
    [p, p ^^^ 1]) ++ [19+2*k])

def scene (a b c t u v : ℕ) : Scene :=
  [itinerary 0 2 a v, itinerary 1 0 b t, itinerary 2 1 c u]

def Extremal (g : Scene) : Prop :=
  ∃ (w : ℕ → ℕ) (L : ℕ), (∀ e, positive e = true → 0 < w e) ∧
    (∀ p ∈ g, cost w p = L) ∧ (∀ p, valid g p = true → cost w p ≤ L)

theorem double {g : Scene} (h : Extremal g) : Extremal (g ++ g) := by
  obtain ⟨w,L,pos,same,high⟩ := h
  refine ⟨w,L,pos,by simpa using same,?_⟩
  intro p hp
  apply high
  simp [valid,edges,List.all_eq_true] at hp ⊢
  exact hp

theorem impossible {g test : Scene} {slack : List ℕ} (h : proves g test slack = true) :
    ¬Extremal g := by
  rintro ⟨w,L,hp,he,hm⟩
  exact consequence h w L hp he hm

theorem noLayout {a b c t u v : ℕ}
    (hab : a ≤ b) (hac : a ≤ c) (hb : b < 9) (hc : c < 9)
    (ht : t < 48) (hu : u < 48) (hv : v < 48)
    (hx : Stable a b c t u v) (hy : Stable b c a u v t)
    (hz : Stable c a b v t u) (hw : Extremal (scene a b c t u v)) : False := by
  have ha := lt_of_le_of_lt hab hb
  have h := selection hab hac hb hc ht hu hv (toCompatible hx ha hb ht)
    (toCompatible hy hb hc hu) (toCompatible hz hc ha hv)
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,h⟩
  · exact impossible checked0 (double hw)
  · exact impossible checked3 (double hw)
  · rcases h with rfl | rfl
    · exact impossible checked1 hw
    · exact impossible checked2 hw

end RankSeven

-- The path cutting and connector arguments adapt the R2.H1 proof
-- by @leonbjorklund (upstream PR 172498). Here a common string can be arbitrarily long.
namespace RankSeven.Separation
open SimpleGraph SimpleGraph.Walk
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d : V}
private theorem appendPathAt {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (meet : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx hy
  have he := meet x hx (List.mem_of_mem_tail hy)
  subst x
  exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hy

private theorem lengthAcrossConnector {a b c d e f : V} {ref : G.Walk e f}
    (longest : IsLongestPath ref) {p : G.Walk a b} {s : G.Walk b c} {q : G.Walk c d}
    (hp : p.IsPath) (hs : s.IsPath) (hq : q.IsPath)
    (ps : ∀ x ∈ s.support, x ∈ p.support → x = b)
    (sq : ∀ x ∈ s.support, x ∈ q.support → x = c)
    (pq : ∀ x ∈ p.support, x ∉ q.support) :
    p.length + s.length + q.length ≤ ref.length := by
  have hps := appendPathAt hp hs (fun x hx hy => ps x hy hx)
  have he := appendPathAt hps hq (by
    intro x hx hq'
    rcases (mem_support_append_iff _ _).mp hx with hp' | hs'
    · exact (pq x hp' hq').elim
    · exact sq x hs' hq')
  simpa only [length_append] using longest.2 _ _ _ he

-- A shortest subwalk between the two sets meets each only at its endpoint.
private theorem trimConnector {A B : Set V} {a b : V} (s : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ (u v : V) (w : G.Walk u v), w.IsSubwalk s ∧ u ∈ A ∧ v ∈ B ∧
      (∀ x ∈ w.support, x ∈ A → x = u) ∧ (∀ x ∈ w.support, x ∈ B → x = v) := by
  classical
  by_cases h : ∃ x ∈ s.support, x ∈ A ∧ x ≠ a
  · obtain ⟨x, hx, hxA, hxa⟩ := h
    obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (s.dropUntil x hx) hxA hb
    exact ⟨u, v, w, hw.trans (s.isSubwalk_dropUntil hx), hrest⟩
  by_cases k : ∃ x ∈ s.support, x ∈ B ∧ x ≠ b
  · obtain ⟨x, hx, hxB, hxb⟩ := k
    obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (s.takeUntil x hx) ha hxB
    exact ⟨u, v, w, hw.trans (s.isSubwalk_takeUntil hx), hrest⟩
  exact ⟨a, b, s, s.isSubwalk_rfl, ha, hb,
    fun x hx hxA ↦ by_contra (fun hn ↦ h ⟨x, hx, hxA, hn⟩),
    fun x hx hxB ↦ by_contra (fun hn ↦ k ⟨x, hx, hxB, hn⟩)⟩
termination_by s.length
decreasing_by
  all_goals classical
  all_goals first | apply Walk.length_dropUntil_lt_length _; assumption | apply Walk.length_takeUntil_lt_length _; assumption

private theorem existsConnector {A B : Set V} (r : G.Walk a b) (hr : r.IsPath)
    (hA : ∃ x ∈ r.support, x ∈ A) (hB : ∃ y ∈ r.support, y ∈ B) :
    ∃ (u v : V) (w : G.Walk u v), (w.IsSubwalk r ∨ w.reverse.IsSubwalk r) ∧ w.IsPath ∧
      u ∈ A ∧ v ∈ B ∧ (∀ x ∈ w.support, x ∈ A → x = u) ∧
      (∀ x ∈ w.support, x ∈ B → x = v) := by
  classical
  obtain ⟨x, hx, hxA⟩ := hA
  obtain ⟨y, hy, hyB⟩ := hB
  obtain ⟨p, q, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy
  rcases (Walk.mem_support_append_iff ..).mp hx with hxp | hxq
  · obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (p.dropUntil x hxp) hxA hyB
    have hs := (hw.trans (p.isSubwalk_dropUntil hxp)).trans (Walk.isSubwalk_of_append_left rfl (p₂ := q))
    exact ⟨u, v, w, .inl hs, Walk.isPath_of_isSubwalk hs hr, hrest⟩
  · obtain ⟨v, u, w, hw, hvB, huA, hVB, hUA⟩ := trimConnector (q.takeUntil x hxq) hyB hxA
    have hs := (hw.trans (q.isSubwalk_takeUntil hxq)).trans (Walk.isSubwalk_of_append_right rfl (p₁ := p))
    exact ⟨u, v, w.reverse, .inr (by simpa using hs), (Walk.isPath_of_isSubwalk hs hr).reverse,
      huA, hvB, by simpa using hUA, by simpa using hVB⟩


section
variable [DecidableEq V]

def meetV (p : G.Walk a b) (q : G.Walk c d) := p.support.toFinset ∩ q.support.toFinset
def meetE (p : G.Walk a b) (q : G.Walk c d) := p.edges.toFinset ∩ q.edges.toFinset

theorem eCard (p : G.Walk a b) (q : G.Walk c d) (hp : p.IsPath) :
    (meetV p q).Nonempty → (meetE p q).card < (meetV p q).card := by
  induction p with
  | nil =>
    intro h
    have := Finset.card_pos.mpr h
    simpa [meetE] using this
  | @cons x y z h p ih =>
    have ht : p.IsPath := hp.of_cons
    have hx : x ∉ p.support := (List.nodup_cons.mp (by simpa using hp.support_nodup :
      (x :: p.support).Nodup)).1
    have vEq : meetV (cons h p) q = (insert x p.support.toFinset) ∩ q.support.toFinset := by
      simp [meetV]
    have eEq : meetE (cons h p) q = (insert s(x,y) p.edges.toFinset) ∩ q.edges.toFinset := by
      simp [meetE]
    by_cases xq : x ∈ q.support
    · rw [vEq, Finset.insert_inter_of_mem (by simpa using xq)]
      change (insert x (meetV p q)).Nonempty → _ < (insert x (meetV p q)).card
      rw [Finset.card_insert_of_notMem (by simp [meetV,hx])]
      intro _
      by_cases he : s(x,y) ∈ q.edges
      · have hy := q.snd_mem_support_of_mem_edges he
        have hlt := ih ht ⟨y, by simp [meetV,hy]⟩
        rw [eEq,Finset.insert_inter_of_mem (by simpa using he)]
        exact lt_of_le_of_lt (Finset.card_insert_le ..) (Nat.succ_lt_succ hlt)
      · rw [eEq, Finset.insert_inter_of_notMem (by simpa using he)]
        by_cases hv : (meetV p q).Nonempty
        · exact Nat.lt_succ_of_lt (ih ht hv)
        · have h0 : meetE p q = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro e he'
            simp only [meetE,Finset.mem_inter,List.mem_toFinset] at he'
            induction e using Sym2.inductionOn with
            | _ i j =>
              exact hv ⟨i,by simp [meetV,p.fst_mem_support_of_mem_edges he'.1,
                q.fst_mem_support_of_mem_edges he'.2]⟩
          change (meetE p q).card < _
          simp [h0]
    · have he : s(x,y) ∉ q.edges := fun h => xq (q.fst_mem_support_of_mem_edges h)
      rw [vEq,eEq, Finset.insert_inter_of_notMem (by simpa using xq),
        Finset.insert_inter_of_notMem (by simpa using he)]
      exact ih ht

theorem split_bound {u : V} {l : G.Walk a u} {r : G.Walk u b} {q : G.Walk c d}
    (h : (l.append r).IsPath) (hu : u ∉ q.support)
    (hl : (meetV l q).Nonempty) (hr : (meetV r q).Nonempty) :
    (meetE (l.append r) q).card + 2 ≤ (meetV (l.append r) q).card := by
  have v : meetV (l.append r) q = meetV l q ∪ meetV r q := by
    ext i
    simp only [meetV,Finset.mem_inter,Finset.mem_union,List.mem_toFinset,mem_support_append_iff]
    tauto
  have e : meetE (l.append r) q = meetE l q ∪ meetE r q := by
    ext i
    simp only [meetE,Finset.mem_inter,Finset.mem_union,List.mem_toFinset,edges_append,
      List.mem_append]
    tauto
  have hd : Disjoint (meetV l q) (meetV r q) := by
    rw [Finset.disjoint_left]
    simp only [meetV,Finset.mem_inter,List.mem_toFinset]
    intro i hi hj
    exact h.ne_of_mem_support_of_append (fun e => hu (e ▸ hi.2)) hi.1 hj.1 rfl
  rw [e,v,Finset.card_union_of_disjoint hd]
  have h1 := eCard l q h.of_append_left hl
  have h2 := eCard r q h.of_append_right hr
  have h3 := Finset.card_union_le (meetE l q) (meetE r q)
  omega


private theorem splitAvoiding {u : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : p.IsPath) (hu : u ∈ p.support) (hu' : u ∉ q.support)
    (small : (meetV p q).card ≤ (meetE p q).card + 1) :
    ∃ (a' b' : V) (l : G.Walk a' u) (r : G.Walk u b'),
      l.IsPath ∧ r.IsPath ∧ l.support ⊆ p.support ∧ r.support ⊆ p.support ∧
      (∀ y ∈ r.support, y ∉ q.support) ∧ l.length + r.length = p.length := by
  obtain ⟨l, r, hl, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hu
  have hls : l.support ⊆ (l.append r).support := fun _ h => (mem_support_append_iff _ _).mpr (.inl h)
  have hrs : r.support ⊆ (l.append r).support := fun _ h => (mem_support_append_iff _ _).mpr (.inr h)
  by_cases hit : ∃ x ∈ r.support, x ∈ q.support
  · obtain ⟨x, hx, xq⟩ := hit
    refine ⟨b,a,r.reverse,l.reverse,hr.reverse,hl.reverse,?_,?_,?_,?_⟩
    · simpa only [support_reverse,List.reverse_subset] using hrs
    · simpa only [support_reverse,List.reverse_subset] using hls
    · intro y hy yq
      have yl : y ∈ l.support := by simpa using hy
      have := split_bound hp hu' ⟨y,by simp [meetV,yl,yq]⟩ ⟨x,by simp [meetV,hx,xq]⟩
      omega
    · simp [Nat.add_comm]
  · exact ⟨a,b,l,r,hl,hr,hls,hrs,fun y hy h => hit ⟨y,hy,h⟩,(length_append ..).symm⟩
private theorem impossibleConnector {u v : V}
    {p : G.Walk a b} {q : G.Walk c d} {s : G.Walk u v}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hs : s.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ q.support) (huq : u ∉ q.support) (hvp : v ∉ p.support)
    (small : (meetV p q).card ≤ (meetE p q).card + 1)
    (sp : ∀ y ∈ s.support, y ∈ p.support → y = u)
    (sq : ∀ y ∈ s.support, y ∈ q.support → y = v) : False := by
  obtain ⟨_, _, pl, pr, hpl, hpr, plp, prp, missP, lenp⟩ := splitAvoiding hp.1 hu huq small
  obtain ⟨_, _, ql, qr, hql, hqr, qlq, qrq, missQ, lenq⟩ := splitAvoiding hq.1 hv hvp (by simpa only [meetV,meetE,Finset.inter_comm] using small)
  have bound₁ := lengthAcrossConnector hp hpl hs hqr
    (fun y hy hz => sp y hy (plp hz)) (fun y hy hz => sq y hy (qrq hz))
    (fun y hy hz => missQ y hz (plp hy))
  have bound₂ := lengthAcrossConnector hq hql hs.reverse hpr
    (fun y hy hz => sq y (by simpa using hy) (qlq hz))
    (fun y hy hz => sp y (by simpa using hy) (prp hz))
    (fun y hy hz => missP y hz (qlq hy))
  rw [length_reverse] at bound₂
  have spos : s.length ≠ 0 := fun h => hvp (eq_of_length_eq_zero h ▸ hu)
  omega

theorem components {e f : V} {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (mp : ∃ x ∈ r.support, x ∈ p.support) (mq : ∃ x ∈ r.support, x ∈ q.support)
    (hn : ¬∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support) :
    (meetE p q).card + 2 ≤ (meetV p q).card := by
  by_contra! small
  obtain ⟨u,v,s,hs,hpath,hu,hv,sp,sq⟩ :=
    existsConnector (A := {y | y ∈ p.support}) (B := {y | y ∈ q.support}) r hr.1 mp mq
  have sr : s.support ⊆ r.support := by
    rcases hs with hs | hs
    · exact hs.support_subset
    · simpa only [support_reverse, List.reverse_subset] using hs.support_subset
  exact impossibleConnector hp hq hpath hu hv
    (fun h => hn ⟨u,hu,h,sr s.start_mem_support⟩)
    (fun h => hn ⟨v,h,hv,sr s.end_mem_support⟩) (by omega) sp sq

end
end RankSeven.Separation

namespace RankSeven.Two
-- The two signs specify the orientations of the two shared segments.
-- There is a cut after each segment traversed in the same direction.
def region (t x : ℕ) :=
  (if x > 0 && !t.testBit 1 then 1 else 0) +
    (if x > 1 && !t.testBit 0 then 1 else 0)

def endAt (t i j r : ℕ) :=
  let b := r/8
  let s := if b == 0 then i else j
  let x := (r/2)%4
  let a := x - (if s < x then 1 else 0)
  let pt := fun z => 2*z + if b == 1 && t.testBit (1-z) then 1 else 0
  if r%2 == 0 then
    if x == s+1 then 4+b else if a == 0 then 6+b*2 else (pt (a-1)) ^^^ 1
  else
    if x == s then 4+b else if a == 2 then 7+b*2 else pt a

def checkPath (t i j w off : ℕ) : Bool :=
  let p := fun x => code w (off+x)
  let stop := fun x => endAt t i j (p x ^^^ 1)
  6 ≤ endAt t i j (p 0) && 6 ≤ stop 3 &&
  anyMask 3 (fun x => stop x / 2) == bits 3 &&
  (List.range 3).all (fun x => (stop x ^^^ 1) == endAt t i j (p (x+1)))

def tag (i j edge : ℕ) :=
  let s := if edge < 4 then i else j
  edge % 4 - (if s < edge % 4 then 1 else 0)

def check (t i j w : ℕ) : Bool :=
  anyMask 8 (fun x => code w x / 2) == bits 8 &&
  checkPath t i j w 0 && checkPath t i j w 4 &&
  (List.range 3).all (fun y => region t y == region t i ||
    ((List.range 4).filter (fun x => tag i j (code w x / 2) == y)).length == 1)

def choices : List ℕ := [686704486981003365373029307424292493587526862774511981373680281165846843641833220511536243687967728372748608, 686704486981948957881173160530665800086214575271047744326973226349590938304827374286115085797433142661026112, 686704486981003365373029307424292493587526862774511981373680937845007581437748089789350099330686428740006208, 686704486981948957881174033820309854987941387787416729720205046312123024174324161166045120093046862511550784]

def route (t i j : ℕ) := ((choices[t]?.getD 0) >>> (40*(3*i+j))) &&& bits 40

theorem possible {t i j : ℕ} (ht : t < 4) (hi : i < 3) (hj : j < 3)
    (h : region t i = region t j) : check t i j (route t i j) = true := by
  have e : (List.range 4).all (fun x => (List.range 3).all (fun y =>
      (List.range 3).all (fun z => region x y != region x z || check x y z (route x y z)))) =
      true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range, Bool.or_eq_true,bne_iff_ne] at e
  exact (e t ht i hi j hj).resolve_left (not_not.mpr h)

end RankSeven.Two

namespace RankSeven.Two

-- A visit records a gap number and which of the two paths contains it.
-- A choice selects one side of each region independently.
def Touch (t : ℕ) (P : ℕ → Option (ℕ × Bool)) (c : ℕ → Bool) (i : ℕ) :=
  ∃ g, P i = some (g, c (region t g))

def Clash (t : ℕ) (P : ℕ → Option (ℕ × Bool)) (x y : ℕ) :=
  ∃ i j b, P x = some (i,b) ∧ P y = some (j,!b) ∧ region t i = region t j

theorem avoiding {t : ℕ} {P : ℕ → Option (ℕ × Bool)} {A : ℕ → Prop}
    (h : ∀ x y, A x → A y → ¬Clash t P x y) :
    ∃ c : ℕ → Bool, ∀ x, A x → ¬Touch t P c x := by
  classical
  let c := fun i => decide (∃ x j, A x ∧ P x = some (j,false) ∧ region t j = i)
  refine ⟨c, ?_⟩
  rintro x hx ⟨i,hi⟩
  cases e : c (region t i) with
  | false =>
    rw [e] at hi
    have q : c (region t i) = true := decide_eq_true ⟨x,i,hx,hi,rfl⟩
    exact Bool.noConfusion (e.symm.trans q)
  | true =>
    rw [e] at hi
    obtain ⟨y,j,hy,hj,he⟩ := of_decide_eq_true e
    exact h y x hy hx ⟨j,i,false,hj,hi,he⟩

theorem minimal {t n : ℕ} {P : ℕ → Option (ℕ × Bool)}
    (ht : t < 4)
    (small : ∀ x i b, P x = some (i,b) → i < 3)
    (forced : ∀ c : ℕ → Bool, ∃ x ≤ n, Touch t P c x) :
    ∃ x y i j b c, x < y ∧ y ≤ n ∧ P x = some (i,b) ∧ P y = some (j,!b) ∧
      region t i = region t j ∧
      (∀ z, x < z → z < y → ¬Touch t P c z) ∧
      (∀ z k d, x < z → z < y → P z = some (k,d) → region t k ≠ region t i) ∧
      check t i j (route t i j) = true := by
  classical
  have diff {x y} (h : Clash t P x y) : x ≠ y := by
    rintro rfl
    obtain ⟨i,j,b,h1,h2,_⟩ := h
    have := congrArg Prod.snd (Option.some.inj (h1.symm.trans h2))
    cases b <;> contradiction
  have rev {x y} (h : Clash t P x y) : Clash t P y x := by
    obtain ⟨i,j,b,h1,h2,e⟩ := h
    exact ⟨j,i,!b,h2,by simpa using h1,e.symm⟩
  have ex : ∃ m, ∃ x y, x < y ∧ y ≤ n ∧ Clash t P x y ∧ y - x = m := by
    by_contra hn
    have h0 : ∀ x y, x ≤ n → y ≤ n → ¬Clash t P x y := by
      intro x y hx hy h
      rcases lt_or_gt_of_ne (diff h) with e|e
      · exact hn ⟨_,x,y,e,hy,h,rfl⟩
      · exact hn ⟨_,y,x,e,hx,rev h,rfl⟩
    obtain ⟨c,hc⟩ := avoiding h0
    obtain ⟨x,hx,h⟩ := forced c
    exact hc x hx h
  obtain ⟨x,y,hxy,hy,hc,he⟩ := Nat.find_spec ex
  have sep {u v} (_hu : x ≤ u) (hv : v ≤ y) (lt : v-u < y-x)
      (huv : u < v) : ¬Clash t P u v :=
    fun h => Nat.find_min ex (show v-u < Nat.find ex by omega) ⟨u,v,huv,by omega,h,rfl⟩
  have inside : ∀ u v, (x < u ∧ u < y) → (x < v ∧ v < y) → ¬Clash t P u v := by
    intro u v hu hv h
    rcases lt_or_gt_of_ne (diff h) with e|e
    · exact sep (by omega) (by omega) (by omega) e h
    · exact sep (by omega) (by omega) (by omega) e (rev h)
  obtain ⟨c,havoid⟩ := avoiding inside
  obtain ⟨i,j,b,h1,h2,hij⟩ := hc
  refine ⟨x,y,i,j,b,c,hxy,hy,h1,h2,hij,fun z p q => havoid z ⟨p,q⟩,
    ?_,possible ht (small _ _ _ h1) (small _ _ _ h2) hij⟩
  intro z k d hxz hzy hz hki
  by_cases e : d = b
  · subst d
    exact sep (by omega) (by omega) (by omega) hzy ⟨k,j,b,hz,h2,hki.trans hij⟩
  · have hdb : d = !b := by revert e; cases d <;> cases b <;> decide
    subst d
    exact sep (by omega) (by omega) (by omega) hxz ⟨i,k,b,h1,hz,hki.symm⟩

end RankSeven.Two


namespace RankSeven
open Classical
-- Gallai intersection lemma adapted from the R3 reduction (based on DevinWatson’s R1).
private lemma append_isPath_of_disjoint_tail {V : Type} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hp : p.IsPath) (q : G.Walk b c) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq heq
  subst heq
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxb : x = b := hinter x hxp hxq_mem
  subst hxb
  have hnd := hq.support_nodup
  have hq_sup : q.support = x :: q.support.tail := by cases q <;> rfl
  rw [hq_sup, List.nodup_cons] at hnd
  exact hnd.1 hxq

lemma two_longest_paths_inter {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {a₁ b₁ a₂ b₂ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (hp₁ : IsLongestPath p₁) (hp₂ : IsLongestPath p₂) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support := by
  by_contra hdisj
  have hdisj' : ∀ x, x ∈ p₁.support → x ∉ p₂.support := fun x hx1 hx2 => hdisj ⟨x, hx1, hx2⟩
  have hex_k : ∃ k : ℕ, ∃ u ∈ p₁.support, ∃ v ∈ p₂.support,
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = k := by
    obtain ⟨q₀⟩ := hconn a₁ a₂
    exact ⟨(q₀.toPath : G.Walk a₁ a₂).length, a₁, p₁.start_mem_support, a₂, p₂.start_mem_support,
      q₀.toPath, q₀.toPath.2, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨u, hu, v, hv, q, hq_path, hq_len⟩ := Nat.find_spec hex_k
  have hq_min1 : ∀ x ∈ q.support, x ∈ p₁.support → x = u := by
    intro x hxq hxp1
    by_contra hxu
    let q' := q.dropUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : (q.takeUntil x hxq).length + q'.length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.takeUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.takeUntil x hxq).length = 0 := by omega
        exact hxu (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      omega
    exact Nat.find_min hex_k hq'_lt ⟨x, hxp1, v, hv, q', hq_path.dropUntil hxq, rfl⟩
  have hq_min2 : ∀ x ∈ q.support, x ∈ p₂.support → x = v := by
    intro x hxq hxp2
    by_contra hxv
    let q' := q.takeUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : q'.length + (q.dropUntil x hxq).length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.dropUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.dropUntil x hxq).length = 0 := by omega
        exact hxv (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      omega
    exact Nat.find_min hex_k hq'_lt ⟨u, hu, x, hxp2, q', hq_path.takeUntil hxq, rfl⟩
  have huv_ne : u ≠ v := fun heq => hdisj' u hu (heq ▸ hv)
  have hq_pos : 1 ≤ q.length := by
    by_contra h0
    have hlen0 : q.length = 0 := by omega
    exact huv_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
  have hsum1 : (p₁.takeUntil u hu).length + (p₁.dropUntil u hu).length = p₁.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₁ hu]
  have hsum2 : (p₂.takeUntil v hv).length + (p₂.dropUntil v hv).length = p₂.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₂ hv]
  obtain ⟨a₁', p₁', hp₁'_path, hp₁'_sub, hp₁'_len⟩ :
      ∃ (a₁' : V) (p₁' : G.Walk a₁' u),
        p₁'.IsPath ∧ p₁'.support ⊆ p₁.support ∧ p₁.length ≤ 2 * p₁'.length := by
    by_cases hle : (p₁.dropUntil u hu).length ≤ (p₁.takeUntil u hu).length
    · exact ⟨a₁, p₁.takeUntil u hu, hp₁.1.takeUntil hu,
        SimpleGraph.Walk.support_takeUntil_subset_support p₁ hu, by omega⟩
    · exact ⟨b₁, (p₁.dropUntil u hu).reverse, (hp₁.1.dropUntil hu).reverse,
        fun x hx => SimpleGraph.Walk.support_dropUntil_subset_support p₁ hu
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
  obtain ⟨b₂', p₂', hp₂'_path, hp₂'_sub, hp₂'_len⟩ :
      ∃ (b₂' : V) (p₂' : G.Walk v b₂'),
        p₂'.IsPath ∧ p₂'.support ⊆ p₂.support ∧ p₂.length ≤ 2 * p₂'.length := by
    by_cases hle : (p₂.dropUntil v hv).length ≤ (p₂.takeUntil v hv).length
    · exact ⟨a₂, (p₂.takeUntil v hv).reverse, (hp₂.1.takeUntil hv).reverse,
        fun x hx => SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
    · exact ⟨b₂, p₂.dropUntil v hv, hp₂.1.dropUntil hv,
        SimpleGraph.Walk.support_dropUntil_subset_support p₂ hv, by omega⟩
  have h1q : (p₁'.append q).IsPath :=
    append_isPath_of_disjoint_tail p₁' hp₁'_path q hq_path
      (fun x hxp hxq => hq_min1 x hxq (hp₁'_sub hxp))
  have h1q2 : ((p₁'.append q).append p₂').IsPath := by
    apply append_isPath_of_disjoint_tail (p₁'.append q) h1q p₂' hp₂'_path
    intro x hx1q hxp2
    have hxp2' : x ∈ p₂.support := hp₂'_sub hxp2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1q with hxp1 | hxq
    · exact absurd hxp2' (hdisj' x (hp₁'_sub hxp1))
    · exact hq_min2 x hxq hxp2'
  have hle1 : ((p₁'.append q).append p₂').length ≤ p₁.length := hp₁.2 _ _ _ h1q2
  have hlen_eq : p₁.length = p₂.length :=
    le_antisymm (hp₂.2 _ _ _ hp₁.1) (hp₁.2 _ _ _ hp₂.1)
  simp only [SimpleGraph.Walk.length_append] at hle1
  omega

end RankSeven

namespace RankSeven
open SimpleGraph Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {a b c d e f : V}

noncomputable def width (p : G.Walk a b) (q : G.Walk c d) :=
  (meetV p q).card - (meetE p q).card

theorem alternatives (hg : G.Connected)
    (hr : G.edgeSet.ncard + 1 ≤ Fintype.card V + 7)
    {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hs : IsLongestPath r)
    (hn : ¬∃ v ∈ p.support, v ∈ q.support ∧ v ∈ r.support) :
    (width p q = 2 ∨ width q r = 2 ∨ width r p = 2) ∨
    (width p q = 3 ∧ width q r = 3 ∧ width r p = 3) := by
  have hpr := two_longest_paths_inter G hg p r hp hs
  have hrp := two_longest_paths_inter G hg r p hs hp
  have hpq := two_longest_paths_inter G hg p q hp hq
  have hqp := two_longest_paths_inter G hg q p hq hp
  have hqr := two_longest_paths_inter G hg q r hq hs
  have hrq := two_longest_paths_inter G hg r q hs hq
  have h₁ := components hp hq hs hrp hrq hn
  have h₂ := components hq hs hp hpq hpr (by
    rintro ⟨v, h₁, h₂, h₃⟩
    exact hn ⟨v,h₃,h₁,h₂⟩)
  have h₃ := components hs hp hq hqr hqp (by
    rintro ⟨v, h₁, h₂, h₃⟩
    exact hn ⟨v,h₂,h₃,h₁⟩)
  have big := bound hg hr p q r hp.1 hq.1 hs.1 (fun v h₁ h₂ h₃ => hn ⟨v,h₁,h₂,h₃⟩)
  unfold width meetE meetV
  unfold meetE meetV at h₁ h₂ h₃
  omega
end RankSeven

open SimpleGraph
namespace RankSeven.Routes
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {g : Scene}

-- Each stop has a location in the original graph. Consecutive stops
-- can represent one vertex if the shared segment has length zero.
def Used (g : Scene) (i j : ℕ) : Prop := i < 24 ∧ j < 24 ∧ edge i j ∈ edges g

theorem simple_small {l : Path} (h : simple l = true) : ∀ x ∈ l, x < 24 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [simple] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h.1.1.1
    · exact ih h.2 x m

theorem used_iff {g : Scene} {i j : ℕ} (hi : i < 24) (hj : j < 24) :
    Used g i j ↔ edge i j ∈ edges g := by simp [Used, hi, hj]

theorem edge_inj {i j a b : ℕ} (hi : i < 24) (hj : j < 24)
    (ha : a < 24) (hb : b < 24) (h : edge i j = edge a b) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  unfold edge at h
  omega

structure Diagram (G : SimpleGraph V) (g : Scene) where
  pt : ℕ → V
  piece : ∀ i j, G.Walk (pt i) (pt j)
  weight : ℕ → ℕ
  positiveWeight : ∀ e, positive e = true → 0 < weight e
  size : ∀ {i j}, Used g i j → (piece i j).length = weight (edge i j)
  tidy : ∀ {i j}, Used g i j → (piece i j).IsPath
  separated : ∀ {i j a b}, Used g i j → Used g a b →
    i ≠ j → i ≠ a → i ≠ b → j ≠ b →
    (a ≠ j → group a ≠ group i) → group b ≠ group i →
    ∀ x ∈ (piece i j).support, x ∈ (piece a b).support → x = pt j

namespace Diagram

variable (D : Diagram G g)

abbrev stop : ℕ → List ℕ → ℕ
  | i, [] => i
  | _, j :: l => stop j l

def follow : (i : ℕ) → (l : List ℕ) → G.Walk (D.pt i) (D.pt (stop i l))
  | _, [] => .nil
  | i, j :: l => (D.piece i j).append (follow j l)

theorem cost_follow (i : ℕ) (l : List ℕ) (h : valid g (i :: l) = true) :
    (D.follow i l).length = cost D.weight (i :: l) := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    have hh : edge i j ∈ edges g ∧ valid g (j :: l) = true := by
      simp only [valid,routeEdges,List.tail_cons,List.zip_cons_cons,List.map_cons,List.all_cons,
        Bool.and_eq_true,List.contains_iff_mem] at h ⊢
      rw [simple] at h
      exact ⟨h.2.1, (Bool.and_eq_true_iff.mp h.1).2, h.2.2⟩
    have small := simple_small (l := i :: j :: l) (Bool.and_eq_true_iff.mp h).1
    have use : Used g i j := ⟨small i (by simp),small j (by simp),hh.1⟩
    change ((D.piece i j).append (D.follow j l)).length = _
    rw [Walk.length_append, D.size use, ih j hh.2]
    simp [cost,routeEdges]

theorem along (i : ℕ) (l : List ℕ) {x : V} (hx : x ∈ (D.follow i l).support) :
    x = D.pt i ∨ ∃ a b, (a,b) ∈ (i :: l).zip l ∧ x ∈ (D.piece a b).support := by
  induction l generalizing i with
  | nil => left; change x ∈ [D.pt i] at hx; simpa using hx
  | cons j l ih =>
    have hx' : x ∈ (D.piece i j).support ∨ x ∈ (D.follow j l).support := by
      exact (Walk.mem_support_append_iff (D.piece i j) (D.follow j l)).mp hx
    right
    rw [List.zip_cons_cons]
    rcases hx' with h|h
    · exact ⟨i,j,List.mem_cons_self ..,h⟩
    rcases ih j h with rfl|⟨a,b,h1,h2⟩
    · exact ⟨i,j,List.mem_cons_self ..,(D.piece i j).end_mem_support⟩
    · exact ⟨a,b,List.mem_cons_of_mem _ h1,h2⟩

theorem clean (i : ℕ) (l : List ℕ) (h : valid g (i :: l) = true) : (D.follow i l).IsPath := by
  induction l generalizing i with
  | nil => exact Walk.IsPath.nil
  | cons j l ih =>
    have hs := (Bool.and_eq_true_iff.mp h).1
    rw [simple] at hs
    simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne,List.tail_cons] at hs
    have ht := (Bool.and_eq_true_iff.mp h).2
    simp only [routeEdges,List.tail_cons,List.zip_cons_cons,List.map_cons,List.all_cons,
      Bool.and_eq_true,List.contains_iff_mem] at ht
    have hh : valid g (j :: l) = true := by
      simp only [valid,routeEdges,List.tail_cons,Bool.and_eq_true]
      exact ⟨hs.2,ht.2⟩
    have small := simple_small (l := i :: j :: l) (Bool.and_eq_true_iff.mp h).1
    have use : Used g i j := ⟨small i (by simp),small j (by simp),ht.1⟩
    have meet : ∀ x ∈ (D.piece i j).support, x ∈ (D.follow j l).support → x = D.pt j := by
      intro x hx hy
      rcases D.along j l hy with hpt|⟨a,b,hab,ha⟩
      · exact hpt
      have he : edge a b ∈ edges g := by
        have h1 := List.all_eq_true.mp ht.2 (edge a b) (List.mem_map.mpr ⟨(a,b),hab,rfl⟩)
        simpa using h1
      have ma : a ∈ j::l := List.of_mem_zip hab |>.1
      have mb : b ∈ l := List.of_mem_zip hab |>.2
      have hj := hs.2
      rw [simple] at hj
      have ne : j ≠ b := by
        simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at hj
        exact (hj.1.1.2 b mb).symm
      have hab' : Used g a b :=
        ⟨small a (List.mem_cons_of_mem _ ma),
         small b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mb)),he⟩
      refine D.separated use hab' (hs.1.1.2 j (List.mem_cons_self ..)).symm
        (hs.1.1.2 _ ma).symm (hs.1.1.2 b (List.mem_cons_of_mem _ mb)).symm ne
        ?_ (hs.1.2 b mb) x hx ha
      intro hne
      exact hs.1.2 _ ((List.mem_cons.mp ma).resolve_left hne)
    have hp : ((D.piece i j).append (D.follow j l)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
      have right := (ih j hh).support_nodup
      refine ⟨(D.tidy use).support_nodup, right.tail, ?_⟩
      intro x hx hy
      have hpt := meet x hx (List.mem_of_mem_tail hy)
      subst x
      exact (List.nodup_cons.mp ((D.follow j l).cons_tail_support ▸ right)).1 hy
    exact hp
theorem maximal {a b : V} {p : G.Walk a b} (hp : IsLongestPath p) (s : Path)
    (h : valid g s = true) : cost D.weight s ≤ p.length := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons i l =>
    rw [← D.cost_follow i l h]
    exact hp.2 _ _ _ (D.clean i l h)

end Diagram
end RankSeven.Routes


namespace RankSeven
open SimpleGraph Routes Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}

-- This lemma supplies the length inequalities for every route in the last four cases.
theorem diagramContradiction {A B C t u v : ℕ}
    (hAB : A ≤ B) (hAC : A ≤ C) (hB : B < 9) (hC : C < 9)
    (ht : t < 48) (hu : u < 48) (hv : v < 48)
    (hx : Stable A B C t u v) (hy : Stable B C A u v t) (hz : Stable C A B v t u)
    {p : G.Walk a b} (hp : IsLongestPath p)
    (D : Diagram G (scene A B C t u v))
    (same : ∀ path ∈ scene A B C t u v, cost D.weight path = p.length) : False :=
  noLayout hAB hAC hB hC ht hu hv hx hy hz
    ⟨D.weight,p.length,D.positiveWeight,same,D.maximal hp⟩

-- Geometric data needed when one pair has two common segments.
end RankSeven

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

def edgeAt (p : G.Walk a b) (i : ℕ) := s(p.getVert i,p.getVert (i+1))

theorem mem_edge {u : Sym2 V} : u ∈ p.edges ↔ ∃ i < p.length, edgeAt p i = u := by
  induction p with
  | nil => simp
  | @cons x y z h t ih =>
    rw [edges_cons,List.mem_cons,ih,length_cons]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0, by omega, by simp [edgeAt]⟩
      · exact ⟨i+1,by omega,rfl⟩
    · rintro ⟨_|i,hi,rfl⟩
      · exact .inl (by simp [edgeAt])
      · exact .inr ⟨i,by omega,rfl⟩

theorem at_inj (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (he : p.getVert i = p.getVert j) : i = j := hp.getVert_injOn hi hj he

theorem edge_inj (hp : p.IsPath) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (he : edgeAt p i = edgeAt p j) : i = j := by
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,k⟩
  · exact at_inj hp hi.le hj.le h
  · have := at_inj hp hi.le hj h
    have := at_inj hp hi hj.le k
    omega

def Link (p : G.Walk a b) (q : G.Walk c d) (i : ℕ) := i < p.length ∧ edgeAt p i ∈ q.edges

noncomputable def hits (p : G.Walk a b) (q : G.Walk c d) :=
  (Finset.range (p.length+1)).filter fun i => p.getVert i ∈ q.support

noncomputable def ends (p : G.Walk a b) (q : G.Walk c d) :=
  (hits p q).filter fun i => ¬ Link p q i

theorem hit_iff {i : ℕ} : i ∈ hits p q ↔ i ≤ p.length ∧ p.getVert i ∈ q.support := by
  simp only [hits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem Link.here {i : ℕ} (h : Link p q i) : i ∈ hits p q :=
  hit_iff.mpr ⟨h.1.le, q.fst_mem_support_of_mem_edges h.2⟩

theorem Link.next {i : ℕ} (h : Link p q i) : i+1 ∈ hits p q :=
  hit_iff.mpr ⟨h.1, q.snd_mem_support_of_mem_edges h.2⟩

theorem hit_card (hp : p.IsPath) : (hits p q).card = (meetV p q).card := by
  refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
  · intro i hi
    simp only [meetV,Finset.mem_inter,List.mem_toFinset]
    exact ⟨p.getVert_mem_support i,(hit_iff.mp hi).2⟩
  · intro i hi j hj he
    exact at_inj hp (hit_iff.mp hi).1 (hit_iff.mp hj).1 he
  · intro x hx
    simp only [meetV,Finset.mem_inter,List.mem_toFinset] at hx
    obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hx.1
    exact ⟨i,hit_iff.mpr ⟨hi,hx.2⟩,rfl⟩

theorem link_card (hp : p.IsPath) :
    ((hits p q).filter (Link p q)).card = (meetE p q).card := by
  refine Finset.card_bij (fun i _ => edgeAt p i) ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [meetE,Finset.mem_inter,List.mem_toFinset]
    exact ⟨mem_edge.mpr ⟨i,h.1,rfl⟩,h.2⟩
  · intro i hi j hj he
    exact edge_inj hp (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 he
  · intro x hx
    simp only [meetE,Finset.mem_inter,List.mem_toFinset] at hx
    obtain ⟨i,hi,rfl⟩ := mem_edge.mp hx.1
    have h : Link p q i := ⟨hi,hx.2⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨h.here,h⟩,rfl⟩

theorem ends_card (hp : p.IsPath) : (ends p q).card = width p q := by
  have h := (hits p q).card_filter_add_card_filter_not (Link p q)
  rw [hit_card hp,link_card hp] at h
  unfold ends width
  omega

def slice (p : G.Walk a b) {i j : ℕ} (h : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.take j).drop i).copy (by rw [take_getVert,inf_eq_right.mpr h]) rfl

theorem slice_length {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.length) :
    (slice p h).length = j-i := by
  rw [slice,length_copy,drop_length,take_length,inf_eq_left.mpr hj]

theorem slice_simple (hp : p.IsPath) {i j : ℕ} (h : i ≤ j) : (slice p h).IsPath :=
  (isPath_copy _ _ _).mpr ((hp.take j).drop i)

theorem slice_get {i j : ℕ} (h : i ≤ j) {k : ℕ} (hk : k ≤ j-i) :
    (slice p h).getVert k = p.getVert (i+k) := by
  rw [slice,getVert_copy,drop_getVert,take_getVert,inf_eq_right.mpr (by omega : i+k ≤ j)]

theorem slice_mem {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.length) {x : V} :
    x ∈ (slice p h).support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  rw [mem_support_iff_exists_getVert,slice_length h hj]
  constructor
  · rintro ⟨k,hx,hk⟩
    exact ⟨i+k,by omega,by omega,(slice_get h hk).symm.trans hx⟩
  · rintro ⟨k,hi',hj',rfl⟩
    refine ⟨k-i,?_,by omega⟩
    rw [slice_get h (by omega),Nat.add_sub_of_le hi']

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

structure Block (p : G.Walk a b) (q : G.Walk c d) where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
  first : ∀ i, i+1 = lo → ¬ Link p q i
  last : hi ∈ ends p q
  run : ∀ i, lo ≤ i → i < hi → Link p q i

namespace Block

variable (B : Block p q)

theorem hi_hit : B.hi ∈ hits p q := (Finset.mem_filter.mp B.last).1
theorem bound : B.hi ≤ p.length := (hit_iff.mp B.hi_hit).1
theorem stop : ¬ Link p q B.hi := (Finset.mem_filter.mp B.last).2
theorem inside {i : ℕ} (h : B.lo ≤ i) (k : i ≤ B.hi) : i ∈ hits p q := by
  rcases k.eq_or_lt with rfl | hlt
  · exact B.hi_hit
  · exact (B.run i h hlt).here

theorem expand {i j : ℕ} (h : B.lo ≤ i) (k : i ≤ B.hi)
    (step : (j = i+1 ∧ Link p q i) ∨ (i = j+1 ∧ Link p q j)) :
    B.lo ≤ j ∧ j ≤ B.hi := by
  rcases step with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · have : i ≠ B.hi := by rintro rfl; exact B.stop hs
    omega
  · have : j+1 ≠ B.lo := fun he => B.first _ he hs
    omega

theorem ordered (C : Block p q) (h : B.hi < C.hi) : B.hi < C.lo := by
  by_contra! hh
  exact B.stop (C.run _ hh h)

theorem eq_hi (C : Block p q) (h : B.hi = C.hi) : B = C := by
  have hl : B.lo = C.lo := by
    have h1 := B.le
    have h2 := C.le
    rcases lt_trichotomy B.lo C.lo with hlt|he|hlt
    · exact (C.first (C.lo-1) (by omega) (B.run _ (by omega) (by omega))).elim
    · exact he
    · exact (B.first (B.lo-1) (by omega) (C.run _ (by omega) (by omega))).elim
  cases B
  cases C
  simp only at h hl
  subst_vars
  rfl

theorem unique (C : Block p q) {i : ℕ} (h : B.lo ≤ i) (k : i ≤ B.hi)
    (u : C.lo ≤ i) (v : i ≤ C.hi) : B = C := by
  rcases lt_trichotomy B.hi C.hi with ht|he|ht
  · have := B.ordered C ht
    omega
  · exact B.eq_hi C he
  · have := C.ordered B ht
    omega

theorem cover {i : ℕ} (h : i ∈ hits p q) :
    ∃ B : Block p q, B.lo ≤ i ∧ i ≤ B.hi := by
  let L := (Finset.range (i+1)).filter fun j => ∀ k, j ≤ k → k < i → Link p q k
  have hL : L.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),fun k h1 h2 => by omega⟩⟩
  let R := (Finset.range (p.length+1)).filter fun j =>
    i ≤ j ∧ j ∈ hits p q ∧ ∀ k, i ≤ k → k < j → Link p q k
  have hi := (hit_iff.mp h).1
  have hR : R.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),le_rfl,h,fun k h1 h2 => by omega⟩⟩
  let l := L.min' hL
  let r := R.max' hR
  have hl : l ∈ L := Finset.min'_mem L hL
  have hr : r ∈ R := Finset.max'_mem R hR
  obtain ⟨hl',lu⟩ := Finset.mem_filter.mp hl
  obtain ⟨_,ir,rv,ru⟩ := Finset.mem_filter.mp hr
  have li := Finset.mem_range.mp hl'
  have first : ∀ j, j+1 = l → ¬ Link p q j := by
    intro j hj hs
    have hjL : j ∈ L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      intro k h1 h2
      rcases h1.eq_or_lt with rfl|h3
      · exact hs
      · exact lu _ (by omega) h2
    have : l ≤ j := Finset.min'_le L j hjL
    omega
  have last : r ∈ ends p q := by
    refine Finset.mem_filter.mpr ⟨rv,?_⟩
    intro hs
    have hrR : r+1 ∈ R := by
      have := hs.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hs.next,?_⟩
      intro k h1 h2
      by_cases he : k = r
      · exact he.symm ▸ hs
      · exact ru _ h1 (by omega)
    have : r+1 ≤ r := Finset.le_max' R (r+1) hrR
    omega
  have run : ∀ k, l ≤ k → k < r → Link p q k := by
    intro k h1 h2
    rcases lt_or_ge k i with h3|h3
    · exact lu k h1 h3
    · exact ru k h3 h2
  exact ⟨⟨l,r,by omega,first,last,run⟩,Nat.le_of_lt_succ li,ir⟩

noncomputable def equivEnds : Block p q ≃ ↥(ends p q) :=
  Equiv.ofBijective (fun B => ⟨B.hi,B.last⟩) <| by
    constructor
    · exact fun B C h => B.eq_hi C (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨B,h,k⟩ := cover (Finset.mem_filter.mp hi).1
      have he : i = B.hi := k.eq_or_lt.resolve_right fun hlt =>
        (Finset.mem_filter.mp hi).2 (B.run _ h hlt)
      exact ⟨B,Subtype.ext he.symm⟩

theorem card (hp : p.IsPath) : Nat.card (Block p q) = width p q := by
  rw [Nat.card_congr equivEnds,Nat.card_eq_fintype_card,Fintype.card_coe,ends_card hp]

def path : G.Walk (p.getVert B.lo) (p.getVert B.hi) := slice p B.le

theorem path_simple (hp : p.IsPath) : B.path.IsPath := slice_simple hp B.le

theorem path_length : B.path.length = B.hi-B.lo := slice_length B.le B.bound

theorem path_mem {x : V} :
    x ∈ B.path.support ↔ ∃ k, B.lo ≤ k ∧ k ≤ B.hi ∧ p.getVert k = x :=
  slice_mem B.le B.bound

theorem path_le {x : V} (hx : x ∈ B.path.support) : x ∈ p.support ∧ x ∈ q.support := by
  obtain ⟨k,hl,hr,rfl⟩ := B.path_mem.mp hx
  exact ⟨p.getVert_mem_support k,(hit_iff.mp (B.inside hl hr)).2⟩

theorem hasBlock {x : V} (hx : x ∈ p.support) (hy : x ∈ q.support) :
    ∃ B : Block p q, x ∈ B.path.support := by
  obtain ⟨k,rfl,hk⟩ := mem_support_iff_exists_getVert.mp hx
  obtain ⟨B,h1,h2⟩ := cover (hit_iff.mpr ⟨hk,hy⟩)
  exact ⟨B,B.path_mem.mpr ⟨k,h1,h2,rfl⟩⟩

theorem exclusive (hp : p.IsPath) (C : Block p q) {x : V} (h : x ∈ B.path.support)
    (h' : x ∈ C.path.support) : B = C := by
  obtain ⟨i,h1,h2,rfl⟩ := B.path_mem.mp h
  obtain ⟨j,h3,h4,he⟩ := C.path_mem.mp h'
  have := at_inj hp (h4.trans C.bound) (h2.trans B.bound) he
  subst j
  exact B.unique C h1 h2 h3 h4

end Block
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

namespace Block
variable (B : Block p q)

theorem internal {i : ℕ} (hi : i < B.path.length) :
    edgeAt B.path i ∈ p.edges ∧ edgeAt B.path i ∈ q.edges := by
  rw [B.path_length] at hi
  have lk := B.run (B.lo+i) (by omega) (by omega)
  have h : edgeAt B.path i = edgeAt p (B.lo+i) := by
    unfold edgeAt path
    rw [slice_get B.le (by omega),slice_get B.le (by omega),← Nat.add_assoc]
  rw [h]
  exact ⟨mem_edge.mpr ⟨_,lk.1,rfl⟩,lk.2⟩

theorem closed (hp : p.IsPath) {x y : V} (hx : x ∈ B.path.support)
    (ep : s(x,y) ∈ p.edges) (eq : s(x,y) ∈ q.edges) : y ∈ B.path.support := by
  obtain ⟨i,li,ri,ex⟩ := B.path_mem.mp hx
  obtain ⟨j,hj,hej⟩ := mem_edge.mp ep
  have hj' : Link p q j := ⟨hj,hej.symm ▸ eq⟩
  rcases Sym2.eq_iff.mp hej with ⟨h,k⟩|⟨h,k⟩
  · have ij := at_inj hp (ri.trans B.bound) hj.le (ex.trans h.symm)
    subst i
    have hh := B.expand li ri (.inl ⟨rfl,hj'⟩)
    exact B.path_mem.mpr ⟨_,hh.1,hh.2,k⟩
  · have ij := at_inj hp (ri.trans B.bound) hj (ex.trans k.symm)
    subst i
    have hh := B.expand li ri (.inr ⟨rfl,hj'⟩)
    exact B.path_mem.mpr ⟨_,hh.1,hh.2,h⟩

theorem propagate (C : Block q p) (hq : q.IsPath) {x : V}
    (hx : x ∈ B.path.support) (hx' : x ∈ C.path.support) :
    B.path.support ⊆ C.path.support := by
  have eqv : ∀ j ≤ B.path.length, B.path.getVert j ∈ C.path.support ↔
      B.path.getVert 0 ∈ C.path.support := by
    intro j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      obtain ⟨hp',hq'⟩ := B.internal hi
      rw [← ih (by omega)]
      constructor
      · intro h
        apply C.closed hq h
        · rw [Sym2.eq_swap]
          exact hq'
        · rw [Sym2.eq_swap]
          exact hp'
      · exact fun h => C.closed hq h hq' hp'
  obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hx
  intro y hy
  obtain ⟨j,rfl,hj⟩ := mem_support_iff_exists_getVert.mp hy
  exact (eqv j hj).mpr ((eqv i hi).mp hx')

theorem partner (hp : p.IsPath) (hq : q.IsPath) :
    ∃! C : Block q p, ∀ x, x ∈ B.path.support ↔ x ∈ C.path.support := by
  have hx := B.path.start_mem_support
  obtain ⟨a1,a2⟩ := B.path_le hx
  obtain ⟨C,hc⟩ := hasBlock a2 a1
  refine ⟨C,fun x => ⟨fun h => B.propagate C hq hx hc h,
    fun h => C.propagate B hp hc hx h⟩,?_⟩
  exact fun D hd => D.exclusive hq C ((hd _).mp hx) hc

noncomputable def mate (hp : p.IsPath) (hq : q.IsPath) : Block q p :=
  (B.partner hp hq).exists.choose

theorem mate_mem (hp : p.IsPath) (hq : q.IsPath) (x : V) :
    x ∈ B.path.support ↔ x ∈ (B.mate hp hq).path.support :=
  (B.partner hp hq).exists.choose_spec x

theorem mate_mate (hp : p.IsPath) (hq : q.IsPath) :
    (B.mate hp hq).mate hq hp = B :=
  ((B.mate hp hq).partner hq hp).unique
    ((B.mate hp hq).mate_mem hq hp) (fun x => (B.mate_mem hp hq x).symm)

noncomputable def exchange (hp : p.IsPath) (hq : q.IsPath) : Block p q ≃ Block q p where
  toFun B := B.mate hp hq
  invFun C := C.mate hq hp
  left_inv B := B.mate_mate hp hq
  right_inv C := C.mate_mate hq hp

theorem mate_length (hp : p.IsPath) (hq : q.IsPath) :
    B.path.length = (B.mate hp hq).path.length := by
  have he : B.path.support.toFinset = (B.mate hp hq).path.support.toFinset := by
    ext x
    simpa only [List.mem_toFinset] using B.mate_mem hp hq x
  have h := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup (B.path_simple hp).support_nodup,
    List.toFinset_card_of_nodup ((B.mate hp hq).path_simple hq).support_nodup,
    length_support,length_support] at h
  omega
end Block

theorem linear_order (f : ℕ → ℕ) (n : ℕ)
    (inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (step : ∀ i < n, f (i+1) = f i+1 ∨ f i = f (i+1)+1) :
    (∀ k ≤ n, f k = f 0+k) ∨ (∀ k ≤ n, f k+k = f 0) := by
  by_cases h : n = 0
  · subst n
    left
    simp
  rcases step 0 (by omega) with h1|h1
  · left
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have aux : ∀ i < n, f (i+1) = f i+1 := by
        intro i
        induction i with
        | zero => exact fun _ => h1
        | succ i ih' =>
          intro hlt
          have := ih' (by omega)
          rcases step (i+1) hlt with ht|ht
          · exact ht
          · have := inj i (by omega) (i+1+1) hlt (by omega)
            omega
      have := aux k hk
      have := ih (by omega)
      omega
  · right
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have aux : ∀ i < n, f i = f (i+1)+1 := by
        intro i
        induction i with
        | zero => exact fun _ => h1
        | succ i ih' =>
          intro hlt
          have := ih' (by omega)
          rcases step (i+1) hlt with ht|ht
          · have := inj i (by omega) (i+1+1) hlt (by omega)
            omega
          · exact ht
      have := aux k hk
      have := ih (by omega)
      omega

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

namespace Block
variable (B : Block p q)

theorem oriented (hp : p.IsPath) (hq : q.IsPath) :
    let C := B.mate hp hq
    (∀ i ≤ B.path.length, B.path.getVert i = C.path.getVert i) ∨
    (∀ i ≤ B.path.length, B.path.getVert i = C.path.reverse.getVert i) := by
  let C := B.mate hp hq
  have place : ∀ i : ℕ, ∃ j, C.lo ≤ j ∧ j ≤ C.hi ∧ q.getVert j = B.path.getVert i :=
    fun i => C.path_mem.mp ((B.mate_mem hp hq _).mp (B.path.getVert_mem_support i))
  choose f hf using place
  have fb : ∀ i, f i ≤ q.length := fun i => (hf i).2.1.trans C.bound
  have inj : ∀ i ≤ B.path.length, ∀ j ≤ B.path.length, f i = f j → i = j := by
    intro i hi j hj he
    apply at_inj (B.path_simple hp) hi hj
    rw [← (hf i).2.2,← (hf j).2.2,he]
  have step : ∀ i < B.path.length, f (i+1) = f i+1 ∨ f i = f (i+1)+1 := by
    intro i hi
    obtain ⟨j,hj,he⟩ := mem_edge.mp (B.internal hi).2
    rcases Sym2.eq_iff.mp he with ⟨h,k⟩|⟨h,k⟩
    · have h0 := at_inj hq hj.le (fb i) (h.trans (hf i).2.2.symm)
      have h1 := at_inj hq hj (fb (i+1)) (k.trans (hf (i+1)).2.2.symm)
      omega
    · have h0 := at_inj hq hj.le (fb (i+1)) (h.trans (hf (i+1)).2.2.symm)
      have h1 := at_inj hq hj (fb i) (k.trans (hf i).2.2.symm)
      omega
  have len : B.path.length = C.hi-C.lo := (B.mate_length hp hq).trans C.path_length
  have hl : B.path.length = C.path.length := B.mate_length hp hq
  have H := C.le
  obtain ⟨l₀,u₀,_⟩ := hf 0
  obtain ⟨l₁,u₁,_⟩ := hf B.path.length
  rcases linear_order f _ inj step with inc|dec
  · left
    intro i hi
    have := inc _ le_rfl
    have := inc i hi
    change B.path.getVert i = (slice q C.le).getVert i
    rw [slice_get C.le (by omega),← (hf i).2.2,show f i = C.lo+i by omega]
  · right
    intro i hi
    have := dec _ le_rfl
    have := dec i hi
    change B.path.getVert i = C.path.reverse.getVert i
    rw [getVert_reverse,← hl]
    change B.path.getVert i = (slice q C.le).getVert (B.path.length-i)
    rw [slice_get C.le (by omega)]
    exact (hf i).2.2.symm.trans (congrArg q.getVert (by omega))

end Block

def Same (p : G.Walk a b) (q : G.Walk c d) : Prop :=
  ∃ (h : a = c) (k : b = d), p.copy h k = q

theorem same_of_trace (hl : p.length = q.length)
    (ht : ∀ i ≤ p.length, p.getVert i = q.getVert i) : Same p q := by
  have ha := ht 0 (by omega)
  rw [getVert_zero,getVert_zero] at ha
  have hb := ht _ le_rfl
  rw [getVert_length,hl,getVert_length] at hb
  subst c d
  exact ⟨rfl,rfl,ext_getVert_le_length hl ht⟩

theorem Block.signed (B : Block p q) (hp : p.IsPath) (hq : q.IsPath) :
    Same B.path (B.mate hp hq).path ∨ Same B.path (B.mate hp hq).path.reverse := by
  have h := B.mate_length hp hq
  rcases B.oriented hp hq with hf|hr
  · exact .inl (same_of_trace h hf)
  · exact .inr (same_of_trace (by rw [length_reverse,h]) hr)

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

structure Section (p : G.Walk a b) where
  lo : ℕ
  hi : ℕ
  le : lo ≤ hi
  bound : hi ≤ p.length

def Section.path (B : Section p) : G.Walk (p.getVert B.lo) (p.getVert B.hi) :=
  slice p B.le

theorem Section.length (B : Section p) : B.path.length = B.hi - B.lo :=
  slice_length B.le B.bound

theorem Section.mem (B : Section p) {x : V} :
    x ∈ B.path.support ↔ ∃ i, B.lo ≤ i ∧ i ≤ B.hi ∧ p.getVert i = x :=
  slice_mem B.le B.bound

theorem Section.simple (B : Section p) (hp : p.IsPath) : B.path.IsPath :=
  slice_simple hp B.le

def Block.part (B : Block p q) : Section p := ⟨B.lo,B.hi,B.le,B.bound⟩

noncomputable def Block.order {n : ℕ} (hp : p.IsPath) (h : width p q = n) :
    Fin n ≃ Block p q :=
  ((ends p q).orderIsoOfFin ((ends_card hp).trans h)).toEquiv.trans Block.equivEnds.symm

theorem Block.increasing {n : ℕ} (hp : p.IsPath) (h : width p q = n)
    {i j : Fin n} (lt : i < j) : (order hp h i).hi < (order hp h j).lo := by
  apply Block.ordered
  let e := (ends p q).orderIsoOfFin ((ends_card hp).trans h)
  have aux : ∀ i, (order hp h i).hi = (e i).val := fun i =>
    congrArg Subtype.val (Block.equivEnds.apply_symm_apply (e i))
  rw [aux,aux]
  exact e.strictMono lt

structure Row (p : G.Walk a b) (n : ℕ) where
  cell : Fin n → Section p
  sep : ∀ i j, i < j → (cell i).hi < (cell j).lo

def Together (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f) :=
  ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support

theorem apart (hn : ¬ Together p q r) (B : Block p q) (C : Block p r) :
    B.hi < C.lo ∨ C.hi < B.lo := by
  by_contra! h
  have := B.le
  have := C.le
  let i := max B.lo C.lo
  exact hn ⟨_,p.getVert_mem_support i,
    (hit_iff.mp (B.inside (le_max_left ..) (by omega))).2,
    (hit_iff.mp (C.inside (le_max_right ..) (by omega))).2⟩

noncomputable def entries {m n : ℕ} (hp : p.IsPath) (h : width p q = m) (k : width p r = n) :
    Fin m ⊕ Fin n → Section p :=
  Sum.elim (fun i => (Block.order hp h i).part) (fun j => (Block.order hp k j).part)

theorem outside {m n : ℕ} (hp : p.IsPath) (h : width p q = m) (k : width p r = n)
    (hn : ¬ Together p q r) (i j : Fin m ⊕ Fin n) (ne : i ≠ j) :
    (entries hp h k i).hi < (entries hp h k j).lo ∨
    (entries hp h k j).hi < (entries hp h k i).lo := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases lt_or_gt_of_ne (fun he => ne (congrArg Sum.inl he) : i ≠ j) with h' | h'
      · exact .inl (Block.increasing hp h h')
      · exact .inr (Block.increasing hp h h')
    | inr j => exact apart hn (Block.order hp h i) (Block.order hp k j)
  | inr i =>
    cases j with
    | inl j => exact (apart hn (Block.order hp h j) (Block.order hp k i)).symm
    | inr j =>
      rcases lt_or_gt_of_ne (fun he => ne (congrArg Sum.inr he) : i ≠ j) with h' | h'
      · exact .inl (Block.increasing hp k h')
      · exact .inr (Block.increasing hp k h')

theorem sorted {m n : ℕ} (hp : p.IsPath) (h : width p q = m) (k : width p r = n)
    (hn : ¬ Together p q r) :
    ∃ σ : Fin (m+n) ≃ (Fin m ⊕ Fin n), ∀ i j, i < j →
      (entries hp h k (σ i)).hi < (entries hp h k (σ j)).lo := by
  let A := entries hp h k
  let f := fun i => (A i).hi
  have inj : Function.Injective f := by
    intro i j he
    have hi := (A i).le
    have hj := (A j).le
    by_contra ne
    have hx : (A i).hi < (A j).lo ∨ (A j).hi < (A i).lo := outside hp h k hn i j ne
    unfold f at he
    omega
  let s := Finset.univ.image f
  have card : s.card = m+n := by
    simp [s, Finset.card_image_of_injective _ inj]
  let E : (Fin m ⊕ Fin n) ≃ ↥s :=
    Equiv.ofBijective (fun i => ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) <| by
      constructor
      · exact fun _ _ he => inj (congrArg Subtype.val he)
      · rintro ⟨x,hx⟩
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i,rfl⟩
  let τ := s.orderIsoOfFin card
  let σ := τ.toEquiv.trans E.symm
  have aux : ∀ i, f (σ i) = (τ i).val := fun i =>
    congrArg Subtype.val (E.apply_symm_apply (τ i))
  refine ⟨σ,?_⟩
  intro i j hij
  have lt : f (σ i) < f (σ j) := by rw [aux,aux];exact τ.strictMono hij
  rcases outside hp h k hn (σ i) (σ j) (σ.injective.ne hij.ne) with h1|h1
  · exact h1
  · exact ((lt_of_le_of_lt (A (σ i)).le lt).not_ge h1.le).elim

noncomputable def pairRow {n : ℕ} (hp : p.IsPath) (h : width p q = n) : Row p n where
  cell i := (Block.order hp h i).part
  sep _ _ h' := Block.increasing hp h h'

noncomputable def tripleRow {m n : ℕ} (hp : p.IsPath) (h : width p q = m) (k : width p r = n)
    (hn : ¬ Together p q r) : Row p (m+n) where
  cell i := entries hp h k ((sorted hp h k hn).choose i)
  sep := (sorted hp h k hn).choose_spec

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

namespace Row
variable {n : ℕ} (R : Row p n)

def start (j : Fin (n+1)) : ℕ :=
  if h : 0 < j.val then (R.cell ⟨j.val-1,by omega⟩).hi else 0

def finish (j : Fin (n+1)) : ℕ :=
  if h : j.val < n then (R.cell ⟨j.val,h⟩).lo else p.length

theorem start_zero : R.start 0 = 0 := by simp [start]
theorem finish_last : R.finish (Fin.last n) = p.length := by simp [finish]
theorem start_succ (i : Fin n) : R.start i.succ = (R.cell i).hi := by simp [start]
theorem finish_cast (i : Fin n) : R.finish i.castSucc = (R.cell i).lo := by simp [finish]

theorem start_le (j : Fin (n+1)) : R.start j ≤ R.finish j := by
  unfold start finish
  split
  · split
    · exact (R.sep _ _ (by simp only [Fin.lt_def];omega)).le
    · exact (R.cell _).bound
  · exact Nat.zero_le _

theorem finish_le (j : Fin (n+1)) : R.finish j ≤ p.length := by
  unfold finish
  split
  · exact (R.cell _).le.trans (R.cell _).bound
  · exact le_rfl

def gap (j : Fin (n+1)) : Section p := ⟨R.start j,R.finish j,R.start_le j,R.finish_le j⟩

theorem positive (j : Fin (n+1)) (h : 0 < j.val) (k : j.val < n) :
    0 < (R.gap j).path.length := by
  rw [Section.length]
  change 0 < R.finish j - R.start j
  unfold start finish
  rw [dif_pos k,dif_pos h]
  exact Nat.sub_pos_of_lt (R.sep _ _ (by simp only [Fin.lt_def];omega))

theorem total :
    (∑ j : Fin (n+1), (R.gap j).path.length) +
      (∑ i : Fin n, (R.cell i).path.length) = p.length := by
  have hgap : (∑ j : Fin (n+1), (R.gap j).path.length) + (∑ j, R.start j) =
      ∑ j, R.finish j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Section.length]
    exact Nat.sub_add_cancel (R.start_le j)
  have hcell : (∑ i : Fin n, (R.cell i).path.length) + (∑ i, (R.cell i).lo) =
      ∑ i, (R.cell i).hi := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (· + (R.cell i).lo) (R.cell i).length).trans
      (Nat.sub_add_cancel (R.cell i).le)
  rw [Fin.sum_univ_succ R.start,Fin.sum_univ_castSucc R.finish,R.start_zero,R.finish_last] at hgap
  simp only [start_succ,finish_cast] at hgap
  omega

def On (R : Row p n) (t : ℕ) := ∃ i, (R.cell i).lo ≤ t ∧ t ≤ (R.cell i).hi

def Free (R : Row p n) (j : Fin (n+1)) (t : ℕ) :=
  t ≤ p.length ∧ ∀ i : Fin n,
    (i.val < j.val → (R.cell i).hi < t) ∧ (j.val ≤ i.val → t < (R.cell i).lo)

theorem Free.not_on {R : Row p n} {j : Fin (n+1)} {t : ℕ} (h : R.Free j t) :
    ¬ R.On t := by
  rintro ⟨i,h1,h2⟩
  have := h.2 i
  omega

theorem Free.belongs {R : Row p n} {j : Fin (n+1)} {t : ℕ} (h : R.Free j t) :
    (R.gap j).lo ≤ t ∧ t ≤ (R.gap j).hi := by
  change R.start j ≤ t ∧ t ≤ R.finish j
  constructor
  · unfold start
    split
    · exact ((h.2 _).1 (by dsimp;omega)).le
    · exact Nat.zero_le _
  · unfold finish
    split
    · exact ((h.2 _).2 le_rfl).le
    · exact h.1

theorem classify {t : ℕ} (ht : t ≤ p.length) (ha : ¬ R.On t) :
    ∃! j : Fin (n+1), R.Free j t := by
  have hex : ∃ x : ℕ, ∀ i : Fin n, x ≤ i.val → t < (R.cell i).lo :=
    ⟨n,fun i hi => by omega⟩
  let j : Fin (n+1) := ⟨Nat.find hex, Nat.lt_succ_of_le
    (Nat.find_min' hex (m := n) (fun i hi => by omega))⟩
  have hf : R.Free j t := by
    refine ⟨ht,fun i => ⟨?_,Nat.find_spec hex i⟩⟩
    intro h
    by_contra! he
    have hi : t < (R.cell i).lo := lt_of_not_ge fun hh => ha ⟨i,hh,he⟩
    apply Nat.find_min hex h
    intro k hk
    rcases lt_or_eq_of_le (show i ≤ k from hk) with hl|rfl
    · exact lt_trans hi (lt_of_le_of_lt (R.cell i).le (R.sep _ _ hl))
    · exact hi
  refine ⟨j,hf,?_⟩
  intro k hk
  apply Fin.ext
  rcases lt_trichotomy k.val j.val with hl|he|hl
  · let i : Fin n := ⟨k.val,by omega⟩
    have := (hk.2 i).2 le_rfl
    have := (hf.2 i).1 hl
    have := (R.cell i).le
    omega
  · exact he
  · let i : Fin n := ⟨j.val,by omega⟩
    have := (hf.2 i).2 le_rfl
    have := (hk.2 i).1 hl
    have := (R.cell i).le
    omega

theorem mem_iff {t : ℕ} (ht : t ≤ p.length) (hp : p.IsPath) :
    R.On t ↔ ∃ i, p.getVert t ∈ (R.cell i).path.support := by
  constructor
  · rintro ⟨i,h1,h2⟩
    exact ⟨i,(R.cell i).mem.mpr ⟨_,h1,h2,rfl⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,hk,hk',he⟩ := (R.cell i).mem.mp hi
    have ht' := at_inj hp (hk'.trans (R.cell i).bound) ht he
    subst k
    exact ⟨i,hk,hk'⟩

end Row
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

theorem width_flip : width p q = width q p := by
  simp only [width,meetE,meetV,Finset.inter_comm]

def Section.flip (B : Section p) : Section p.reverse :=
  ⟨p.length-B.hi,p.length-B.lo,Nat.sub_le_sub_left B.le _,
    by rw [length_reverse];omega⟩

theorem Section.flip_path (B : Section p) : Same B.flip.path B.path.reverse := by
  have l := B.le
  have k := B.bound
  have ht : B.flip.path.length = B.path.length := by
    rw [Section.length,Section.length]
    simp only [flip]
    omega
  apply same_of_trace (by rw [length_reverse,ht])
  intro i hi
  rw [ht,Section.length] at hi
  rw [getVert_reverse B.path i,Section.length]
  unfold path
  rw [slice_get _ (by simp only [flip];omega),getVert_reverse,slice_get _ (by omega)]
  apply congrArg
  simp only [flip]
  omega

def Row.flip {n : ℕ} (R : Row p n) : Row p.reverse n where
  cell i := (R.cell i.rev).flip
  sep i j h := by
    have h' := R.sep j.rev i.rev (by simpa using h)
    have := (R.cell i.rev).bound
    have := (R.cell i.rev).le
    simp only [Section.flip]
    omega

theorem Same.mem (h : Same p q) (x : V) : x ∈ p.support ↔ x ∈ q.support := by
  obtain ⟨u,v,rfl⟩ := h
  rw [support_copy]

theorem Same.trans (h : Same p q) (k : Same q r) : Same p r := by
  obtain ⟨rfl,rfl,h⟩ := h
  obtain ⟨rfl,rfl,k⟩ := k
  exact ⟨rfl,rfl,(show p = q from h).trans k⟩

theorem Same.symm (h : Same p q) : Same q p := by
  obtain ⟨rfl,rfl,h⟩ := h
  exact ⟨rfl,rfl,(show p = q from h).symm⟩

theorem Same.rev (h : Same p q) : Same p.reverse q.reverse := by
  obtain ⟨rfl,rfl,h⟩ := h
  exact ⟨rfl,rfl,congrArg Walk.reverse (show p = q from h)⟩

variable {n : ℕ}

structure Paired (R : Row p n) (S : Row q n) : Prop where
  signed : ∀ i, Same (R.cell i).path (S.cell i).path ∨ Same (R.cell i).path (S.cell i).path.reverse
  covers : ∀ x ∈ p.support, x ∈ q.support → ∃ i, x ∈ (R.cell i).path.support

theorem Paired.mem {R : Row p n} {S : Row q n} (h : Paired R S) (i : Fin n) (x : V) :
    x ∈ (R.cell i).path.support ↔ x ∈ (S.cell i).path.support := by
  rcases h.signed i with ht|ht
  · exact ht.mem x
  · simpa using ht.mem x

theorem Paired.swap {R : Row p n} {S : Row q n} (h : Paired R S) : Paired S R := by
  constructor
  · intro i
    rcases h.signed i with ht|ht
    · exact .inl ht.symm
    · right
      simpa using ht.symm.rev
  · intro x hx hy
    obtain ⟨i,hi⟩ := h.covers x hy hx
    exact ⟨i,(h.mem i x).mp hi⟩

theorem pair_covers (hp : p.IsPath) (hw : width p q = n) (x : V)
    (hx : x ∈ p.support) (hy : x ∈ q.support) :
    ∃ i, x ∈ ((pairRow hp hw).cell i).path.support := by
  obtain ⟨B,hB⟩ := Block.hasBlock hx hy
  obtain ⟨i,rfl⟩ := (Block.order hp hw).surjective B
  exact ⟨i,hB⟩

noncomputable def matePerm (hp : p.IsPath) (hq : q.IsPath) (h : width p q = n) :
    Equiv.Perm (Fin n) :=
  (Block.order hp h).trans ((Block.exchange hp hq).trans
    (Block.order hq (width_flip.trans h)).symm)

theorem paired_at (hp : p.IsPath) (hq : q.IsPath) (h : width p q = n) (i : Fin n) :
    let B := (pairRow hp h).cell i
    let C := (pairRow hq (width_flip.trans h)).cell (matePerm hp hq h i)
    Same B.path C.path ∨ Same B.path C.path.reverse := by
  simp only [pairRow,matePerm,Equiv.trans_apply]
  rw [(Block.order hq (width_flip.trans h)).apply_symm_apply]
  exact (Block.order hp h i).signed hp hq

theorem choose_order (hp : p.IsPath) (hq : q.IsPath) (h : width p q = 2) :
    let R := pairRow hp h
    let S := pairRow hq (width_flip.trans h)
    Paired R S ∨ Paired R S.flip := by
  let R := pairRow hp h
  let S := pairRow hq (width_flip.trans h)
  let σ := matePerm hp hq h
  have two (τ : Equiv.Perm (Fin 2)) : (∀ i, τ i = i) ∨ (∀ i, τ i = i.rev) := by
    have ne := τ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have aux : ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
    rcases aux _ _ ne with ⟨h0,h1⟩|⟨h0,h1⟩
    · left
      intro i
      fin_cases i
      · exact h0
      · exact h1
    · right
      intro i
      fin_cases i
      · exact h0
      · exact h1
  rcases two σ with same|flip
  · left
    refine ⟨?_,pair_covers hp h⟩
    intro i
    have hs := paired_at hp hq h i
    dsimp only at hs
    rw [show matePerm hp hq h i = i from same i] at hs
    exact hs
  · right
    refine ⟨?_,?_⟩
    · intro i
      have hs := paired_at hp hq h i
      dsimp only at hs
      rw [show matePerm hp hq h i = i.rev from flip i] at hs
      have hh := (S.cell i.rev).flip_path.symm
      rcases hs with hs|hs
      · right
        have h' : Same (S.cell i.rev).path (S.cell i.rev).flip.path.reverse := by
          simpa using hh.rev
        exact hs.trans h'
      · exact .inl (hs.trans hh)
    · intro x hx hy
      exact pair_covers hp h x hx (by simpa using hy)
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {n : ℕ} {R : Row p n} {S : Row q n}
theorem join_at {x y z : V} {l : G.Walk x y} {m : G.Walk y z}
    (hl : l.IsPath) (hm : m.IsPath) (meet : ∀ u ∈ l.support, u ∈ m.support → u = y) :
    (l.append m).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  refine ⟨hl.support_nodup, hm.support_nodup.tail, ?_⟩
  intro u hu hv
  have he := meet u hu (List.mem_of_mem_tail hv)
  subst u
  exact (List.nodup_cons.mp (m.cons_tail_support ▸ hm.support_nodup)).1 hv

theorem longest_eq (hp : IsLongestPath p) (hq : IsLongestPath q) : p.length = q.length :=
  le_antisymm (hq.2 _ _ _ hp.1) (hp.2 _ _ _ hq.1)

theorem longest_rev (hp : IsLongestPath p) : IsLongestPath p.reverse :=
  ⟨hp.1.reverse, fun _ _ _ h => by rw [length_reverse]; exact hp.2 _ _ _ h⟩

theorem Row.compare_cell (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) {k : Fin n}
    (hx : p.getVert i ∈ (R.cell k).path.support) (m : Fin n) :
    i < (R.cell m).lo ↔ k < m := by
  obtain ⟨j,l,r',he⟩ := (R.cell k).mem.mp hx
  have := at_inj hp (r'.trans (R.cell k).bound) hi he
  subst j
  constructor
  · intro h
    rcases lt_trichotomy k m with h'|rfl|h'
    · exact h'
    · omega
    · have := R.sep _ _ h'
      have := (R.cell m).le
      omega
  · intro h
    exact lt_of_le_of_lt r' (R.sep _ _ h)

theorem Paired.sync (h : Paired R S) (hp : p.IsPath) (hq : q.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ q.length) (he : p.getVert i = q.getVert j)
    (m : Fin n) : i < (R.cell m).lo ↔ j < (S.cell m).lo := by
  obtain ⟨k,hk⟩ := h.covers _ (p.getVert_mem_support i) (he.symm ▸ q.getVert_mem_support j)
  have hk' := (h.mem k _).mp hk
  rw [he] at hk'
  exact (Row.compare_cell hp hi hk m).trans (Row.compare_cell hq hj hk' m).symm

theorem Paired.swap_bound (h : Paired R S) (hp : IsLongestPath p) (hq : IsLongestPath q)
    (m : Fin n) (he : p.getVert (R.cell m).lo = q.getVert (S.cell m).lo) :
    (R.cell m).lo ≤ (S.cell m).lo := by
  let i := (R.cell m).lo
  let j := (S.cell m).lo
  have hi : i ≤ p.length := (R.cell m).le.trans (R.cell m).bound
  have hj : j ≤ q.length := (S.cell m).le.trans (S.cell m).bound
  let l := (slice p (Nat.zero_le i)).copy rfl he
  let t := slice q hj
  have lp : l.IsPath := (isPath_copy _ _ _).mpr (slice_simple hp.1 _)
  have tp : t.IsPath := slice_simple hq.1 _
  have meet : ∀ x ∈ l.support, x ∈ t.support → x = q.getVert j := by
    intro x hx hy
    rw [show l.support = (slice p (Nat.zero_le i)).support from support_copy _ _ _] at hx
    obtain ⟨u,_,hu,rfl⟩ := (slice_mem _ hi).mp hx
    obtain ⟨v,hv,hv',e⟩ := (slice_mem hj le_rfl).mp hy
    have eq : u = i := hu.eq_or_lt.resolve_right fun hlt =>
      (not_lt_of_ge hv) ((h.sync hp.1 hq.1 (hu.trans hi) hv' e.symm m).mp hlt)
    exact eq.symm ▸ he
  have hlen := hq.2 _ _ _ (join_at lp tp meet)
  rw [length_append] at hlen
  have h1 : l.length = i-0 := (length_copy _ _ _).trans (slice_length _ hi)
  have h2 : t.length = q.length-j := slice_length hj le_rfl
  change i ≤ j
  omega

theorem Paired.equal_cut (h : Paired R S) (hp : IsLongestPath p) (hq : IsLongestPath q)
    (m : Fin n) (he : p.getVert (R.cell m).lo = q.getVert (S.cell m).lo) :
    (R.cell m).lo = (S.cell m).lo :=
  le_antisymm (h.swap_bound hp hq m he) (h.swap.swap_bound hq hp m he.symm)

theorem Section.subset (D : Section p) : D.path.support ⊆ p.support := by
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := D.mem.mp hx
  exact p.getVert_mem_support i

theorem Paired.locate (h : Paired R S) (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) (hx : p.getVert i ∉ q.support) :
    ∃! j, R.Free j i := by
  apply R.classify hi
  rw [R.mem_iff hi hp]
  rintro ⟨k,hk⟩
  exact hx ((S.cell k).subset ((h.mem k _).mp hk))

theorem build_trace (f : ℕ → V) (n : ℕ) (adj : ∀ i < n, G.Adj (f i) (f (i+1))) :
    ∃ w : G.Walk (f 0) (f n), w.length = n ∧ ∀ i ≤ n, w.getVert i = f i := by
  induction n generalizing f with
  | zero =>
    refine ⟨nil,rfl,?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rfl
  | succ n ih =>
    obtain ⟨w,l,g⟩ := ih (fun i => f (i+1)) (fun i hi => adj (i+1) (by omega))
    refine ⟨cons (adj 0 (by omega)) w,by rw [length_cons,l],?_⟩
    rintro (_|i) hi
    · exact getVert_zero _
    · exact g i (by omega)

theorem simple_trace (f : ℕ → V) (n : ℕ) (adj : ∀ i < n, G.Adj (f i) (f (i+1)))
    (inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) :
    ∃ w : G.Walk (f 0) (f n), w.IsPath ∧ w.length = n ∧ ∀ i ≤ n, w.getVert i = f i := by
  obtain ⟨w,l,g⟩ := build_trace f n adj
  refine ⟨w,(IsPath.getVert_injOn_iff w).mp ?_,l,g⟩
  intro i hi j hj he
  change i ≤ w.length at hi
  change j ≤ w.length at hj
  rw [l] at hi hj
  rw [g i hi,g j hj] at he
  exact inj i hi j hj he

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2}

structure Signs (R : Row p 2) (S : Row q 2) (t : ℕ) : Prop where
  size : t < 4
  forward : ∀ i : Fin 2, t.testBit (1-i.val) = false →
    Same (R.cell i).path (S.cell i).path
  backward : ∀ i : Fin 2, t.testBit (1-i.val) = true →
    Same (R.cell i).path (S.cell i).path.reverse

theorem Paired.signs (h : Paired R S) : ∃ t, Signs R S t := by
  have aux : ∀ x y : Bool, ∃ t : Fin 4,
      t.val.testBit 1 = x ∧ t.val.testBit 0 = y := by decide
  let d (i : Fin 2) := decide (¬ Same (R.cell i).path (S.cell i).path)
  obtain ⟨t,h0,h1⟩ := aux (d 0) (d 1)
  have de (i : Fin 2) : t.val.testBit (1-i.val) = d i := by
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨t.val,t.isLt,?_,?_⟩
  · intro i he
    rw [de] at he
    simpa [d] using he
  · intro i he
    rw [de] at he
    exact (h.signed i).resolve_left (of_decide_eq_true he)

variable {t : ℕ}
def active (R : Row p 2) (t k : ℕ) : ℕ :=
  (if (R.cell 0).lo ≤ k ∧ t.testBit 1 = false then 1 else 0) +
  (if (R.cell 1).lo ≤ k ∧ t.testBit 0 = false then 1 else 0)

theorem active_free {k : ℕ} {j : Fin 3} (hk : R.Free j k) :
    active R t k = Two.region t j.val := by
  have aux (i : Fin 2) : (R.cell i).lo ≤ k ↔ j.val > i.val := by
    have := (R.cell i).le
    have := hk.2 i
    omega
  unfold active Two.region
  simp only [aux,Fin.val_zero,Fin.val_one,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true']

theorem Signs.atCut (hs : Signs R S t) (h : Paired R S) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (i : Fin 2) (hi : t.testBit (1-i.val) = false) :
    (R.cell i).lo = (S.cell i).lo ∧ p.getVert (R.cell i).lo = q.getVert (R.cell i).lo := by
  have e : p.getVert (R.cell i).lo = q.getVert (S.cell i).lo := (hs.forward i hi).choose
  have e' := h.equal_cut hp hq i e
  exact ⟨e',e.trans (congrArg q.getVert e'.symm)⟩

theorem Signs.agree (hs : Signs R S t) (h : Paired R S) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (k : ℕ) : active R t k = active S t k := by
  unfold active
  have h0 : t.testBit 1 = false → (R.cell 0).lo = (S.cell 0).lo :=
    fun ht => (hs.atCut h hp hq 0 ht).1
  have h1 : t.testBit 0 = false → (R.cell 1).lo = (S.cell 1).lo :=
    fun ht => (hs.atCut h hp hq 1 ht).1
  split_ifs <;> grind

theorem Signs.change (hs : Signs R S t) (h : Paired R S) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (k : ℕ) (ne : active R t k ≠ active R t (k+1)) :
    p.getVert (k+1) = q.getVert (k+1) := by
  by_cases h0 : (R.cell 0).lo = k+1 ∧ t.testBit 1 = false
  · rw [← h0.1]
    exact (hs.atCut h hp hq 0 h0.2).2
  by_cases h1 : (R.cell 1).lo = k+1 ∧ t.testBit 0 = false
  · rw [← h1.1]
    exact (hs.atCut h hp hq 1 h1.2).2
  unfold active at ne
  split_ifs at ne <;> grind

theorem Paired.sameRegion (h : Paired R S) (hp : p.IsPath) (hq : q.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ q.length) (he : p.getVert i = q.getVert j) :
    active R t i = active S t j := by
  have s0 := not_congr (h.sync hp hq hi hj he 0)
  have s1 := not_congr (h.sync hp hq hi hj he 1)
  simp only [not_lt] at s0 s1
  simp only [active,s0,s1]

def mix (R : Row p 2) (q : G.Walk c d) (t : ℕ) (choice : ℕ → Bool) (k : ℕ) : V :=
  if choice (active R t k) then q.getVert k else p.getVert k

theorem hybrid (hs : Signs R S t) (h : Paired R S) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (choice : ℕ → Bool) :
    let f := mix R q t choice
    ∃ w : G.Walk (f 0) (f p.length),
      IsLongestPath w ∧ ∀ i ≤ p.length, w.getVert i = f i ∧ w.length = p.length := by
  have hl := longest_eq hp hq
  let f := mix R q t choice
  have adj : ∀ i < p.length, G.Adj (f i) (f (i+1)) := by
    intro i hi
    have step : f (i+1) =
        if choice (active R t i) then q.getVert (i+1) else p.getVert (i+1) := by
      by_cases e : active R t i = active R t (i+1)
      · simp [f,mix,e]
      · simp [f,mix,hs.change h hp hq i e]
    rw [step]
    unfold f mix
    split
    · exact q.adj_getVert_succ (by omega)
    · exact p.adj_getVert_succ hi
  have inj : ∀ i ≤ p.length, ∀ j ≤ p.length, f i = f j → i = j := by
    intro i hi j hj he
    have hi' : i ≤ q.length := by omega
    have hj' : j ≤ q.length := by omega
    unfold f mix at he
    split_ifs at he with h₁ h₂ h₃
    · exact at_inj hq.1 hi' hj' he
    · have eq := h.sameRegion (t := t) hp.1 hq.1 hj hi' he.symm
      rw [← hs.agree h hp hq] at eq
      exact (h₂ (eq.symm ▸ h₁)).elim
    · have eq := h.sameRegion (t := t) hp.1 hq.1 hi hj' he
      rw [← hs.agree h hp hq] at eq
      exact (h₁ (eq.symm ▸ h₃)).elim
    · exact at_inj hp.1 hi hj he
  obtain ⟨w,hw,l,g⟩ := simple_trace f _ adj inj
  exact ⟨w,⟨hw,fun _ _ _ hu => l.symm ▸ hp.2 _ _ _ hu⟩,fun i hi => ⟨g i hi,l⟩⟩

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

def Visit (R : Row p 2) (x : V) (i : ℕ) : Prop :=
  ∃ j : Fin 3, j.val = i ∧ ∃ k, R.Free j k ∧ p.getVert k = x

theorem Visit.mem {x : V} {i : ℕ} (h : Visit R x i) : x ∈ p.support := by
  obtain ⟨_,_,k,_,rfl⟩ := h
  exact p.getVert_mem_support k

theorem Visit.small {x : V} {i : ℕ} (h : Visit R x i) : i < 3 := by
  obtain ⟨j,rfl,_⟩ := h
  exact j.isLt

theorem Visit.unique {x : V} {i j : ℕ} (hp : p.IsPath) (h : Visit R x i) (k : Visit R x j) :
    i = j := by
  obtain ⟨u,rfl,l,h₁,rfl⟩ := h
  obtain ⟨v,rfl,m,h₂,he⟩ := k
  have hh := at_inj hp h₂.1 h₁.1 he
  subst m
  exact congrArg Fin.val ((R.classify h₁.1 h₁.not_on).unique h₁ h₂)

theorem Visit.gap {x : V} {i : ℕ} (h : Visit R x i) (hi : i < 3) :
    x ∈ (R.gap ⟨i,hi⟩).path.support := by
  obtain ⟨j,rfl,k,hk,rfl⟩ := h
  exact (R.gap j).mem.mpr ⟨_,hk.belongs.1,hk.belongs.2,rfl⟩

def Record (R : Row p 2) (S : Row q 2) (x : V) (u : ℕ × Bool) : Prop :=
  if u.2 then Visit S x u.1 else Visit R x u.1

noncomputable def diary (R : Row p 2) (S : Row q 2) (r : G.Walk e f) (i : ℕ) :
    Option (ℕ × Bool) :=
  if h : ∃ u, Record R S (r.getVert i) u then some h.choose else none

theorem read_record {i j : ℕ} {b : Bool} (he : diary R S r i = some (j,b)) :
    Record R S (r.getVert i) (j,b) := by
  unfold diary at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · contradiction

theorem diary_small (x i : ℕ) (b : Bool) (he : diary R S r x = some (i,b)) : i < 3 := by
  have hrec := read_record he
  cases b
  · exact Visit.small (R := R) hrec
  · exact Visit.small (R := S) hrec

theorem record_of (hp : p.IsPath) (hq : q.IsPath) (hn : ¬ Together p q r)
    {i j : ℕ} {u : Bool} (hv : Record R S (r.getVert i) (j,u)) :
    diary R S r i = some (j,u) := by
  have hex : ∃ z, Record R S (r.getVert i) z := ⟨_,hv⟩
  rw [diary,dif_pos hex]
  suffices ∀ z, Record R S (r.getVert i) z → z = (j,u) from
    congrArg some (this _ hex.choose_spec)
  rintro ⟨l,b⟩ hb
  cases b <;> cases u <;> simp only [Record,Bool.false_eq_true,if_false,if_true] at hv hb
  · exact Prod.ext (Visit.unique hp hb hv) rfl
  · exact (hn ⟨_,hb.mem,hv.mem,r.getVert_mem_support i⟩).elim
  · exact (hn ⟨_,hv.mem,hb.mem,r.getVert_mem_support i⟩).elim
  · exact Prod.ext (Visit.unique hq hb hv) rfl

theorem force [Fintype V] (hg : G.Connected)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (h : Paired R S) (hs : Signs R S t)
    (c : ℕ → Bool) : ∃ i ≤ r.length, Two.Touch t (diary R S r) c i := by
  obtain ⟨w,hw,trace⟩ := hybrid hs h hp hq c
  obtain ⟨x,hx,hy⟩ := two_longest_paths_inter G hg w r hw hr
  obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hy
  obtain ⟨k,hk,hk'⟩ := mem_support_iff_exists_getVert.mp hx
  have hl := (trace 0 (by omega)).2
  rw [hl] at hk'
  rw [(trace k hk').1] at hk
  refine ⟨i,hi,?_⟩
  unfold mix at hk
  split at hk
  · rename_i hc
    have hqk : k ≤ q.length := hk'.trans (longest_eq hp hq).le
    have hx' : q.getVert k ∉ p.support :=
      fun hv => hn ⟨_,hv,q.getVert_mem_support k,hk.symm ▸ r.getVert_mem_support i⟩
    obtain ⟨j,hj,_⟩ := h.swap.locate hq.1 hqk hx'
    have eq : c (Two.region t j.val) = true := by
      rw [← active_free hj,← hs.agree h hp hq]
      exact hc
    refine ⟨j.val,?_⟩
    rw [eq]
    exact record_of hp.1 hq.1 hn (R := R) (S := S) (u := true)
      (show Visit S (r.getVert i) j.val from ⟨j,rfl,k,hj,hk⟩)
  · rename_i hc
    have hx' : p.getVert k ∉ q.support :=
      fun hv => hn ⟨_,p.getVert_mem_support k,hv,hk.symm ▸ r.getVert_mem_support i⟩
    obtain ⟨j,hj,_⟩ := h.locate hp.1 hk' hx'
    have eq : c (Two.region t j.val) = false := by
      rw [← active_free hj]
      exact Bool.eq_false_iff.mpr hc
    refine ⟨j.val,?_⟩
    rw [eq]
    exact record_of hp.1 hq.1 hn (R := R) (S := S) (u := false)
      (show Visit R (r.getVert i) j.val from ⟨j,rfl,k,hj,hk⟩)

end RankSeven.Segments
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

theorem prefix_half (hp : IsLongestPath p) (hq : IsLongestPath q) {i : ℕ} (hi : i ≤ p.length)
    (hit : p.getVert i ∈ q.support) (first : ∀ k < i, p.getVert k ∉ q.support) :
    2*i ≤ p.length := by
  obtain ⟨j,hj,bj⟩ := mem_support_iff_exists_getVert.mp hit
  let l := (slice p (Nat.zero_le i)).copy rfl hj.symm
  have path : l.IsPath := (isPath_copy _ _ _).mpr (slice_simple hp.1 _)
  have len : l.length = i := by
    unfold l
    rw [length_copy,slice_length _ hi,Nat.sub_zero]
  have meet : ∀ x ∈ l.support, x ∈ q.support → x = q.getVert j := by
    intro x hx hy
    unfold l at hx
    rw [support_copy] at hx
    obtain ⟨k,_,hk,rfl⟩ := (slice_mem _ hi).mp hx
    have he := hk.eq_or_lt.resolve_right fun hlt => first k hlt hy
    rw [he,hj]
  let s : Section q := ⟨0,j,by omega,bj⟩
  let t : Section q := ⟨j,q.length,bj,le_rfl⟩
  have h₁ := hp.2 _ _ _ (join_at (m := s.path.reverse) path (s.simple hq.1).reverse
    (fun x hx hy => meet x hx (s.subset (by simpa using hy))))
  have h₂ := hp.2 _ _ _ (join_at (m := t.path) path (t.simple hq.1)
    (fun x hx hy => meet x hx (t.subset hy)))
  rw [length_append,len,length_reverse,s.length] at h₁
  rw [length_append,len,t.length] at h₂
  simp only [s,t] at h₁ h₂
  have := longest_eq hp hq
  omega

structure Tracks (R : Row p 3) (q : G.Walk c d) : Prop where
  cover : ∀ x ∈ p.support, x ∈ q.support → ∃ i, x ∈ (R.cell i).path.support
  shared : ∀ i, (R.cell i).path.support ⊆ q.support

variable {R : Row p 3} {S : Row p 3}

theorem tracks_pair (hp : p.IsPath) (h : width p q = 3) :
    Tracks (pairRow hp h) q :=
  ⟨pair_covers hp h,fun i _ hx => ((Block.order hp h i).path_le hx).2⟩

theorem Tracks.flip (h : Tracks R q) : Tracks R.flip q := by
  have eq (i : Fin 3) (x : V) :
      x ∈ (R.flip.cell i).path.support ↔ x ∈ (R.cell i.rev).path.support := by
    have aux := (R.cell i.rev).flip_path.mem x
    rw [support_reverse,List.mem_reverse] at aux
    exact aux
  constructor
  · intro x hx hy
    obtain ⟨i,hi⟩ := h.cover x (by simpa using hx) hy
    exact ⟨i.rev,(eq i.rev x).mpr (by rw [Fin.rev_rev];exact hi)⟩
  · intro i x hx
    exact h.shared _ ((eq i x).mp hx)

theorem Tracks.first (h : Tracks R q) (hp : IsLongestPath p) (hq : IsLongestPath q) :
    2*(R.cell 0).lo ≤ p.length := by
  apply prefix_half hp hq ((R.cell 0).le.trans (R.cell 0).bound)
    (h.shared 0 (R.cell 0).path.start_mem_support)
  intro k hk hx
  obtain ⟨i,hi⟩ := h.cover _ (p.getVert_mem_support k) hx
  have hl := (Row.compare_cell hp.1 (hk.le.trans ((R.cell 0).le.trans
    (R.cell 0).bound)) hi 0).mp hk
  exact (Fin.not_lt_zero i) hl

theorem Tracks.last (h : Tracks R q) (hp : IsLongestPath p) (hq : IsLongestPath q) :
    p.length ≤ 2*(R.cell 2).hi := by
  have h1 := h.flip.first (longest_rev hp) hq
  rw [length_reverse] at h1
  change 2*(p.length-(R.cell 2).hi) ≤ p.length at h1
  omega

theorem Tracks.separate (h : Tracks R q) (k : Tracks S r) (hn : ¬ Together p q r)
    (i j : Fin 3) :
    (R.cell i).hi < (S.cell j).lo ∨ (S.cell j).hi < (R.cell i).lo := by
  by_contra! hh
  have := (R.cell i).le
  have := (S.cell j).le
  let u := max (R.cell i).lo (S.cell j).lo
  exact hn ⟨_,p.getVert_mem_support u,
    h.shared i ((R.cell i).mem.mpr ⟨_,le_max_left ..,by omega,rfl⟩),
    k.shared j ((S.cell j).mem.mpr ⟨_,le_max_right ..,by omega,rfl⟩)⟩

theorem Tracks.overlap (h : Tracks R q) (k : Tracks S r) (hn : ¬ Together p q r)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    (S.cell 0).hi < (R.cell 2).lo ∧ (R.cell 0).hi < (S.cell 2).lo := by
  have := h.first hp hq
  have := h.last hp hq
  have := k.first hp hr
  have := k.last hp hr
  constructor
  · exact (h.separate k hn 2 0).resolve_left (by omega)
  · exact (h.separate k hn 0 2).resolve_right (by omega)

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R S : Row p 3}

def Layout (R S : Row p 3) (a : ℕ) : Prop :=
  ∀ i j : Fin 3, ((R.cell i).hi < (S.cell j).lo ↔ digit (west a) i.val ≤ j.val) ∧
    ((S.cell j).hi < (R.cell i).lo ↔ digit (east a) j.val ≤ i.val)

def trio (x y z : Fin 4) (i : Fin 3) :=
  if i = 0 then x.val else if i = 1 then y.val else z.val

set_option maxHeartbeats 3000000 in
theorem words_table : ∀ x y z : Fin 4,
    x ≤ y → y ≤ z → 0 < z.val → x.val < 3 →
    ∃ a : Fin 9, (∀ i : Fin 3, digit (west a.val) i.val = trio x y z i) ∨
      (∀ i : Fin 3, digit (west a.val) i.val = 3-trio x y z i.rev) := by
  decide +kernel

theorem opposite : ∀ (a : Fin 9) (i j : Fin 3),
    (digit (east a.val) j.val ≤ i.val ↔ j.val < digit (west a.val) i.val) := by
  decide +kernel

theorem Tracks.layout (h : Tracks R q) (k : Tracks S r) (hn : ¬ Together p q r)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ a : Fin 9, Layout R S a.val ∨ Layout R.flip S.flip a.val := by
  have available (i : Fin 3) : ∃ j : Fin 4, S.Free j (R.cell i).lo := by
    apply ExistsUnique.exists
    refine S.classify ((R.cell i).le.trans (R.cell i).bound) ?_
    rintro ⟨j,hj,hj'⟩
    have := (R.cell i).le
    have := h.separate k hn i j
    omega
  choose g hg using available
  have rel (i j : Fin 3) :
      ((R.cell i).hi < (S.cell j).lo ↔ (g i).val ≤ j.val) ∧
      ((S.cell j).hi < (R.cell i).lo ↔ j.val < (g i).val) := by
    have := (hg i).2 j
    have := h.separate k hn i j
    have := (R.cell i).le
    have := (S.cell j).le
    omega
  have mono : Monotone g := by
    intro i j hij
    by_contra! hgt
    let l : Fin 3 := ⟨(g j).val,by omega⟩
    have hs := ((rel j l).1).mpr le_rfl
    have ht := ((rel i l).2).mpr hgt
    have hlt : i < j := hij.lt_of_ne (by rintro rfl;omega)
    have := R.sep _ _ hlt
    have := (R.cell j).le
    have := (R.cell i).le
    have := (S.cell l).le
    omega
  obtain ⟨h2,h0⟩ := h.overlap k hn hp hq hr
  have hx : (g 0).val < 3 := Nat.lt_succ_of_le ((rel 0 2).1.mp h0)
  have hz : 0 < (g 2).val := (rel 2 0).2.mp h2
  obtain ⟨a,ha⟩ := words_table (g 0) (g 1) (g 2)
    (mono (by decide)) (mono (by decide)) hz hx
  have tr (i : Fin 3) : trio (g 0) (g 1) (g 2) i = (g i).val := by fin_cases i <;> rfl
  refine ⟨a,?_⟩
  rcases ha with inc|dec
  · left
    intro i j
    rw [opposite a i j,inc,tr]
    exact rel i j
  · right
    intro i j
    rw [opposite a i j,dec,tr]
    have hh := rel i.rev j.rev
    have := (R.cell i.rev).le
    have := (R.cell i.rev).bound
    have := (S.cell j.rev).le
    have := (S.cell j.rev).bound
    have hv : j.rev.val = 2-j.val := by fin_cases j <;> rfl
    simp only [Row.flip,Section.flip]
    omega

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

def Alike (p : G.Walk a b) (q : G.Walk c d) : Prop := Same p q ∨ Same p q.reverse
theorem Alike.symm (h : Alike p q) : Alike q p := by
  rcases h with h|h
  · exact .inl h.symm
  · exact .inr (by simpa using h.symm.rev)
theorem Alike.trans (h : Alike p q) (k : Alike q r) : Alike p r := by
  rcases h with h|h <;> rcases k with k|k
  · exact .inl (h.trans k)
  · exact .inr (h.trans k)
  · exact .inr (h.trans k.rev)
  · exact .inl (by simpa using h.trans k.rev)
theorem Alike.mem (h : Alike p q) (x : V) : x ∈ p.support ↔ x ∈ q.support := by
  rcases h with h|h
  · exact h.mem x
  · simpa using h.mem x

variable {R : Row p 3} {S : Row q 3} {T : Row r 3}
def Matched (R : Row p 3) (S : Row q 3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i, Alike (R.cell i).path (S.cell (σ i)).path

theorem Matched.symm (h : Matched R S) : Matched S R := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ.symm,fun i => ?_⟩
  have hi := hσ (σ.symm i)
  rw [σ.apply_symm_apply] at hi
  exact hi.symm

theorem Matched.trans (h : Matched R S) (k : Matched S T) : Matched R T := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨τ,hτ⟩ := k
  exact ⟨σ.trans τ,fun i => (hσ i).trans (hτ _)⟩

theorem self_match (R : Row p 3) : Matched R R :=
  ⟨Equiv.refl _,fun _ => .inl ⟨rfl,rfl,rfl⟩⟩

theorem flip_match (R : Row p 3) : Matched R.flip R :=
  ⟨⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩,fun i => .inr (R.cell i.rev).flip_path⟩

theorem pair_match (hp : p.IsPath) (hq : q.IsPath) (h : width p q = 3) :
    Matched (pairRow hp h) (pairRow hq (width_flip.trans h)) :=
  ⟨matePerm hp hq h,paired_at hp hq h⟩

def Encoding (R : Row p 3) (S : Row q 3) (t : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i, digit (perm (t/8)) i.val = (σ i).val ∧
    if t.testBit (2-i.val) then Same (R.cell (σ i)).path (S.cell i).path.reverse
    else Same (R.cell (σ i)).path (S.cell i).path

theorem perm_table :
    ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    ∃ b : Fin 6, digit (perm b.val) 0 = x.val ∧ digit (perm b.val) 1 = y.val ∧
      digit (perm b.val) 2 = z.val := by decide +kernel

theorem sign_table :
    ∀ x y z : Bool, ∃ b : Fin 8,
      b.val.testBit 2 = x ∧ b.val.testBit 1 = y ∧ b.val.testBit 0 = z := by decide +kernel

theorem Matched.encode (h : Matched R S) : ∃ t : Fin 48, Encoding R S t.val := by
  obtain ⟨σ,hσ⟩ := h.symm
  let d (i : Fin 3) := decide (¬ Same (R.cell (σ i)).path (S.cell i).path)
  obtain ⟨u,h0,h1,h2⟩ := perm_table (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  obtain ⟨v,s0,s1,s2⟩ := sign_table (d 0) (d 1) (d 2)
  let t : Fin 48 := ⟨u.val*8+v.val,by omega⟩
  have div : t.val/8 = u.val := by dsimp [t];omega
  have tbit : ∀ (m : Fin 6) (n : Fin 8) (i : Fin 3),
      (m.val*8+n.val).testBit (2-i.val) = n.val.testBit (2-i.val) := by decide +kernel
  have signs (i : Fin 3) : t.val.testBit (2-i.val) = d i := by
    refine (tbit u v i).trans ?_
    fin_cases i
    · exact s0
    · exact s1
    · exact s2
  refine ⟨t,σ,fun i => ⟨?_,?_⟩⟩
  · rw [div]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rw [signs]
    split
    · rename_i hi
      exact (hσ i).symm.resolve_left (of_decide_eq_true hi)
    · rename_i hi
      simpa [d] using hi

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

structure Axis (p : G.Walk a b) where
  left : Row p 3
  right : Row p 3
  word : Fin 9
  order : Layout left right word.val

theorem orient_axis (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p r q) (hl : width p r = 3) (hk : width p q = 3) :
    ∃ a' b' : V, ∃ p' : G.Walk a' b', ∃ X : Axis p',
      Alike p' p ∧ Tracks X.left r ∧ Tracks X.right q ∧
      Matched X.left (pairRow hp.1 hl) ∧ Matched X.right (pairRow hp.1 hk) := by
  have h := tracks_pair hp.1 hl
  have k := tracks_pair hp.1 hk
  obtain ⟨a,hA|hA⟩ := h.layout k hn hp hr hq
  · exact ⟨_,_,p,⟨_,_,a,hA⟩,.inl ⟨rfl,rfl,rfl⟩,h,k,self_match _,self_match _⟩
  · exact ⟨_,_,p.reverse,⟨_,_,a,hA⟩,.inr ⟨rfl,rfl,rfl⟩,h.flip,k.flip,flip_match _,flip_match _⟩

theorem Alike.longest (h : Alike p q) (hq : IsLongestPath q) : IsLongestPath p := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · rw [show p = q from h]
    exact hq
  · rw [show p = q.reverse from h]
    exact longest_rev hq

theorem Tracks.change {R : Row p 3} (h : Tracks R q) (k : Alike r q) : Tracks R r :=
  ⟨fun x hx hy => h.cover x hx ((k.mem x).mp hy),
    fun i x hx => (k.mem x).mpr (h.shared i hx)⟩

structure Frame (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f) where
  X : Axis p
  Y : Axis q
  Z : Axis r
  t : Fin 48
  u : Fin 48
  v : Fin 48
  xL : Tracks X.left r
  xR : Tracks X.right q
  yL : Tracks Y.left p
  yR : Tracks Y.right r
  zL : Tracks Z.left q
  zR : Tracks Z.right p
  xy : Encoding X.right Y.left t.val
  yz : Encoding Y.right Z.left u.val
  zx : Encoding Z.right X.left v.val

def Frame.cycle (D : Frame p q r) : Frame q r p where
  X := D.Y
  Y := D.Z
  Z := D.X
  t := D.u
  u := D.v
  v := D.t
  xL := D.yL
  xR := D.yR
  yL := D.zL
  yR := D.zR
  zL := D.xL
  zR := D.xR
  xy := D.yz
  yz := D.zx
  zx := D.xy

theorem framed (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (hpq : width p q = 3) (hqr : width q r = 3) (hrp : width r p = 3) :
    ∃ a' b' c' d' e' f' : V, ∃ p' : G.Walk a' b', ∃ q' : G.Walk c' d', ∃ r' : G.Walk e' f',
      Alike p' p ∧ Alike q' q ∧ Alike r' r ∧ Nonempty (Frame p' q' r') := by
  obtain ⟨a',b',p',X,hp',xl,xr,xml,xmr⟩ := orient_axis hp hq hr
    (by rintro ⟨x,h₁,h₂,h₃⟩;exact hn ⟨x,h₁,h₃,h₂⟩) (width_flip.trans hrp) hpq
  obtain ⟨c',d',q',Y,hq',yl,yr,yml,ymr⟩ := orient_axis hq hr hp
    (by rintro ⟨x,h₁,h₂,h₃⟩;exact hn ⟨x,h₂,h₁,h₃⟩) (width_flip.trans hpq) hqr
  obtain ⟨e',f',r',Z,hr',zl,zr,zml,zmr⟩ := orient_axis hr hp hq
    (by rintro ⟨x,h₁,h₂,h₃⟩;exact hn ⟨x,h₃,h₂,h₁⟩) (width_flip.trans hqr) hrp
  obtain ⟨t,ht⟩ := ((xmr.trans (pair_match hp.1 hq.1 hpq)).trans yml.symm).encode
  obtain ⟨u,hu⟩ := ((ymr.trans (pair_match hq.1 hr.1 hqr)).trans zml.symm).encode
  obtain ⟨v,hv⟩ := ((zmr.trans (pair_match hr.1 hp.1 hrp)).trans xml.symm).encode
  exact ⟨_,_,_,_,_,_,p',q',r',hp',hq',hr',⟨⟨X,Y,Z,t,u,v,xl.change hr',xr.change hq',
    yl.change hp',yr.change hr',zl.change hq',zr.change hp',ht,hu,hv⟩⟩⟩

end RankSeven.Segments
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

theorem Row.before {n : ℕ} (R : Row p n) (i : Fin n) (j : Fin (n+1)) (h : i.val < j.val) :
    (R.cell i).hi ≤ R.start j := by
  rw [start,dif_pos (by omega)]
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hh : i ≤ k := by rw [Fin.le_def];dsimp [k];omega
  rcases hh.eq_or_lt with he|hl
  · exact (congrArg (fun a => (R.cell a).hi) he).le
  · exact (R.sep _ _ hl).le.trans (R.cell k).le

theorem Row.after {n : ℕ} (R : Row p n) (i : Fin n) (j : Fin (n+1)) (h : j.val ≤ i.val) :
    R.finish j ≤ (R.cell i).lo := by
  rw [finish,dif_pos (by omega)]
  let k : Fin n := ⟨j.val,by omega⟩
  have hh : k ≤ i := h
  rcases hh.eq_or_lt with he|hl
  · exact (congrArg (fun a => (R.cell a).lo) he).le
  · exact (R.cell k).le.trans (R.sep _ _ hl).le

theorem Row.free_of_gap {n : ℕ} {R : Row p n} {j : Fin (n+1)} {k : ℕ}
    (l : (R.gap j).lo ≤ k) (u : k ≤ (R.gap j).hi) (hx : ¬ R.On k) :
    R.Free j k := by
  refine ⟨u.trans (R.gap j).bound,fun i => ⟨?_,?_⟩⟩
  · intro hi
    have h := (R.before i j hi).trans l
    exact h.eq_or_lt.resolve_left fun e => hx ⟨i,e ▸ (R.cell i).le,e.ge⟩
  · intro hi
    have h := u.trans (R.after i j hi)
    exact h.eq_or_lt.resolve_left fun e => hx ⟨i,e.ge,e.symm ▸ (R.cell i).le⟩

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

theorem Paired.gap_rec (h : Paired R S) (hp : p.IsPath)
    {x : V} (hx : x ∉ q.support) {j : Fin 3} (hy : x ∈ (R.gap j).path.support) :
    Visit R x j.val := by
  obtain ⟨k,l,u,rfl⟩ := (R.gap j).mem.mp hy
  have hk := u.trans (R.gap j).bound
  obtain ⟨_,hf,_⟩ := h.locate hp hk hx
  exact ⟨j,rfl,k,Row.free_of_gap l u hf.not_on,rfl⟩

def OnGap (R : Row p 2) (S : Row q 2) (j : Fin 3) (b : Bool) (x : V) : Prop :=
  if b then x ∈ (S.gap j).path.support else x ∈ (R.gap j).path.support

theorem gap_rec_iff (h : Paired R S) (hp : p.IsPath) (hq : q.IsPath)
    (hn : ¬ Together p q r) (z : ℕ) (j : Fin 3) (b : Bool) :
    OnGap R S j b (r.getVert z) ↔ diary R S r z = some (j.val,b) := by
  constructor
  · intro hv
    apply record_of hp hq hn
    cases b
    · change r.getVert z ∈ (R.gap j).path.support at hv
      have hx := (R.gap j).subset hv
      exact h.gap_rec hp (fun hy => hn ⟨_,hx,hy,r.getVert_mem_support z⟩) hv
    · change r.getVert z ∈ (S.gap j).path.support at hv
      have hx := (S.gap j).subset hv
      exact h.swap.gap_rec hq (fun hy => hn ⟨_,hy,hx,r.getVert_mem_support z⟩) hv
  · intro hv
    have hw := read_record hv
    cases b
    · exact (show Visit R (r.getVert z) j.val from hw).gap j.isLt
    · exact (show Visit S (r.getVert z) j.val from hw).gap j.isLt

structure Bridge (R : Row p 2) (S : Row q 2) (r : G.Walk e f) (t : ℕ) where
  x : ℕ
  y : ℕ
  i : Fin 3
  j : Fin 3
  src : Bool
  choice : ℕ → Bool
  lt : x < y
  bound : y ≤ r.length
  fromGap : OnGap R S i src (r.getVert x)
  toGap : OnGap R S j (!src) (r.getVert y)
  region : Two.region t i.val = Two.region t j.val
  clear : ∀ z, x < z → z < y → ∀ k : Fin 3, ∀ b : Bool,
    OnGap R S k b (r.getVert z) →
    b ≠ choice (Two.region t k.val) ∧ Two.region t k.val ≠ Two.region t i.val
  certificate : Two.check t i.val j.val (Two.route t i.val j.val) = true

theorem bridge_exists [Fintype V] (hg : G.Connected)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (h : Paired R S) (hs : Signs R S t) :
    Nonempty (Bridge R S r t) := by
  obtain ⟨x,y,i,j,b,c,hx,hy,hi,hj,hreg,h₁,h₂,hw⟩ := Two.minimal hs.size
    diary_small (force hg hp hq hr hn h hs)
  let I : Fin 3 := ⟨i,diary_small _ _ _ hi⟩
  let J : Fin 3 := ⟨j,diary_small _ _ _ hj⟩
  refine ⟨⟨x,y,I,J,b,c,hx,hy,(gap_rec_iff h hp.1 hq.1 hn x I _).mpr hi,
    (gap_rec_iff h hp.1 hq.1 hn y J _).mpr hj,hreg,?_,hw⟩⟩
  intro z hz hz' k d hd
  have hv := (gap_rec_iff h hp.1 hq.1 hn z k d).mp hd
  exact ⟨fun he => h₁ z hz hz' ⟨_,he ▸ hv⟩,h₂ z _ _ hz hz' hv⟩

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {x y z u v : V}

theorem three {ref : G.Walk u v} (hp : IsLongestPath ref)
    {l : G.Walk a b} {w : G.Walk c d} {m : G.Walk e f}
    (hl : l.IsPath) (hw : w.IsPath) (hm : m.IsPath)
    (bc : b = c) (de : d = e)
    (first : ∀ X ∈ w.support, X ∈ l.support → X = c)
    (last : ∀ X ∈ w.support, X ∈ m.support → X = d)
    (dis : ∀ X ∈ l.support, X ∉ m.support) :
    l.length + w.length + m.length ≤ ref.length := by
  subst c e
  have hlw := join_at hl hw (fun X h k => first X k h)
  have h := join_at hlw hm (by
    intro X hx hy
    rcases (mem_support_append_iff _ _).mp hx with h|h
    · exact (dis X h hy).elim
    · exact last X h hy)
  simpa only [length_append] using hp.2 _ _ _ h

theorem four {ref : G.Walk u v} (hp : IsLongestPath ref)
    {l : G.Walk a b} {w : G.Walk c d} {m : G.Walk e f} {s : G.Walk x y}
    (hl : l.IsPath) (hw : w.IsPath) (hm : m.IsPath) (hs : s.IsPath)
    (bc : b = c) (de : d = e) (fx : f = x)
    (first : ∀ X ∈ w.support, X ∈ l.support → X = c)
    (last : ∀ X ∈ w.support, X ∈ m.support → X = d)
    (touch : ∀ X ∈ m.support, X ∈ s.support → X = f)
    (lm : ∀ X ∈ l.support, X ∉ m.support)
    (ls : ∀ X ∈ l.support, X ∉ s.support)
    (ws : ∀ X ∈ w.support, X ∉ s.support) :
    l.length + w.length + m.length + s.length ≤ ref.length := by
  subst c e x
  have hlw := join_at hl hw (fun X h k => first X k h)
  have hlwm := join_at hlw hm (by
    intro X hx hy
    rcases (mem_support_append_iff _ _).mp hx with h|h
    · exact (lm X h hy).elim
    · exact last X h hy)
  have h := join_at hlwm hs (by
    intro X hx hy
    rcases (mem_support_append_iff _ _).mp hx with h|h
    · rcases (mem_support_append_iff _ _).mp h with h|h
      · exact (ls X h hy).elim
      · exact (ws X h hy).elim
    · exact touch X h hy)
  simpa only [length_append] using hp.2 _ _ _ h

structure Cut (p : G.Walk a b) (q : G.Walk c d) (w : G.Walk e f) (i j : ℕ) : Prop where
  hp : IsLongestPath p
  hq : IsLongestPath q
  path : w.IsPath
  pos : 0 < w.length
  bi : i ≤ p.length
  bj : j ≤ q.length
  x : p.getVert i = e
  y : q.getVert j = f
  left : ∀ X ∈ w.support, X ∈ p.support → X = e
  right : ∀ X ∈ w.support, X ∈ q.support → X = f

namespace Cut
variable {w : G.Walk e f} {i j : ℕ} (C : Cut p q w i j)

theorem swap : Cut p q w i j → Cut q p w.reverse j i := by
  intro h
  refine ⟨h.hq,h.hp,h.path.reverse,by rw [length_reverse];exact h.pos,
    h.bj,h.bi,h.y,h.x,?_,?_⟩
  · simpa only [support_reverse,List.mem_reverse] using
      (show ∀ X ∈ w.support, X ∈ q.support → X = f from h.right)
  · simpa only [support_reverse,List.mem_reverse] using
      (show ∀ X ∈ w.support, X ∈ p.support → X = e from h.left)

def Level (p : G.Walk a b) (q : G.Walk c d) (i j : ℕ) : Prop :=
  ∀ k ≤ p.length, ∀ l ≤ q.length, p.getVert k = q.getVert l →
    (k < i ∧ l < j) ∨ (i < k ∧ j < l)

include C
theorem bound_level (h : Level p q i j) : i + w.length + (q.length-j) ≤ p.length := by
  let L : Section p := ⟨0,i,by omega,C.bi⟩
  let M : Section q := ⟨j,q.length,C.bj,le_rfl⟩
  have key : L.path.length + w.length + M.path.length ≤ p.length := by
    apply three C.hp (L.simple C.hp.1) C.path (M.simple C.hq.1) C.x C.y.symm
      (fun X hx hy => C.left X hx (L.subset hy))
      (fun X hx hy => C.right X hx (M.subset hy))
    intro X hx hy
    obtain ⟨k,_,hk,rfl⟩ := L.mem.mp hx
    obtain ⟨l,hl,hl',he⟩ := M.mem.mp hy
    have := h k (hk.trans L.bound) l hl' he.symm
    change k ≤ i at hk
    change j ≤ l at hl
    omega
  simpa only [Section.length,L,M,Nat.sub_zero] using key

theorem impossible_level (h : Level p q i j) : False := by
  have h₁ := C.bound_level h
  have h₂ := C.swap.bound_level (by
    intro l hl k hk he
    have := h k hk l hl he.symm
    omega)
  rw [length_reverse] at h₂
  have := C.pos
  have := C.bi
  have := C.bj
  omega
end Cut
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

namespace Cut
variable {w : G.Walk e f} {i j : ℕ} (C : Cut p q w i j)

def Far (p : G.Walk a b) (q : G.Walk c d) (i j : ℕ) : Prop :=
  ∀ k ≤ p.length, ∀ l ≤ q.length, p.getVert k = q.getVert l → i < k ∧ l < j

def Across (p : G.Walk a b) (q : G.Walk c d) (i j s t : ℕ) : Prop :=
  ∀ k ≤ p.length, ∀ l ≤ q.length, p.getVert k = q.getVert l →
    (k < i ∧ l < t) ∨ (i < k ∧ k ≤ s ∧ t ≤ l ∧ l < j) ∨ (s < k ∧ j < l)

include C

theorem impossible_far (h : Far p q i j) : False := by
  have bj := C.bj
  have cut : Cut p q.reverse w i (q.length-j) := by
    refine ⟨C.hp,longest_rev C.hq,C.path,C.pos,C.bi,by rw [length_reverse];omega,C.x,?_,C.left,?_⟩
    · rw [getVert_reverse,Nat.sub_sub_self bj,C.y]
    · simpa using C.right
  apply cut.impossible_level
  intro k hk l hl he
  rw [length_reverse] at hl
  rw [getVert_reverse] at he
  have := h _ hk _ (Nat.sub_le _ _) he
  omega

theorem impossible_across {s t : ℕ} (his : i < s) (hsp : s ≤ p.length)
    (htj : t < j) (he : p.getVert s = q.getVert t) (h : Across p q i j s t) : False := by
  have bi := C.bi
  have bj := C.bj
  have hp := C.hp.1
  have hq := C.hq.1
  let A : Section p := ⟨0,i,by omega,bi⟩
  let B : Section p := ⟨i,s,his.le,hsp⟩
  let D : Section p := ⟨s,p.length,hsp,le_rfl⟩
  let U : Section q := ⟨0,t,by omega,by omega⟩
  let M : Section q := ⟨t,j,htj.le,bj⟩
  let W : Section q := ⟨j,q.length,bj,le_rfl⟩
  have H₁ : A.path.length+w.length+M.path.reverse.length+D.path.length ≤ p.length := by
    apply four C.hp (A.simple hp) C.path (M.simple hq).reverse (D.simple hp)
      C.x C.y.symm he.symm (fun x hx hy => C.left x hx (A.subset hy))
      (fun x hx hy => C.right x hx (M.subset (by simpa using hy)))
    · intro x hx hy
      obtain ⟨k,hk,hk',rfl⟩ := D.mem.mp hy
      obtain ⟨l,hl,hl',hkl⟩ := M.mem.mp (by simpa using hx)
      have := h k hk' l (hl'.trans bj) hkl.symm
      change s ≤ k at hk
      change t ≤ l at hl
      change l ≤ j at hl'
      have eq : k = s := by omega
      exact (congrArg p.getVert eq).trans he
    · intro x hx hy
      obtain ⟨k,_,hk,rfl⟩ := A.mem.mp hx
      obtain ⟨l,hl,hl',hkl⟩ := M.mem.mp (by simpa using hy)
      have := h k (hk.trans bi) l (hl'.trans bj) hkl.symm
      change k ≤ i at hk
      change t ≤ l at hl
      omega
    · intro x hx hy
      obtain ⟨k,_,hk,rfl⟩ := A.mem.mp hx
      obtain ⟨l,hl,hl',hkl⟩ := D.mem.mp hy
      have := at_inj hp hl' (hk.trans bi) hkl
      change k ≤ i at hk
      change s ≤ l at hl
      omega
    · intro x hx hy
      have hh := C.left x hx (D.subset hy)
      obtain ⟨k,hk,hk',rfl⟩ := D.mem.mp hy
      have := at_inj hp hk' bi (hh.trans C.x.symm)
      change s ≤ k at hk
      omega
  have H₂ : W.path.reverse.length+w.reverse.length+B.path.length+U.path.reverse.length ≤
      q.length := by
    apply four C.hq (W.simple hq).reverse C.path.reverse (B.simple hp) (U.simple hq).reverse
      C.y C.x.symm he (fun x hx hy => C.swap.left x hx (W.subset (by simpa using hy)))
      (fun x hx hy => C.swap.right x hx (B.subset hy))
    · intro x hx hy
      obtain ⟨k,hk,hk',rfl⟩ := B.mem.mp hx
      obtain ⟨l,_,hl,hkl⟩ := U.mem.mp (by simpa using hy)
      have := h k (hk'.trans hsp) l (hl.trans U.bound) hkl.symm
      change i ≤ k at hk
      change k ≤ s at hk'
      change l ≤ t at hl
      have eq : l = t := by omega
      exact hkl.symm.trans ((congrArg q.getVert eq).trans he.symm)
    · intro x hx hy
      obtain ⟨k,hk,hk',rfl⟩ := B.mem.mp hy
      obtain ⟨l,hl,hl',hkl⟩ := W.mem.mp (by simpa using hx)
      have := h k (hk'.trans hsp) l hl' hkl.symm
      change i ≤ k at hk
      change k ≤ s at hk'
      change j ≤ l at hl
      omega
    · intro x hx hy
      obtain ⟨k,hk,hk',rfl⟩ := W.mem.mp (by simpa using hx)
      obtain ⟨l,_,hl,hkl⟩ := U.mem.mp (by simpa using hy)
      have := at_inj hq (hl.trans U.bound) hk' hkl
      change j ≤ k at hk
      change l ≤ t at hl
      omega
    · intro x hx hy
      have hv : x ∈ U.path.support := by simpa using hy
      have hh := C.swap.left x hx (U.subset hv)
      obtain ⟨l,_,hl,rfl⟩ := U.mem.mp hv
      have := at_inj hq (hl.trans U.bound) bj (hh.trans C.y.symm)
      change l ≤ t at hl
      omega
  simp only [length_reverse,Section.length,A,M,D,W,B,U] at H₁ H₂
  have := C.pos
  omega

end Cut
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

theorem Signs.swap (hs : Signs R S t) : Signs S R t := by
  refine ⟨hs.size,fun i h => (hs.forward i h).symm,?_⟩
  intro i h
  simpa using (hs.backward i h).symm.rev

theorem gap_switch (R : Row p 2) (S : Row q 2) (k : Fin 3) (b : Bool) (x : V) :
    OnGap S R k b x ↔ OnGap R S k (!b) x := by cases b <;> rfl

def Bridge.switch (B : Bridge R S r t) : Bridge S R r t where
  x := B.x
  y := B.y
  i := B.i
  j := B.j
  src := !B.src
  choice n := !B.choice n
  lt := B.lt
  bound := B.bound
  fromGap := (gap_switch ..).mpr (by simpa using B.fromGap)
  toGap := (gap_switch ..).mpr (by simpa using B.toGap)
  region := B.region
  clear := by
    intro z hz hz' k b hb
    obtain ⟨h1,h2⟩ := B.clear z hz hz' k (!b) ((gap_switch ..).mp hb)
    exact ⟨fun e => h1 (by simp [e]),h2⟩
  certificate := B.certificate

structure Ready (R : Row p 2) (S : Row q 2) (w : G.Walk e f) (t : ℕ) where
  I : Fin 3
  J : Fin 3
  u : ℕ
  v : ℕ
  choice : ℕ → Bool
  path : w.IsPath
  pos : 0 < w.length
  reg : Two.region t I.val = Two.region t J.val
  lu : R.Free I u
  rv : S.Free J v
  start : p.getVert u = e
  finish : q.getVert v = f
  left : ∀ k ≤ p.length, p.getVert k ∈ w.support →
    (active R t k = Two.region t I.val ∨ choice (active R t k) = false) → k = u
  right : ∀ k ≤ q.length, q.getVert k ∈ w.support →
    (active S t k = Two.region t J.val ∨ choice (active S t k) = true) → k = v

def Ready.swap {w : G.Walk e f} (D : Ready R S w t) : Ready S R w.reverse t where
  I := D.J
  J := D.I
  u := D.v
  v := D.u
  choice n := !D.choice n
  path := D.path.reverse
  pos := by rw [length_reverse];exact D.pos
  reg := D.reg.symm
  lu := D.rv
  rv := D.lu
  start := D.finish
  finish := D.start
  left := by
    intro k hk hv h
    exact D.right k hk (by simpa using hv) (by simpa using h)
  right := by
    intro k hk hv h
    exact D.left k hk (by simpa using hv) (by simpa using h)

theorem Bridge.ready (B : Bridge R S r t) (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (h : Paired R S) (hn : ¬ Together p q r) (hb : B.src = false) :
    Nonempty (Ready R S (slice r B.lt.le) t) := by
  have left : r.getVert B.x ∈ (R.gap B.i).path.support := by
    simpa [OnGap,hb] using B.fromGap
  have right : r.getVert B.y ∈ (S.gap B.j).path.support := by
    simpa [OnGap,hb] using B.toGap
  have xl := (R.gap B.i).subset left
  have yr := (S.gap B.j).subset right
  have notx : r.getVert B.x ∉ q.support := fun hx => hn ⟨_,xl,hx,r.getVert_mem_support _⟩
  have noty : r.getVert B.y ∉ p.support := fun hy => hn ⟨_,hy,yr,r.getVert_mem_support _⟩
  obtain ⟨i,hi,u,hu,eu⟩ := h.gap_rec hp notx left
  obtain ⟨j,hj,v,hv,ev⟩ := h.swap.gap_rec hq noty right
  have e1 : i = B.i := Fin.ext hi
  have e2 : j = B.j := Fin.ext hj
  subst i j
  refine ⟨⟨B.i,B.j,u,v,B.choice,slice_simple hr _,
    by rw [slice_length _ B.bound];exact Nat.sub_pos_of_lt B.lt,B.region,hu,hv,eu,ev,?_,?_⟩⟩
  · intro k hk hk' hh
    obtain ⟨z,hz,hz',he⟩ := (slice_mem _ B.bound).mp hk'
    rcases hz.eq_or_lt with eq|hz
    · subst z
      exact at_inj hp hk hu.1 (he.symm.trans eu.symm)
    rcases hz'.eq_or_lt with eq|hz'
    · subst z
      exact (noty (he.symm ▸ p.getVert_mem_support k)).elim
    have nh : p.getVert k ∉ q.support := fun hqk =>
      hn ⟨_,p.getVert_mem_support k,hqk,he ▸ r.getVert_mem_support z⟩
    obtain ⟨m,hm,_⟩ := h.locate hp hk nh
    have gap : OnGap R S m false (r.getVert z) :=
      (R.gap m).mem.mpr ⟨k,hm.belongs.1,hm.belongs.2,he.symm⟩
    obtain ⟨hc,hd⟩ := B.clear z hz hz' m false gap
    rw [active_free hm] at hh
    exact (hh.elim hd (fun eq => hc eq.symm)).elim
  · intro k hk hk' hh
    obtain ⟨z,hz,hz',he⟩ := (slice_mem _ B.bound).mp hk'
    rcases hz'.eq_or_lt with eq|hz'
    · subst z
      exact at_inj hq hk hv.1 (he.symm.trans ev.symm)
    rcases hz.eq_or_lt with eq|hz
    · subst z
      exact (notx (he.symm ▸ q.getVert_mem_support k)).elim
    have nh : q.getVert k ∉ p.support := fun hpk =>
      hn ⟨_,hpk,q.getVert_mem_support k,he ▸ r.getVert_mem_support z⟩
    obtain ⟨m,hm,_⟩ := h.swap.locate hq hk nh
    have gap : OnGap R S m true (r.getVert z) :=
      (S.gap m).mem.mpr ⟨k,hm.belongs.1,hm.belongs.2,he.symm⟩
    obtain ⟨hc,hd⟩ := B.clear z hz hz' m true gap
    rw [active_free hm,← B.region] at hh
    exact (hh.elim hd (fun eq => hc eq.symm)).elim

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

namespace Ready
variable {w : G.Walk e f} (D : Ready R S w t) {x y z z' : V}

def pick (b : Bool) (a : ℕ) := if a = Two.region t D.I.val then b else D.choice a

def F (b : Bool) := mix R q t (D.pick b)

theorem takeP {k : ℕ} (hk : active R t k = Two.region t D.I.val) :
    D.F false k = p.getVert k := by simp [F,mix,pick,hk]

theorem takeQ {k : ℕ} (hk : active R t k = Two.region t D.I.val) :
    D.F true k = q.getVert k := by simp [F,mix,pick,hk]

theorem safe (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p) (hq : IsLongestPath q)
    (b : Bool) (k : ℕ) (hk : k ≤ p.length) (hx : D.F b k ∈ w.support) :
    D.F b k = if b then f else e := by
  have hqk := hk.trans (longest_eq hp hq).le
  have eq := hs.agree h hp hq k
  by_cases he : active R t k = Two.region t D.I.val
  · cases b
    · rw [D.takeP he] at hx ⊢
      have := D.left k hk hx (.inl he)
      subst k
      exact D.start
    · rw [D.takeQ he] at hx ⊢
      have := D.right k hqk hx (.inl (eq.symm.trans (he.trans D.reg)))
      subst k
      exact D.finish
  · have hu : active R t D.u = Two.region t D.I.val := active_free D.lu
    have hv : active S t D.v = Two.region t D.J.val := active_free D.rv
    unfold F mix pick at hx
    rw [if_neg he] at hx
    split at hx
    · rename_i hh
      have heq := D.right k hqk hx (.inr (eq ▸ hh))
      subst k
      exact (he (eq.trans (hv.trans D.reg.symm))).elim
    · rename_i hh
      have heq := D.left k hk hx (.inr (Bool.eq_false_iff.mpr hh))
      subst k
      exact (he hu).elim

theorem matchPos (h : Paired R S) (hp : p.IsPath) (hq : q.IsPath)
    {k l : ℕ} (hk : k ≤ p.length) (hl : l ≤ q.length) (he : p.getVert k = q.getVert l) :
    ∃ m : Fin 2, (R.cell m).lo ≤ k ∧ k ≤ (R.cell m).hi ∧ (S.cell m).lo ≤ l ∧ l ≤ (S.cell m).hi := by
  obtain ⟨m,hm⟩ := h.covers _ (p.getVert_mem_support k) (he.symm ▸ q.getVert_mem_support l)
  have hm' := (h.mem m _).mp hm
  rw [he] at hm'
  obtain ⟨u,h₁,h₂,eu⟩ := (R.cell m).mem.mp hm
  obtain ⟨v,h₃,h₄,ev⟩ := (S.cell m).mem.mp hm'
  have := at_inj hp (h₂.trans (R.cell m).bound) hk eu
  have := at_inj hq (h₄.trans (S.cell m).bound) hl ev
  exact ⟨m,by omega,by omega,by omega,by omega⟩

def Related (k l : ℕ) :=
  (∃ m : Fin 2, (R.cell m).lo ≤ k ∧ k ≤ (R.cell m).hi ∧
    (S.cell m).lo ≤ l ∧ l ≤ (S.cell m).hi) ∨
  (k = l ∧ active R t k ≠ Two.region t D.I.val)

theorem related (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p) (hq : IsLongestPath q)
    {k l : ℕ} (hk : k ≤ p.length) (hl : l ≤ p.length) (he : D.F false k = D.F true l) :
    D.Related k l := by
  have hk' := hk.trans (longest_eq hp hq).le
  have hl' := hl.trans (longest_eq hp hq).le
  unfold F mix at he
  split_ifs at he with h1 h2 h3
  · exact .inr ⟨at_inj hq.1 hk' hl' he,fun e => by simp [pick,e] at h1⟩
  · have eq := h.sameRegion (t := t) hp.1 hq.1 hl hk' he.symm
    rw [← hs.agree h hp hq] at eq
    rw [eq] at h2
    unfold pick at h1 h2
    split at h1
    · contradiction
    · rename_i hh
      rw [if_neg hh] at h2
      contradiction
  · exact .inl (matchPos h hp.1 hq.1 hk hl' he)
  · exact .inr ⟨at_inj hp.1 hk hl he,fun e => by
      have := at_inj hp.1 hk hl he
      subst l
      simp [pick,e] at h3⟩

structure Blend (P : G.Walk x y) (Q : G.Walk z z') : Prop where
  cut : Cut P Q w D.u D.v
  sameP : P.length = p.length
  sameQ : Q.length = q.length
  onP : ∀ k ≤ p.length, P.getVert k = D.F false k
  onQ : ∀ k ≤ p.length, Q.getVert k = D.F true k
  common : ∀ k ≤ P.length, ∀ l ≤ Q.length, P.getVert k = Q.getVert l → D.Related k l

theorem blend (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p) (hq : IsLongestPath q) :
    ∃ x y z z' : V, ∃ P : G.Walk x y, ∃ Q : G.Walk z z', D.Blend P Q := by
  obtain ⟨P,hP,gP⟩ := hybrid hs h hp hq (D.pick false)
  obtain ⟨Q,hQ,gQ⟩ := hybrid hs h hp hq (D.pick true)
  have lp := (gP 0 (by omega)).2
  have lq := (gQ 0 (by omega)).2
  have len := longest_eq hp hq
  have hu := D.lu.1
  have hv := D.rv.1
  refine ⟨_,_,_,_,P,Q,⟨hP,hQ,D.path,D.pos,by omega,by omega,?_,?_,?_,?_⟩,
    lp,lq.trans len,fun k hk => (gP k hk).1,fun k hk => (gQ k hk).1,?_⟩
  · exact ((gP D.u hu).1.trans (D.takeP (active_free D.lu))).trans D.start
  · have ht := (hs.agree h hp hq D.v).trans ((active_free (t := t) D.rv).trans D.reg.symm)
    exact ((gQ D.v (by omega)).1.trans (D.takeQ ht)).trans D.finish
  · intro X hx hy
    obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hy
    rw [(gP i (by omega)).1] at hx ⊢
    exact D.safe h hs hp hq false i (by omega) hx
  · intro X hx hy
    obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hy
    rw [(gQ i (by omega)).1] at hx ⊢
    exact D.safe h hs hp hq true i (by omega) hx
  · intro k hk l hl he
    rw [(gP k (by omega)).1,(gQ l (by omega)).1] at he
    exact D.related h hs hp hq (by omega) (by omega) he

end Ready
end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

namespace Ready
variable {w : G.Walk e f} (D : Ready R S w t) {x y z z' : V}

theorem active_mono (R : Row p 2) (t : ℕ) : Monotone (active R t) := by
  intro i j h
  unfold active
  apply Nat.add_le_add <;> split_ifs <;> simp_all <;> omega

theorem syncFree (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p)
    (hq : IsLongestPath q) :
    active R t D.u = Two.region t D.I.val ∧ active R t D.v = Two.region t D.I.val :=
  ⟨active_free D.lu,(hs.agree h hp hq _).trans ((active_free D.rv).trans D.reg.symm)⟩

theorem equal (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (eq : D.I = D.J) : False := by
  obtain ⟨_,_,_,_,P,Q,H⟩ := D.blend h hs hp hq
  apply H.cut.impossible_level
  intro k hk l hl he
  rcases H.common k hk l hl he with ⟨m,h₁,h₂,h₃,h₄⟩|⟨rfl,hne⟩
  · have := D.lu.2 m
    have := D.rv.2 m
    omega
  · obtain ⟨hu,hv⟩ := D.syncFree h hs hp hq
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact .inl ⟨lt_of_not_ge (fun hu' => hlt.not_ge (hu ▸ active_mono R t hu')),
        lt_of_not_ge (fun hv' => hlt.not_ge (hv ▸ active_mono R t hv'))⟩
    · exact .inr ⟨lt_of_not_ge (fun hu' => hlt.not_ge (hu ▸ active_mono R t hu')),
        lt_of_not_ge (fun hv' => hlt.not_ge (hv ▸ active_mono R t hv'))⟩

theorem far (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (hI : D.I.val = 0) (hJ : D.J.val = 2) : False := by
  obtain ⟨_,_,_,_,P,Q,H⟩ := D.blend h hs hp hq
  apply H.cut.impossible_far
  intro k hk l hl he
  rcases H.common k hk l hl he with ⟨m,h₁,h₂,h₃,h₄⟩|⟨rfl,hne⟩
  · have := D.lu.2 m
    have := D.rv.2 m
    omega
  · have eq := D.reg
    rw [hI,hJ] at eq
    have table : ∀ s : Fin 4, Two.region s.val 0 = Two.region s.val 2 → s.val = 3 := by decide +kernel
    have ht : t = 3 := table ⟨t,hs.size⟩ eq
    apply (hne _).elim
    rw [hI,ht]
    simp [active,Two.region,show (3 : ℕ).testBit 1 = true by decide]

theorem next (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (m : Fin 2) (hI : D.I.val = m.val) (hJ : D.J.val = m.val+1) :
    False := by
  have bit : t.testBit (1-m.val) = true := by
    have ht : ∀ (s : Fin 4) (k : Fin 2),
        Two.region s.val k.val = Two.region s.val (k.val+1) →
        s.val.testBit (1-k.val) = true := by decide +kernel
    exact ht ⟨t,hs.size⟩ m (by simpa only [hI,hJ] using D.reg)
  let i := (R.cell m).hi
  let j := (S.cell m).lo
  have eq : p.getVert i = q.getVert j := by
    obtain ⟨_,hb,_⟩ := hs.backward m bit
    exact hb
  have his : D.u < i := lt_of_lt_of_le ((D.lu.2 m).2 hI.le) (R.cell m).le
  have htj : j < D.v := lt_of_le_of_lt (S.cell m).le ((D.rv.2 m).1 (by omega))
  have hsp : i ≤ p.length := (R.cell m).bound
  have htq : j ≤ q.length := (S.cell m).le.trans (S.cell m).bound
  obtain ⟨hu,hv⟩ := D.syncFree h hs hp hq
  have hs' : active R t i = active R t j :=
    (h.sameRegion hp.1 hq.1 hsp htq eq).trans (hs.agree h hp hq j).symm
  have hi : active R t i = Two.region t D.I.val := by
    have := active_mono R t his.le
    have := active_mono R t htj.le
    omega
  have hj := hs'.symm.trans hi
  obtain ⟨_,_,_,_,P,Q,H⟩ := D.blend h hs hp hq
  have hPQ : P.getVert i = Q.getVert j := by
    rw [H.onP _ hsp,H.onQ _ (htq.trans (longest_eq hp hq).ge),D.takeP hi,D.takeQ hj,eq]
  apply H.cut.impossible_across his (hsp.trans H.sameP.ge) htj hPQ
  intro k hk l hl he
  rcases H.common k hk l hl he with ⟨n,h₁,h₂,h₃,h₄⟩|⟨rfl,hne⟩
  · have := D.lu.2 n
    have := D.rv.2 n
    unfold i j
    rcases lt_trichotomy n m with hlt|rfl|hlt
    · have := S.sep n m hlt
      omega
    · omega
    · have := R.sep m n hlt
      omega
  · rcases lt_or_gt_of_ne hne with hlt|hlt
    · left
      constructor
      · exact lt_of_not_ge (fun hu' => hlt.not_ge (hu ▸ active_mono R t hu'))
      · exact lt_of_not_ge (fun hv' => hlt.not_ge (hj ▸ active_mono R t hv'))
    · right
      right
      constructor
      · exact lt_of_not_ge (fun hu' => hlt.not_ge (hi ▸ active_mono R t hu'))
      · exact lt_of_not_ge (fun hv' => hlt.not_ge (hv ▸ active_mono R t hv'))

theorem ordered (h : Paired R S) (hs : Signs R S t) (hp : IsLongestPath p)
    (hq : IsLongestPath q) (le : D.I.val ≤ D.J.val) : False := by
  by_cases h₁ : D.I = D.J
  · exact D.equal h hs hp hq h₁
  by_cases h₂ : D.J.val = D.I.val+1
  · exact D.next h hs hp hq ⟨D.I.val,by omega⟩ rfl h₂
  exact D.far h hs hp hq (by omega) (by omega)

end Ready
end RankSeven.Segments
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

theorem rotate (hn : ¬ Together p q r) : ¬ Together q r p := by
  rintro ⟨x,h₁,h₂,h₃⟩
  exact hn ⟨x,h₃,h₁,h₂⟩

end RankSeven.Segments
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

open Routes

def Frame.Good (D : Frame p q r) : Prop :=
  Compatible D.X.word.val D.Y.word.val D.Z.word.val D.t.val D.u.val D.v.val

def Frame.Certificates (D : Frame p q r) : Prop :=
  (∀ w ∈ shifts D.t.val, pairOK D.t.val 16 w = true →
    balancedAt w D.X.word.val D.Y.word.val = true) ∧
  (∀ x < 3, ∀ y < 3, (contacts D.Z.word.val).testBit (x*3+y) = true →
    let d := position D.X.word.val D.Y.word.val D.u.val D.v.val x y
    pairOK D.t.val d (reconnect D.t.val d) ≠ true)

theorem Frame.good (D : Frame p q r) (h : D.Certificates) : D.Good := by
  have ha := D.X.word.isLt
  have hb := D.Y.word.isLt
  have hrow := List.all_eq_true.mp allLines _ (List.mem_range.mpr D.t.isLt)
  simp only [lineCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    List.any_eq_true,Bool.not_eq_true'] at hrow
  obtain ⟨⟨sw,br⟩,ba⟩ := hrow
  constructor
  · rcases ba (9*D.X.word.val+D.Y.word.val) (by omega) with ok|⟨j,hj,wrong⟩
    · exact ok
    · rw [show (9*D.X.word.val+D.Y.word.val)/9 = D.X.word.val by omega,
          show (9*D.X.word.val+D.Y.word.val)%9 = D.Y.word.val by omega,
          h.1 j hj (sw j hj)] at wrong
      contradiction
  intro x hx y hy hit
  have small (n i : ℕ) : digit n i < 4 := by
    have h1 : digit n i ≤ 3 := Nat.and_le_right ..
    omega
  have hd : position D.X.word.val D.Y.word.val D.u.val D.v.val x y < 16 := by
    unfold position
    have := small (west D.X.word.val) (digit (unperm (D.v.val/8)) x)
    have := small (east D.Y.word.val) (digit (perm (D.u.val/8)) y)
    omega
  exact (br _ hd).resolve_right (h.2 x hx y hy hit)

def Frame.Four (D : Frame p q r) : Prop :=
  let a := D.X.word.val
  let b := D.Y.word.val
  let c := D.Z.word.val
  let t := D.t.val
  let u := D.u.val
  let v := D.v.val
  (a = 7 ∧ b = 7 ∧ c = 7 ∧ t = 34 ∧ u = 34 ∧ v = 34) ∨
  (a = 2 ∧ b = 2 ∧ c = 2 ∧ t = 33 ∧ u = 33 ∧ v = 33) ∨
  (a = 2 ∧ b = 4 ∧ c = 7 ∧ t = 18 ∧ u = 9 ∧ (v = 35 ∨ v = 39))

def Frame.network (D : Frame p q r) :=
  scene D.X.word.val D.Y.word.val D.Z.word.val D.t.val D.u.val D.v.val

def Exchanges (G : SimpleGraph V) : Prop :=
  ∀ {a b c d e f : V} {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f},
    IsLongestPath p → IsLongestPath q → IsLongestPath r → ¬ Together p q r →
    ∀ D : Frame p q r, D.Certificates

def Realize (G : SimpleGraph V) : Prop :=
  ∀ {a b c d e f : V} {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f},
    IsLongestPath p → IsLongestPath q → IsLongestPath r → ¬ Together p q r →
    ∀ D : Frame p q r, D.Four →
      ∃ A : Diagram G D.network, ∀ l ∈ D.network, cost A.weight l = p.length

theorem reject {a b c t u v : ℕ}
    (h : (a = 7 ∧ b = 7 ∧ c = 7 ∧ t = 34 ∧ u = 34 ∧ v = 34) ∨
      (a = 2 ∧ b = 2 ∧ c = 2 ∧ t = 33 ∧ u = 33 ∧ v = 33) ∨
      (a = 2 ∧ b = 4 ∧ c = 7 ∧ t = 18 ∧ u = 9 ∧ (v = 35 ∨ v = 39)))
    (hw : Extremal (scene a b c t u v)) : False := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,h⟩
  · exact impossible checked0 (double hw)
  · exact impossible checked3 (double hw)
  · rcases h with rfl | rfl
    · exact impossible checked1 hw
    · exact impossible checked2 hw

theorem least_impossible (ex : Exchanges G) (real : Realize G)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (D : Frame p q r) (h₁ : D.X.word ≤ D.Y.word)
    (h₂ : D.X.word ≤ D.Z.word) : False := by
  have A := D.good (ex hp hq hr hn D)
  have B := D.cycle.good (ex hq hr hp (rotate hn) _)
  have C := D.cycle.cycle.good (ex hr hp hq (rotate (rotate hn)) _)
  have hf : D.Four := selection h₁ h₂ D.Y.word.isLt D.Z.word.isLt D.t.isLt D.u.isLt D.v.isLt A B C
  obtain ⟨M,same⟩ := real hp hq hr hn D hf
  have hw : Extremal D.network := ⟨M.weight,p.length,M.positiveWeight,same,M.maximal hp⟩
  exact reject (a := D.X.word.val) (b := D.Y.word.val) (c := D.Z.word.val)
    (t := D.t.val) (u := D.u.val) (v := D.v.val) hf hw

theorem frame_impossible (ex : Exchanges G) (real : Realize G)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (D : Frame p q r) : False := by
  rcases le_total D.X.word D.Y.word with h|h
  · rcases le_total D.X.word D.Z.word with ht|ht
    · exact least_impossible ex real hp hq hr hn D h ht
    · exact least_impossible ex real hr hp hq (rotate (rotate hn)) D.cycle.cycle ht (ht.trans h)
  · rcases le_total D.Y.word D.Z.word with ht|ht
    · exact least_impossible ex real hq hr hp (rotate hn) D.cycle ht h
    · exact least_impossible ex real hr hp hq (rotate (rotate hn)) D.cycle.cycle (ht.trans h) ht

end RankSeven.Segments
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {R : Row p 2} {S : Row q 2} {t : ℕ}

variable [Fintype V]
omit [Fintype V] in
theorem bridge_impossible (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (h : Paired R S) (hs : Signs R S t) (B : Bridge R S r t) :
    False := by
  have solve : ∀ {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
      {R : Row p 2} {S : Row q 2}, IsLongestPath p → IsLongestPath q →
      ¬ Together p q r → Paired R S → Signs R S t → ∀ B : Bridge R S r t, B.src = false → False := by
    intro a b c d p q R S hp hq hn h hs B hb
    obtain ⟨D⟩ := B.ready hp.1 hq.1 hr.1 h hn hb
    rcases le_total D.I.val D.J.val with hle|hle
    · exact D.ordered h hs hp hq hle
    · exact D.swap.ordered h.swap hs.swap hq hp hle
  cases hb : B.src with
  | false => exact solve hp hq hn h hs B hb
  | true =>
    exact solve hq hp (by rintro ⟨x,h₁,h₂,h₃⟩; exact hn ⟨x,h₂,h₁,h₃⟩)
      h.swap hs.swap B.switch (by simp [Bridge.switch,hb])

theorem exclude_two_complete (hg : G.Connected)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (hw : width p q = 2) : False := by
  have work : ∀ {x y : V} {q' : G.Walk x y} {R : Row p 2} {S : Row q' 2},
      IsLongestPath q' → ¬ Together p q' r → Paired R S → False := by
    intro x y q' R S ht hv h
    obtain ⟨t,hs⟩ := h.signs
    obtain ⟨B⟩ := bridge_exists hg hp ht hr hv h hs
    exact bridge_impossible hp ht hr hv h hs B
  rcases choose_order hp.1 hq.1 hw with ok|ok
  · exact work hq hn ok
  · exact work (longest_rev hq) (by simpa [Together] using hn) ok

theorem at_least_three (hg : G.Connected)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) :
    (meetE p q).card + 3 ≤ (meetV p q).card := by
  have hlo := components hp hq hr (two_longest_paths_inter G hg r p hr hp)
    (two_longest_paths_inter G hg r q hr hq) hn
  have hne := exclude_two_complete hg hp hq hr hn
  by_contra! hh
  apply hne
  unfold width
  omega

theorem rankSix (hg : G.Connected)
    (hrank : G.edgeSet.ncard + 1 ≤ Fintype.card V + 6)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support := by
  by_contra hn
  have A := at_least_three hg hp hq hr hn
  have B := at_least_three hg hq hr hp (rotate hn)
  have C := at_least_three hg hr hp hq (rotate (rotate hn))
  have L := bound hg hrank p q r hp.1 hq.1 hr.1 (fun x hx hy hz => hn ⟨x,hx,hy,hz⟩)
  unfold meetE meetV at A B C
  omega

theorem tripleOnly (hg : G.Connected)
    (bound : G.edgeSet.ncard + 1 ≤ Fintype.card V + 7)
    (ex : Exchanges G) (real : Realize G)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support := by
  by_contra hn
  rcases alternatives hg bound hp hq hr hn with (h|h|h)|⟨h1,h2,h3⟩
  · exact exclude_two_complete hg hp hq hr hn h
  · exact exclude_two_complete hg hq hr hp (rotate hn) h
  · exact exclude_two_complete hg hr hp hq (rotate (rotate hn)) h
  obtain ⟨_,_,_,_,_,_,p',q',r',h₁,h₂,h₃,⟨D⟩⟩ := framed hp hq hr hn h1 h2 h3
  apply frame_impossible ex real (h₁.longest hp) (h₂.longest hq) (h₃.longest hr) _ D
  rintro ⟨x,hxp,hxq,hxr⟩
  exact hn ⟨_,(h₁.mem x).mp hxp,(h₂.mem x).mp hxq,(h₃.mem x).mp hxr⟩

end RankSeven.Segments

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

abbrev Side := Fin 3 ⊕ Fin 3

def index (a : Fin 9) : Side → Fin 6
  | .inl i => ⟨digit (west a.val) i.val + i.val, by
      have h : digit (west a.val) i.val ≤ 3 := Nat.and_le_right ..
      omega⟩
  | .inr i => ⟨digit (east a.val) i.val + i.val, by
      have h : digit (east a.val) i.val ≤ 3 := Nat.and_le_right ..
      omega⟩

theorem table_left : ∀ (a : Fin 9) (i j : Fin 3), i < j →
    index a (.inl i) < index a (.inl j) ∧ index a (.inr i) < index a (.inr j) := by
  decide +kernel

theorem table_mixed : ∀ (a : Fin 9) (i j : Fin 3),
    (index a (.inl i) < index a (.inr j) ↔ digit (west a.val) i.val ≤ j.val) ∧
    (index a (.inr j) < index a (.inl i) ↔ digit (east a.val) j.val ≤ i.val) := by
  decide +kernel

theorem one_each (a : Fin 9) : Function.Bijective (index a) := by
  have aux : ∀ (a : Fin 9) (i j : Side), index a i = index a j → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card (index a)).mpr
    ⟨fun i j h => aux a i j h, by simp [Side]⟩

noncomputable def ranks (a : Fin 9) : Side ≃ Fin 6 := Equiv.ofBijective (index a) (one_each a)

def source (X : Axis p) : Side → Section p
  | .inl i => X.left.cell i
  | .inr i => X.right.cell i

theorem in_order (X : Axis p) (i j : Side)
    (h : index X.word i < index X.word j) : (source X i).hi < (source X j).lo := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases lt_trichotomy i j with hi|rfl|hi
      · exact X.left.sep _ _ hi
      · exact (lt_irrefl _ h).elim
      · exact (h.not_ge (table_left _ _ _ hi).1.le).elim
    | inr j => exact (X.order i j).1.mpr ((table_mixed _ i j).1.mp h)
  | inr i =>
    cases j with
    | inl j => exact (X.order j i).2.mpr ((table_mixed _ j i).2.mp h)
    | inr j =>
      rcases lt_trichotomy i j with hi|rfl|hi
      · exact X.right.sep _ _ hi
      · exact (lt_irrefl _ h).elim
      · exact (h.not_ge (table_left _ _ _ hi).2.le).elim

noncomputable def merged (X : Axis p) : Row p 6 where
  cell i := source X ((ranks X.word).symm i)
  sep i j hij := by
    apply in_order
    change ranks X.word ((ranks X.word).symm i) < ranks X.word ((ranks X.word).symm j)
    simpa using hij

theorem merged_cell (X : Axis p) (j : Side) :
    (merged X).cell (index X.word j) = source X j := by
  change source X ((ranks X.word).symm (ranks X.word j)) = _
  rw [Equiv.symm_apply_apply]

theorem covered (X : Axis p) (i : Fin 6) :
    ∃ j : Side, i = index X.word j ∧ (merged X).cell i = source X j := by
  obtain ⟨j,rfl⟩ := (one_each X.word).2 i
  exact ⟨j,rfl,merged_cell X j⟩

theorem row_nodes (a : Fin 9) : ∀ i : Fin 6,
    (∃ j : Fin 3, i = index a (.inl j)) ∨ (∃ j : Fin 3, i = index a (.inr j)) := by
  intro i
  obtain ⟨j,rfl⟩ := (one_each a).2 i
  cases j
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

structure Stick (G : SimpleGraph V) where
  a : ℕ
  b : ℕ
  x : V
  y : V
  path : G.Walk x y

namespace Stick

variable {s t : Stick G}
def key (s : Stick G) := Routes.edge s.a s.b
def Meets (s : Stick G) (m : ℕ) (z : V) : Prop :=
  (group s.a = m ∧ z = s.x) ∨ (group s.b = m ∧ z = s.y) ∨
  (group s.a = m ∧ group s.b = m)

def Fits (s t : Stick G) : Prop :=
  s.key ≠ t.key → ∀ z ∈ s.path.support, z ∈ t.path.support → ∃ m, s.Meets m z ∧ t.Meets m z

theorem Fits.symm (h : Fits s t) : Fits t s := by
  intro ne z hx hy
  obtain ⟨m,hm,hn⟩ := h ne.symm _ hy hx
  exact ⟨_,hn,hm⟩

structure Valid (s : Stick G) (pt : ℕ → V) : Prop where
  low : s.a < 24
  high : s.b < 24
  xeq : s.x = pt s.a
  yeq : s.y = pt s.b
  path : s.path.IsPath
  positive : positive s.key = true → 0 < s.path.length

end Stick

structure Rail (p : G.Walk a b) where
  row : Row p 6
  front : ℕ
  back : ℕ
  fst : Fin 6 → ℕ
  snd : Fin 6 → ℕ

def stickOf (s : Section p) (i j : ℕ) : Stick G :=
  ⟨i,j,_,_,s.path⟩

namespace Rail
variable (A : Rail p)

def start (i : Fin 7) := if h : 0 < i.val then A.snd ⟨i.val-1,by omega⟩ else A.front
def finish (i : Fin 7) := if h : i.val < 6 then A.fst ⟨i.val,h⟩ else A.back

def cell (i : Fin 6) := stickOf (A.row.cell i) (A.fst i) (A.snd i)
def gap (i : Fin 7) := stickOf (A.row.gap i) (A.start i) (A.finish i)
def Own (s : Stick G) := (∃ i, s = A.cell i) ∨ ∃ i, s = A.gap i

def Label (A : Rail p) := ∀ i, group (A.fst i) = group (A.snd i)

theorem on_rail {s : Stick G} (h : A.Own s) : s.path.support ⊆ p.support := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (A.row.cell i).subset
  · exact (A.row.gap i).subset

theorem simple (hp : p.IsPath) {s : Stick G} (h : A.Own s) : s.path.IsPath := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (A.row.cell i).simple hp
  · exact (A.row.gap i).simple hp

theorem same_cell (hp : p.IsPath) {i j : Fin 6} {x : V}
    (h : x ∈ (A.cell i).path.support) (k : x ∈ (A.cell j).path.support) : i = j := by
  obtain ⟨u,h₁,h₂,rfl⟩ := (A.row.cell i).mem.mp h
  obtain ⟨v,h₃,h₄,he⟩ := (A.row.cell j).mem.mp k
  have := at_inj hp (h₄.trans (A.row.cell j).bound) (h₂.trans (A.row.cell i).bound) he
  rcases lt_trichotomy i j with hlt|he|hlt
  · have := A.row.sep _ _ hlt
    omega
  · exact he
  · have := A.row.sep _ _ hlt
    omega

theorem gap_meets (hp : p.IsPath) (lab : A.Label) {x : V} {i : Fin 6} {j : Fin 7}
    (hx : x ∈ (A.cell i).path.support) (hy : x ∈ (A.gap j).path.support) :
    (A.gap j).Meets (group (A.fst i)) x := by
  obtain ⟨u,h₁,h₂,rfl⟩ := (A.row.cell i).mem.mp hx
  obtain ⟨v,h₃,h₄,he⟩ := (A.row.gap j).mem.mp hy
  have hv := at_inj hp (h₄.trans (A.row.gap j).bound) (h₂.trans (A.row.cell i).bound) he
  subst v
  change A.row.start j ≤ u at h₃
  change u ≤ A.row.finish j at h₄
  rcases lt_or_ge i.val j.val with h|h
  · have hle := A.row.before i j h
    have hu : u = A.row.start j := by omega
    have hj : i.val+1 = j.val := by
      by_contra heq
      let k : Fin 6 := ⟨i.val+1,by omega⟩
      have h₅ := A.row.sep i k (by simp only [Fin.lt_def,k];omega)
      have h₆ := A.row.before k j (by dsimp [k];omega)
      have := (A.row.cell k).le
      omega
    left
    refine ⟨?_,congrArg p.getVert hu⟩
    change group (A.start j) = _
    rw [start,dif_pos (by omega)]
    have heq : (⟨j.val-1,by omega⟩ : Fin 6) = i := Fin.ext (by dsimp;omega)
    rw [heq,lab i]
  · have hle := A.row.after i j h
    have hu : u = A.row.finish j := by omega
    have hj : j.val = i.val := by
      by_contra heq
      let k : Fin 6 := ⟨j.val,by omega⟩
      have h₅ := A.row.sep k i (by simp only [Fin.lt_def,k];omega)
      have h₆ := A.row.after k j le_rfl
      have := (A.row.cell k).le
      omega
    right
    left
    refine ⟨?_,congrArg p.getVert hu⟩
    change group (A.finish j) = _
    rw [finish,dif_pos (by omega)]
    have heq : (⟨j.val,by omega⟩ : Fin 6) = i := Fin.ext hj
    rw [heq]

theorem meets (hp : p.IsPath) (lab : A.Label) {x : V} {i : Fin 6} {s : Stick G}
    (hs : A.Own s) (hx : x ∈ (A.cell i).path.support) (hy : x ∈ s.path.support) :
    s.Meets (group (A.fst i)) x := by
  rcases hs with ⟨j,rfl⟩|⟨j,rfl⟩
  · have eq := A.same_cell hp hx hy
    subst j
    exact .inr (.inr ⟨rfl,(lab i).symm⟩)
  · exact A.gap_meets hp lab hx hy

theorem fits (hp : p.IsPath) (lab : A.Label) {s t : Stick G} (hs : A.Own s) (ht : A.Own t) :
    s.Fits t := by
  intro ne x hx hy
  by_cases h : ∃ i, x ∈ (A.cell i).path.support
  · obtain ⟨i,hi⟩ := h
    exact ⟨_,A.meets hp lab hs hi hx,A.meets hp lab ht hi hy⟩
  rcases hs with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (h ⟨i,hx⟩).elim
  rcases ht with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (h ⟨j,hy⟩).elim
  obtain ⟨u,h₁,h₂,rfl⟩ := (A.row.gap i).mem.mp hx
  obtain ⟨v,h₃,h₄,he⟩ := (A.row.gap j).mem.mp hy
  have hu := h₂.trans (A.row.gap i).bound
  have hv := at_inj hp (h₄.trans (A.row.gap j).bound) hu he
  subst v
  have no : ¬ A.row.On u := by
    rw [A.row.mem_iff hu hp]
    exact h
  have eq := (A.row.classify hu no).unique (Row.free_of_gap h₁ h₂ no) (Row.free_of_gap h₃ h₄ no)
  exact (ne (by rw [eq])).elim

end Rail
end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {g : Scene} {P : ℕ → V} {S : Stick G → Prop}
structure Supply (G : SimpleGraph V) (g : Scene) (P : ℕ → V) (S : Stick G → Prop) : Prop where
  has : ∀ e ∈ edges g, ∃ s, S s ∧ s.key = e
  valid : ∀ s, S s → s.Valid P
  fits : ∀ s t, S s → S t → s.Fits t

theorem weights (hg : Supply G g P S) (hp : IsLongestPath p) :
    ∃ w : ℕ → ℕ, (∀ e, positive e = true → 0 < w e) ∧
      (∀ s, S s → s.path.length ≤ w s.key) ∧
      ∀ e ∈ edges g, ∃ s, S s ∧ s.key = e ∧ s.path.length = w e := by
  let L (e : ℕ) := (Finset.range (p.length+1)).filter fun i =>
    ∃ s, S s ∧ s.key = e ∧ s.path.length = i
  have mem (s : Stick G) (h : S s) : s.path.length ∈ L s.key :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hp.2 _ _ _ (hg.valid s h).path)),s,h,rfl,rfl⟩
  let w (e : ℕ) := if h : (L e).Nonempty then (L e).max' h else 1
  have upper (s : Stick G) (h : S s) : s.path.length ≤ w s.key := by
    rw [show w s.key = _ from dif_pos (show (L s.key).Nonempty from ⟨_,mem s h⟩)]
    exact Finset.le_max' _ _ (mem s h)
  refine ⟨w,?_,upper,?_⟩
  · intro e he
    by_cases hn : (L e).Nonempty
    · obtain ⟨s,hs,rfl,_⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2
      exact lt_of_lt_of_le ((hg.valid s hs).positive he) (upper s hs)
    · simp [w,hn]
  · intro e he
    obtain ⟨s,h,rfl⟩ := hg.has e he
    have hn : (L s.key).Nonempty := ⟨_,mem s h⟩
    unfold w
    rw [dif_pos hn]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2

structure Carried (P : ℕ → V) (s : Stick G) (i j : ℕ) (u : G.Walk (P i) (P j)) : Prop where
  key : s.key = Routes.edge i j
  len : u.length = s.path.length
  path : u.IsPath
  mem : ∀ x ∈ u.support, x ∈ s.path.support
  group_mem : ∀ m x, s.Meets m x →
    (group i = m ∧ x = P i) ∨ (group j = m ∧ x = P j) ∨ (group i = m ∧ group j = m)

theorem carry {i j : ℕ} (use : Used g i j) {s : Stick G} (v : s.Valid P)
    (e : s.key = Routes.edge i j) : ∃ u : G.Walk (P i) (P j), Carried P s i j u := by
  rcases Routes.edge_inj v.low v.high use.1 use.2.1 e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨s.path.copy v.xeq v.yeq,e,length_copy ..,(isPath_copy ..).mpr v.path,?_,?_⟩
    · intro x hx
      rwa [support_copy] at hx
    · intro m x h
      unfold Stick.Meets at h
      rwa [v.xeq,v.yeq] at h
  · refine ⟨s.path.reverse.copy v.yeq v.xeq,e,by rw [length_copy,length_reverse],
      (isPath_copy ..).mpr v.path.reverse,?_,?_⟩
    · intro x hx
      simpa using hx
    · intro m x h
      unfold Stick.Meets at h
      rw [v.xeq,v.yeq] at h
      tauto

theorem diagram (hg : G.Connected) (data : Supply G g P S) (hp : IsLongestPath p) :
    ∃ D : Diagram G g, ∀ s, S s → s.path.length ≤ D.weight s.key := by
  obtain ⟨w,pos,upper,has⟩ := weights data hp
  have sel (i j : ℕ) : ∃ u : G.Walk (P i) (P j),
      Used g i j → ∃ s, S s ∧ Carried P s i j u ∧ u.length = w (Routes.edge i j) := by
    by_cases h : Used g i j
    · obtain ⟨s,hs,he,hl⟩ := has _ h.2.2
      obtain ⟨u,hu⟩ := carry h (data.valid s hs) he
      exact ⟨u,fun _ => ⟨s,hs,hu,hu.len.trans hl⟩⟩
    · obtain ⟨u⟩ := hg (P i) (P j)
      exact ⟨u,fun use => (h use).elim⟩
  choose piece ok using sel
  refine ⟨⟨P,piece,w,pos,?_,?_,?_⟩,upper⟩
  · intro i j h
    obtain ⟨_,_,_,l⟩ := ok _ _ h
    exact l
  · intro i j h
    obtain ⟨_,_,a,_⟩ := ok _ _ h
    exact a.path
  · intro i j a b hij hab _ hia hib hjb ha hb x hx hy
    obtain ⟨s,hs,cs,_⟩ := ok _ _ hij
    obtain ⟨t,ht,ct,_⟩ := ok _ _ hab
    have ne : s.key ≠ t.key := by
      rw [cs.key,ct.key]
      intro heq
      rcases Routes.edge_inj hij.1 hij.2.1 hab.1 hab.2.1 heq with h|h
      · exact hia h.1
      · exact hib h.1
    obtain ⟨m,hm,hn⟩ := data.fits s t hs ht ne _ (cs.mem x hx) (ct.mem x hy)
    have hi := cs.group_mem m x hm
    have hj := ct.group_mem m x hn
    rcases hi with ⟨h₁,he⟩|⟨_,he⟩|⟨h₁,h₂⟩
    · rcases hj with ⟨h₃,he'⟩|⟨h₃,_⟩|⟨_,h₃⟩
      · by_cases eq : a = j
        · exact he'.trans (congrArg P eq)
        exact (ha eq (h₃.trans h₁.symm)).elim
      · exact (hb (h₃.trans h₁.symm)).elim
      · exact (hb (h₃.trans h₁.symm)).elim
    · exact he
    · rcases hj with ⟨h₃,he'⟩|⟨h₃,_⟩|⟨_,h₃⟩
      · by_cases eq : a = j
        · exact he'.trans (congrArg P eq)
        exact (ha eq (h₃.trans h₁.symm)).elim
      · exact (hb (h₃.trans h₁.symm)).elim
      · exact (hb (h₃.trans h₁.symm)).elim

end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

namespace Rail

variable (A : Rail p)

def line : Routes.Path :=
  [A.front,A.fst 0,A.snd 0,A.fst 1,A.snd 1,A.fst 2,A.snd 2,A.fst 3,A.snd 3,A.fst 4,A.snd 4,
    A.fst 5,A.snd 5,A.back]

structure Good (A : Rail p) (P : ℕ → V) : Prop where
  low : 18 ≤ A.front ∧ A.front < 24
  high : 18 ≤ A.back ∧ A.back < 24
  lab : A.Label
  small : ∀ i, A.fst i < 18 ∧ A.snd i < 18
  first : a = P A.front
  last : b = P A.back
  enter : ∀ i, p.getVert (A.row.cell i).lo = P (A.fst i)
  leave : ∀ i, p.getVert (A.row.cell i).hi = P (A.snd i)

variable {A} {P : ℕ → V}
theorem Good.valid (h : A.Good P) (hp : p.IsPath) {s : Stick G} (hs : A.Own s) :
    s.Valid P := by
  have simple := A.simple hp hs
  have pos (i j : ℕ) (hi : i < 24) (hj : j < 24)
      (hk : positive (Routes.edge i j) = true) : i < 18 ∧ j < 18 ∧ group i ≠ group j := by
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hk
    unfold Routes.edge at hk
    rcases le_total i j with lt|lt
    · rw [min_eq_left lt,max_eq_right lt] at hk
      have hm : (i*32+j)%32 = j := by omega
      have hd : (i*32+j)/32 = i := by omega
      rw [hm,hd] at hk
      exact ⟨lt.trans_lt hk.1,hk⟩
    · rw [min_eq_right lt,max_eq_left lt] at hk
      have hm : (j*32+i)%32 = i := by omega
      have hd : (j*32+i)/32 = j := by omega
      rw [hm,hd] at hk
      exact ⟨hk.1,lt.trans_lt hk.1,hk.2.symm⟩
  rcases hs with ⟨i,rfl⟩|⟨i,rfl⟩
  · have sa : A.fst i < 24 := (h.small i).1.trans (by decide)
    have sb : A.snd i < 24 := (h.small i).2.trans (by decide)
    exact ⟨sa,sb,h.enter i,h.leave i,simple,fun hk => ((pos _ _ sa sb hk).2.2 (h.lab i)).elim⟩
  · have sa : A.start i < 24 ∧ p.getVert (A.row.start i) = P (A.start i) := by
      unfold start Row.start
      split
      · exact ⟨(h.small _).2.trans (by decide),h.leave _⟩
      · exact ⟨h.low.2,(getVert_zero _).trans h.first⟩
    have sb : A.finish i < 24 ∧ p.getVert (A.row.finish i) = P (A.finish i) := by
      unfold finish Row.finish
      split
      · exact ⟨(h.small _).1.trans (by decide),h.enter _⟩
      · exact ⟨h.high.2,(getVert_length _).trans h.last⟩
    refine ⟨sa.1,sb.1,sa.2,sb.2,simple,?_⟩
    intro hk
    obtain ⟨l,r',_⟩ := pos _ _ sa.1 sb.1 hk
    apply A.row.positive i
    · by_contra nh
      rw [start,dif_neg nh] at l
      exact l.not_ge h.low.1
    · by_contra nh
      rw [finish,dif_neg nh] at r'
      exact r'.not_ge h.high.1

variable (A)
theorem has {e : ℕ} (he : e ∈ routeEdges A.line) : ∃ s, A.Own s ∧ s.key = e := by
  simp [line,routeEdges] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨A.gap 0,.inr ⟨0,rfl⟩,rfl⟩
  · exact ⟨A.cell 0,.inl ⟨0,rfl⟩,rfl⟩
  · exact ⟨A.gap 1,.inr ⟨1,rfl⟩,rfl⟩
  · exact ⟨A.cell 1,.inl ⟨1,rfl⟩,rfl⟩
  · exact ⟨A.gap 2,.inr ⟨2,rfl⟩,rfl⟩
  · exact ⟨A.cell 2,.inl ⟨2,rfl⟩,rfl⟩
  · exact ⟨A.gap 3,.inr ⟨3,rfl⟩,rfl⟩
  · exact ⟨A.cell 3,.inl ⟨3,rfl⟩,rfl⟩
  · exact ⟨A.gap 4,.inr ⟨4,rfl⟩,rfl⟩
  · exact ⟨A.cell 4,.inl ⟨4,rfl⟩,rfl⟩
  · exact ⟨A.gap 5,.inr ⟨5,rfl⟩,rfl⟩
  · exact ⟨A.cell 5,.inl ⟨5,rfl⟩,rfl⟩
  · exact ⟨A.gap 6,.inr ⟨6,rfl⟩,rfl⟩

set_option maxHeartbeats 900000 in
theorem sum (w : ℕ → ℕ) : cost w A.line =
    (∑ j, w (A.gap j).key) + ∑ i, w (A.cell i).key := by
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
  simp only [cost,routeEdges,line,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change _ = (w (Routes.edge A.front (A.fst 0)) + (w (Routes.edge (A.snd 0) (A.fst 1)) + (w (Routes.edge (A.snd 1) (A.fst 2)) + (w (Routes.edge (A.snd 2) (A.fst 3)) + (w (Routes.edge (A.snd 3) (A.fst 4)) + (w (Routes.edge (A.snd 4) (A.fst 5)) + (w (Routes.edge (A.snd 5) A.back)))))))) + (w (Routes.edge (A.fst 0) (A.snd 0)) + (w (Routes.edge (A.fst 1) (A.snd 1)) + (w (Routes.edge (A.fst 2) (A.snd 2)) + (w (Routes.edge (A.fst 3) (A.snd 3)) + (w (Routes.edge (A.fst 4) (A.snd 4)) + (w (Routes.edge (A.fst 5) (A.snd 5))))))))
  ac_rfl

theorem lower (w : ℕ → ℕ) (ub : ∀ s, A.Own s → s.path.length ≤ w s.key) :
    p.length ≤ cost w A.line := by
  rw [A.sum,← A.row.total]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun j _ => ub (A.gap j) (.inr ⟨j,rfl⟩)
  · exact Finset.sum_le_sum fun i _ => ub (A.cell i) (.inl ⟨i,rfl⟩)

end Rail
end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

structure Labels where
  k : ℕ
  prev : ℕ
  a : Fin 9
  t : Fin 48

namespace Labels
variable (L : Labels)
def word := itinerary L.k L.prev L.a.val L.t.val
def enter (i : Fin 6) := L.word[2*i.val+1]?.getD 24
def leave (i : Fin 6) := L.word[2*i.val+2]?.getD 24

def sound (L : Labels) : Bool :=
  let a := L.a
  let t := L.t.val
  let k := L.k
  let j := L.prev
  let P := L.enter
  let Q := L.leave
  (k < 3 && j < 3) &&
  (L.word == [18+2*k,P 0,Q 0,P 1,Q 1,P 2,Q 2,P 3,Q 3,P 4,Q 4,P 5,Q 5,19+2*k]) &&
  (List.finRange 6).all (fun i => (P i < 18 && Q i < 18) && group (P i) == group (Q i)) &&
  (List.finRange 3).all (fun i =>
    let l := index a (.inl i)
    let r := index a (.inr i)
    let g := 6*j+2*digit (perm (t/8)) i.val
    let b := t.testBit (2-i.val)
    (P r == 6*k+2*i.val && Q r == 6*k+2*i.val+1) &&
    (P l == (if b then g+1 else g) && Q l == (if b then g else g+1)))

theorem read (hs : L.sound = true) :
    (L.k < 3 ∧ L.prev < 3) ∧
    (L.word = [18+2*L.k,L.enter 0,L.leave 0,L.enter 1,L.leave 1,L.enter 2,L.leave 2,
      L.enter 3,L.leave 3,L.enter 4,L.leave 4,L.enter 5,L.leave 5,19+2*L.k]) ∧
    (∀ i, (L.enter i < 18 ∧ L.leave i < 18) ∧ group (L.enter i) = group (L.leave i)) ∧
    (∀ i : Fin 3,
      let l := index L.a (.inl i)
      let r := index L.a (.inr i)
      let g := 6*L.prev+2*digit (perm (L.t.val/8)) i.val
      let b := L.t.val.testBit (2-i.val)
      (L.enter r = 6*L.k+2*i.val ∧ L.leave r = 6*L.k+2*i.val+1) ∧
      (L.enter l = (if b then g+1 else g) ∧ L.leave l = (if b then g else g+1))) := by
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_finRange,forall_const] at hs
  exact ⟨hs.1.1.1,hs.1.1.2,hs.1.2,hs.2⟩

noncomputable def rail (X : Axis p) : Rail p :=
  ⟨merged X,18+2*L.k,19+2*L.k,L.enter,L.leave⟩

theorem line (X : Axis p) (hs : L.sound = true) :
    (L.rail X).line = L.word := (L.read hs).2.1.symm

end Labels

def refs (a b c : Fin 9) (t u v : Fin 48) :=
  [Labels.mk 0 2 a v,Labels.mk 1 0 b t,Labels.mk 2 1 c u]

def confirms (a b c : Fin 9) (t u v : Fin 48) : Bool :=
  (refs a b c t u v).all Labels.sound &&
  (scene a.val b.val c.val t.val u.val v.val).all
    (valid (scene a.val b.val c.val t.val u.val v.val))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem four_tables : confirms 7 7 7 34 34 34 = true ∧ confirms 2 2 2 33 33 33 = true ∧
    confirms 2 4 7 18 9 35 = true ∧ confirms 2 4 7 18 9 39 = true := by decide +kernel

theorem confirmed (D : Frame p q r) (hf : D.Four) :
    confirms D.X.word D.Y.word D.Z.word D.t D.u D.v = true := by
  have aux (a b c : Fin 9) (t u v : Fin 48)
      (h : (a.val = 7 ∧ b.val = 7 ∧ c.val = 7 ∧ t.val = 34 ∧ u.val = 34 ∧ v.val = 34) ∨
      (a.val = 2 ∧ b.val = 2 ∧ c.val = 2 ∧ t.val = 33 ∧ u.val = 33 ∧ v.val = 33) ∨
      (a.val = 2 ∧ b.val = 4 ∧ c.val = 7 ∧ t.val = 18 ∧ u.val = 9 ∧ (v.val = 35 ∨ v.val = 39))) :
      confirms a b c t u v = true := by
    obtain ⟨a,ha⟩ := a
    obtain ⟨b,hb⟩ := b
    obtain ⟨c,hc⟩ := c
    obtain ⟨t,ht⟩ := t
    obtain ⟨u,hu⟩ := u
    obtain ⟨v,hv⟩ := v
    dsimp only at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,h⟩
    · exact four_tables.1
    · exact four_tables.2.1
    · rcases h with rfl|rfl
      · exact four_tables.2.2.1
      · exact four_tables.2.2.2
  exact aux _ _ _ _ _ _ hf

end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

def Places (P : ℕ → V) (X : Axis p) (k : ℕ) : Prop :=
  a = P (18+2*k) ∧ b = P (19+2*k) ∧ ∀ i : Fin 3,
    p.getVert (X.right.cell i).lo = P (6*k+2*i.val) ∧
    p.getVert (X.right.cell i).hi = P (6*k+2*i.val+1)

def positionOf (X : Axis p) (i : ℕ) : V :=
  let j : Fin 3 := ⟨i/2%3,by omega⟩
  if i%2 = 0 then p.getVert (X.right.cell j).lo else p.getVert (X.right.cell j).hi

def mark (D : Frame p q r) (i : ℕ) : V :=
  if i < 6 then positionOf D.X i else if i < 12 then positionOf D.Y i else
  if i < 18 then positionOf D.Z i else if i = 18 then a else if i = 19 then b else
  if i = 20 then c else if i = 21 then d else if i = 22 then e else f

theorem marked (D : Frame p q r) :
    Places (mark D) D.X 0 ∧ Places (mark D) D.Y 1 ∧ Places (mark D) D.Z 2 := by
  refine ⟨⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩⟩
  all_goals intro i; fin_cases i <;> exact ⟨rfl,rfl⟩

theorem label_good (P : ℕ → V) (X : Axis p) (Y : Axis q) (L : Labels)
    (hs : L.sound = true) (ha : L.a = X.word) (hx : Places P X L.k)
    (hy : Places P Y L.prev) (he : Encoding Y.right X.left L.t.val) :
    (L.rail X).Good P := by
  obtain ⟨⟨hk,_⟩,_,sm,co⟩ := L.read hs
  obtain ⟨σ,hσ⟩ := he
  have eq (i : Fin 6) :
      p.getVert ((merged X).cell i).lo = P (L.enter i) ∧
      p.getVert ((merged X).cell i).hi = P (L.leave i) := by
    obtain ⟨j,rfl,hj⟩ := covered X i
    rw [hj,← ha]
    cases j with
    | inr j =>
      rw [(co j).1.1,(co j).1.2]
      exact hx.2.2 j
    | inl j =>
      obtain ⟨heq,hmatch⟩ := hσ j
      obtain ⟨l₁,l₂⟩ := hy.2.2 (σ j)
      rw [(co j).2.1,(co j).2.2,heq]
      cases hb : L.t.val.testBit (2-j.val) with
      | false =>
        rw [if_neg (by simp [hb])] at hmatch
        simp only [Bool.false_eq_true,if_false]
        obtain ⟨hu,hv,_⟩ := hmatch
        exact ⟨hu.symm.trans l₁,hv.symm.trans l₂⟩
      | true =>
        rw [if_pos hb] at hmatch
        simp only [if_true]
        obtain ⟨hu,hv,_⟩ := hmatch
        exact ⟨hv.symm.trans l₂,hu.symm.trans l₁⟩
  exact ⟨show 18 ≤ 18+2*L.k ∧ 18+2*L.k < 24 by omega,
    show 18 ≤ 19+2*L.k ∧ 19+2*L.k < 24 by omega,fun i => (sm i).2,
    fun i => (sm i).1,hx.1,hx.2.1,fun i => (eq i).1,fun i => (eq i).2⟩

theorem other_rail (X : Axis p) (Y : Axis q) (L M : Labels)
    (hl : L.sound = true) (hm : M.sound = true) (ha : L.a = X.word) (hb : M.a = Y.word)
    (hk : M.prev = L.k) (ht : Tracks X.right q) (he : Encoding X.right Y.left M.t.val)
    (hp : p.IsPath) (hq : q.IsPath) {P : ℕ → V}
    (g₁ : (L.rail X).Good P) (g₂ : (M.rail Y).Good P)
    {s t : Stick G} (hs : (L.rail X).Own s) (ht' : (M.rail Y).Own t) : s.Fits t := by
  obtain ⟨σ,hσ⟩ := he
  intro _ x hx hy
  obtain ⟨i,hi⟩ := ht.cover _ ((L.rail X).on_rail hs hx) ((M.rail Y).on_rail ht' hy)
  obtain ⟨j,rfl⟩ := σ.surjective i
  obtain ⟨heq,hmatch⟩ := hσ j
  have hj : x ∈ (Y.left.cell j).path.support := by
    split at hmatch
    · simpa using (hmatch.mem _).mp hi
    · exact (hmatch.mem _).mp hi
  let u := index X.word (.inr (σ j))
  let v := index Y.word (.inl j)
  have hu : x ∈ ((L.rail X).cell u).path.support := by
    change x ∈ ((merged X).cell (index X.word (.inr (σ j)))).path.support
    rw [merged_cell]
    exact hi
  have hv : x ∈ ((M.rail Y).cell v).path.support := by
    change x ∈ ((merged Y).cell (index Y.word (.inl j))).path.support
    rw [merged_cell]
    exact hj
  have ha1 := (L.rail X).meets hp g₁.lab hs hu hx
  have hb1 := (M.rail Y).meets hq g₂.lab ht' hv hy
  refine ⟨_,ha1,?_⟩
  have eq : group ((L.rail X).fst u) = group ((M.rail Y).fst v) := by
    change group (L.enter (index X.word (.inr (σ j)))) =
      group (M.enter (index Y.word (.inl j)))
    rw [← ha,← hb,((L.read hl).2.2.2 (σ j)).1.1,((M.read hm).2.2.2 j).2.1,hk,heq]
    have hk' := (L.read hl).1.1
    unfold group
    split_ifs <;> omega
  rw [eq]
  exact hb1

end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Net
open RankSeven.Routes
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

def stocked (A : Rail p) (B : Rail q) (C : Rail r) (s : Stick G) :=
  A.Own s ∨ B.Own s ∨ C.Own s

theorem supplied {P : ℕ → V} (A : Rail p) (B : Rail q) (C : Rail r)
    (ha : A.Good P) (hb : B.Good P) (hc : C.Good P)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (ab : ∀ {s t}, A.Own s → B.Own t → s.Fits t)
    (bc : ∀ {s t}, B.Own s → C.Own t → s.Fits t)
    (ca : ∀ {s t}, C.Own s → A.Own t → s.Fits t) :
    Supply G [A.line,B.line,C.line] P (stocked A B C) := by
  constructor
  · intro e he
    simp only [Routes.edges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
    rcases he with h|h|h
    · obtain ⟨s,h₁,h₂⟩ := A.has h
      exact ⟨s,.inl h₁,h₂⟩
    · obtain ⟨s,h₁,h₂⟩ := B.has h
      exact ⟨s,.inr (.inl h₁),h₂⟩
    · obtain ⟨s,h₁,h₂⟩ := C.has h
      exact ⟨s,.inr (.inr h₁),h₂⟩
  · rintro s (h|h|h)
    · exact ha.valid hp h
    · exact hb.valid hq h
    · exact hc.valid hr h
  · rintro s t (h|h|h) (k|k|k)
    · exact A.fits hp ha.lab h k
    · exact ab h k
    · exact (ca k h).symm
    · exact (ab k h).symm
    · exact B.fits hq hb.lab h k
    · exact bc h k
    · exact ca h k
    · exact (bc k h).symm
    · exact C.fits hr hc.lab h k

theorem realize_of_rails {P : ℕ → V} {g : Scene} (hg : G.Connected)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (A : Rail p) (B : Rail q) (C : Rail r)
    (he : g = [A.line,B.line,C.line]) (hv : ∀ l ∈ g, valid g l = true)
    (hs : Supply G [A.line,B.line,C.line] P (stocked A B C)) :
    ∃ D : Diagram G g, ∀ l ∈ g, cost D.weight l = p.length := by
  subst g
  obtain ⟨D,hd⟩ := diagram hg hs hp
  refine ⟨D,?_⟩
  intro l hl
  refine le_antisymm (D.maximal hp _ (hv _ hl)) ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · exact A.lower _ (fun s h => hd s (.inl h))
  · rw [longest_eq hp hq]
    exact B.lower _ (fun s h => hd s (.inr (.inl h)))
  · rw [longest_eq hp hr]
    exact C.lower _ (fun s h => hd s (.inr (.inr h)))

theorem realize (hg : G.Connected) : Realize G := by
  intro a b c d e f p q r hp hq hr _ D hf
  let L : Labels := ⟨0,2,D.X.word,D.v⟩
  let M : Labels := ⟨1,0,D.Y.word,D.t⟩
  let N : Labels := ⟨2,1,D.Z.word,D.u⟩
  have check := confirmed D hf
  have eq : (L.sound = true ∧ M.sound = true ∧ N.sound = true) ∧
      ∀ l ∈ D.network, valid D.network l = true := by
    have hx := Bool.and_eq_true_iff.mp check
    refine ⟨?_,List.all_eq_true.mp hx.2⟩
    have t : [L,M,N].all Labels.sound = true := hx.1
    simpa only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true] using t
  obtain ⟨⟨hl,hm,hn⟩,hv⟩ := eq
  obtain ⟨hx,hy,hz⟩ := marked D
  have g₁ := label_good (mark D) D.X D.Z L hl rfl hx hz D.zx
  have g₂ := label_good (mark D) D.Y D.X M hm rfl hy hx D.xy
  have g₃ := label_good (mark D) D.Z D.Y N hn rfl hz hy D.yz
  apply realize_of_rails (P := mark D) hg hp hq hr (L.rail D.X) (M.rail D.Y) (N.rail D.Z) _ hv
  · apply supplied _ _ _ g₁ g₂ g₃ hp.1 hq.1 hr.1
    · exact fun h k => other_rail D.X D.Y L M hl hm rfl rfl rfl D.xR D.xy hp.1 hq.1 g₁ g₂ h k
    · exact fun h k => other_rail D.Y D.Z M N hm hn rfl rfl rfl D.yR D.yz hq.1 hr.1 g₂ g₃ h k
    · exact fun h k => other_rail D.Z D.X N L hn hl rfl rfl rfl D.zR D.zx hr.1 hp.1 g₃ g₁ h k
  · rw [L.line D.X hl,M.line D.Y hm,N.line D.Z hn]
    rfl

theorem onlyExchanges [Fintype V] (hg : G.Connected)
    (bound : G.edgeSet.ncard + 1 ≤ Fintype.card V + 7)
    (ex : Exchanges G) (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support :=
  tripleOnly hg bound ex (realize hg) hp hq hr

end RankSeven.Segments.Net

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

/-!
## Realizing the exchange certificates

An oriented piece numbered u traverses piece u/2, backwards if u is odd.
Both proposed walks have to be simple. Their combined multiset uses each
gap once and each common component twice. If a connector is present, both
walks also use it, which would increase their combined length.
-/

def tip (t d u : ℕ) : ℕ := if u < 8 then u else boundary t d (u-8)
def other (u : ℕ) : ℕ := if u%2 = 0 then u+1 else u-1
def finish (t d u : ℕ) := tip t d (other u)

def safe (t d u v : ℕ) : Bool :=
  let a := tip t d u
  let b := finish t d u
  let c := tip t d v
  let e := finish t d v
  u/2 != v/2 &&
    (8 ≤ a || ((a/2 != c/2 || (b == c && a/2 != e/2)) && a/2 != e/2))

def validID (d u : ℕ) :=
  if d < 16 then u < 28 else u < 24 ∧ (u < 6 ∨ 8 ≤ u)

instance (d u : ℕ) : Decidable (validID d u) := by unfold validID; infer_instance

def clean (t d : ℕ) : List ℕ → Bool
  | [] => true
  | u :: l => decide (validID d u) && l.all (safe t d u) &&
    (l.head?.getD u == u || finish t d u == tip t d (l.head?.getD u)) && clean t d l

def seq (t d w off : ℕ) : List ℕ :=
  let k := if d < 16 then 4 else 3
  let gap := fun i => 8 + code w (off+i)
  (List.range k).flatMap (fun i => [gap i,finish t d (gap i)]) ++ [gap k]

def ids (l : List ℕ) := l.map (· / 2)
def plan (d : ℕ) : List ℕ :=
  let cores := List.range (if d < 16 then 4 else 3)
  cores ++ cores ++ (List.range (if d < 16 then 10 else 8)).map (4+·)

def cert (t d w : ℕ) :=
  let n := if d < 16 then 5 else 4
  let A := seq t d w 0
  let B := seq t d w n
  (clean t d A && clean t d B) &&
    ((ids A ++ ids B).isPerm (plan d))

def rowcert (t : ℕ) :=
  (shifts t).all (cert t 16) && (List.range 16).all fun d =>
    (blocked t).testBit d || cert t d (reconnect t d)

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid0 : rowcert 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid1 : rowcert 1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid2 : rowcert 2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid3 : rowcert 3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid4 : rowcert 4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid5 : rowcert 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid6 : rowcert 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid7 : rowcert 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid8 : rowcert 8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid9 : rowcert 9 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid10 : rowcert 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid11 : rowcert 11 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid12 : rowcert 12 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid13 : rowcert 13 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid14 : rowcert 14 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid15 : rowcert 15 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid16 : rowcert 16 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid17 : rowcert 17 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid18 : rowcert 18 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid19 : rowcert 19 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid20 : rowcert 20 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid21 : rowcert 21 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid22 : rowcert 22 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid23 : rowcert 23 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid24 : rowcert 24 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid25 : rowcert 25 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid26 : rowcert 26 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid27 : rowcert 27 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid28 : rowcert 28 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid29 : rowcert 29 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid30 : rowcert 30 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid31 : rowcert 31 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid32 : rowcert 32 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid33 : rowcert 33 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid34 : rowcert 34 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid35 : rowcert 35 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid36 : rowcert 36 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid37 : rowcert 37 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid38 : rowcert 38 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid39 : rowcert 39 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid40 : rowcert 40 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid41 : rowcert 41 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid42 : rowcert 42 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid43 : rowcert 43 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid44 : rowcert 44 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid45 : rowcert 45 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid46 : rowcert 46 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem valid47 : rowcert 47 = true := by decide +kernel

theorem table (t : ℕ) (ht : t < 48) : rowcert t = true := by
  interval_cases t
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
end
end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

def Touch (A : Stick G) (m : ℕ) (x : V) : Prop :=
  (A.a/2 = m ∧ x = A.x) ∨ (A.b/2 = m ∧ x = A.y) ∨ (A.a/2 = m ∧ A.b/2 = m)

structure Place (P : ℕ → V) (t n i : ℕ) (A : Stick G) : Prop where
  x : A.x = P A.a
  y : A.y = P A.b
  left : A.a = tip t n (2*i)
  right : A.b = tip t n (2*i+1)
  path : A.path.IsPath

structure Board (G : SimpleGraph V) (t n : ℕ) where
  pt : ℕ → V
  arc : ℕ → Stick G
  mark : ∀ i, validID n (2*i) → Place pt t n i (arc i)
  meet : ∀ i j, validID n (2*i) → validID n (2*j) → i ≠ j →
    ∀ x ∈ (arc i).path.support, x ∈ (arc j).path.support →
      ∃ m < 4, Touch (arc i) m x ∧ Touch (arc j) m x

theorem half_ok {u : ℕ} (h : validID n u) : validID n (2*(u/2)) := by
  unfold validID at *
  split_ifs at * <;> omega

namespace Board
variable (D : Board G t n)

def len (i : ℕ) := (D.arc i).path.length
noncomputable def rate (r : G.Walk e f) (i : ℕ) := width (D.arc i).path r

theorem trace (u : ℕ) (hu : validID n u) :
    ∃ l : G.Walk (D.pt (tip t n u)) (D.pt (finish t n u)),
      l.IsPath ∧ l.length = D.len (u/2) ∧
      (∀ x ∈ l.support, x ∈ (D.arc (u/2)).path.support) ∧
      ∀ (a b : V) (p : G.Walk a b), width l p = D.rate p (u/2) := by
  have h := D.mark _ (half_ok hu)
  by_cases he : u%2 = 0
  · have ha : (D.arc (u/2)).x = D.pt (tip t n u) := by
      rw [h.x,h.left,show 2*(u/2)=u by omega]
    have hb : (D.arc (u/2)).y = D.pt (finish t n u) := by
      rw [h.y,h.right,finish,other,if_pos he,show 2*(u/2)=u by omega]
    refine ⟨(D.arc (u/2)).path.copy ha hb,(isPath_copy ..).mpr h.path,length_copy ..,?_,?_⟩
    · intro x hx
      rwa [support_copy] at hx
    · intro a b p
      simp [rate,width,meetE,meetV]
  · have ha : (D.arc (u/2)).y = D.pt (tip t n u) := by
      rw [h.y,h.right,show 2*(u/2)+1=u by omega]
    have hb : (D.arc (u/2)).x = D.pt (finish t n u) := by
      rw [h.x,h.left,finish,other,if_neg he,show 2*(u/2)=u-1 by omega]
    refine ⟨(D.arc (u/2)).path.reverse.copy ha hb,(isPath_copy ..).mpr h.path.reverse,
      by rw [length_copy,length_reverse];rfl,?_,?_⟩
    · intro x hx
      simpa using hx
    · intro a b p
      simp [rate,width,meetE,meetV]

theorem hit {m u : ℕ} (hu : validID n u) {x : V} (hx : Touch (D.arc (u/2)) m x) :
    ((tip t n u)/2 = m ∧ x = D.pt (tip t n u)) ∨
    ((finish t n u)/2 = m ∧ x = D.pt (finish t n u)) ∨
    ((tip t n u)/2 = m ∧ (finish t n u)/2 = m) := by
  have h := D.mark _ (half_ok hu)
  unfold Touch at hx
  rw [h.x,h.y,h.left,h.right] at hx
  by_cases he : u%2 = 0
  · rw [show 2*(u/2)=u by omega] at hx
    rwa [finish,other,if_pos he]
  · rw [show 2*(u/2)+1=u by omega,show 2*(u/2)=u-1 by omega] at hx
    rw [finish,other,if_neg he]
    tauto

theorem pair {u v : ℕ} (hu : validID n u) (hv : validID n v) (h : safe t n u v = true)
    {x : V} (hx : x ∈ (D.arc (u/2)).path.support) (hy : x ∈ (D.arc (v/2)).path.support) :
    x = D.pt (finish t n u) := by
  simp only [safe,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨m,hm,hx',hy'⟩ := D.meet _ _ (half_ok hu) (half_ok hv) h.1 x hx hy
  have hi : (tip t n u)/2 = m ∨ x = D.pt (finish t n u) := by
    rcases D.hit hu hx' with h|h|h
    · exact .inl h.1
    · exact .inr h.2
    · exact .inl h.1
  rcases hi with hi|hi
  · have hs := h.2.resolve_left (by omega)
    rcases D.hit hv hy' with hv'|hv'|hv'
    · have eq := (hs.1.resolve_left (by omega)).1
      exact hv'.2.trans (congrArg D.pt eq.symm)
    · have := hv'.1
      omega
    · have := hv'.2
      omega
  · exact hi

end Board
end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

theorem width_append {p : G.Walk a b} {q : G.Walk b d} (hp : (p.append q).IsPath)
    (r : G.Walk e f) : width (p.append q) r ≤ width p r + width q r := by
  have v : meetV (p.append q) r = meetV p r ∪ meetV q r := by
    ext i
    simp only [meetV,Finset.mem_inter,Finset.mem_union,List.mem_toFinset,mem_support_append_iff]
    tauto
  have e : meetE (p.append q) r = meetE p r ∪ meetE q r := by
    ext i
    simp only [meetE,Finset.mem_inter,Finset.mem_union,List.mem_toFinset,edges_append,
      List.mem_append]
    tauto
  have dis : Disjoint (meetE p r) (meetE q r) := by
    have h := hp.isTrail.edges_nodup
    rw [edges_append,List.nodup_append'] at h
    rw [Finset.disjoint_left]
    simp only [meetE,Finset.mem_inter,List.mem_toFinset]
    exact fun x hx hy => h.2.2 hx.1 hy.1
  unfold width
  rw [v,e,Finset.card_union_of_disjoint dis]
  have := Finset.card_union_le (meetV p r) (meetV q r)
  omega

def score (l : List ℕ) (w : ℕ → ℕ) := (l.map w).sum

namespace Board
variable (D : Board G t n)

structure Follows (l : List ℕ) (p : G.Walk a b) : Prop where
  path : p.IsPath
  len : p.length = score (ids l) D.len
  sub : ∀ x ∈ p.support, ∃ i ∈ ids l, x ∈ (D.arc i).path.support
  price : ∀ {a b : V} (r : G.Walk a b), width p r ≤ score (ids l) (D.rate r)

theorem build {u : ℕ} {l : List ℕ} (h : clean t n (u::l) = true) :
    ∃ b : V, ∃ p : G.Walk (D.pt (tip t n u)) b, D.Follows (u::l) p := by
  induction l generalizing u with
  | nil =>
    have hu := h
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at hu
    obtain ⟨p,hp,hl,hm,hw⟩ := D.trace u hu.1.1.1
    refine ⟨_,p,hp,by simpa [score,ids] using hl,?_,?_⟩
    · exact fun x hx => ⟨u/2,List.mem_cons_self ..,hm x hx⟩
    · intro a b r
      simpa [score,ids] using (hw a b r).le
  | cons v l ih =>
    rw [clean] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.head?_cons,
      Option.getD_some,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hu,safe'⟩,eq⟩,ht⟩ := h
    have eq' : finish t n u = tip t n v := by
      rcases eq with h|h
      · subst v
        have := safe' u (List.mem_cons_self ..)
        simp [safe] at this
      · exact h
    obtain ⟨_,q,hq⟩ := ih ht
    obtain ⟨p,hp,hl,hm,hw⟩ := D.trace u hu
    let s := p.copy rfl (congrArg D.pt eq')
    have sp : s.IsPath := (isPath_copy ..).mpr hp
    have ms : ∀ x ∈ s.support, x ∈ (D.arc (u/2)).path.support := by
      simpa only [s,support_copy] using hm
    have app : (s.append q).IsPath := by
      refine join_at sp hq.path ?_
      intro x hx hy
      obtain ⟨i,hi,hx'⟩ := hq.sub x hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
      have valid : ∀ j ∈ v::l, validID n j := by
        have all : ∀ L : List ℕ, clean t n L = true → ∀ j ∈ L, validID n j := by
          intro L
          induction L with
          | nil => simp
          | cons a L ih =>
            intro hc j hj
            rw [clean] at hc
            simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
            rcases List.mem_cons.mp hj with rfl|hh
            · exact hc.1.1.1
            · exact ih hc.2 j hh
        exact all _ ht
      exact (D.pair hu (valid z hz) (safe' z hz) (ms x hx) hx').trans (congrArg D.pt eq')
    refine ⟨_,s.append q,app,?_,?_,?_⟩
    · rw [length_append,hq.len]
      unfold s
      rw [length_copy,hl]
      rfl
    · intro x hx
      rcases (mem_support_append_iff _ _).mp hx with h|h
      · exact ⟨u/2,List.mem_cons_self ..,ms x h⟩
      obtain ⟨i,hi,hx⟩ := hq.sub x h
      exact ⟨i,List.mem_cons_of_mem _ hi,hx⟩
    · intro a b r
      have low : width s r = D.rate r (u/2) := by
        simpa only [s,width,meetV,meetE,support_copy,edges_copy] using hw a b r
      exact (width_append app r).trans (Nat.add_le_add low.le (hq.price r))

theorem run {l : List ℕ} (hn : l ≠ []) (h : clean t n l = true) :
    ∃ a b : V, ∃ p : G.Walk a b, D.Follows l p := by
  cases l with
  | nil => contradiction
  | cons u l =>
    obtain ⟨b,p,hp⟩ := D.build h
    exact ⟨_,b,p,hp⟩

end Board

theorem seq_ne (t n w k : ℕ) : seq t n w k ≠ [] := by simp [seq]

theorem scores {t n w : ℕ} (hc : cert t n w = true) (f : ℕ → ℕ) :
    score (ids (seq t n w 0)) f +
    score (ids (seq t n w (if n < 16 then 5 else 4))) f = score (plan n) f := by
  have h := List.isPerm_iff.mp (Bool.and_eq_true_iff.mp hc).2
  simpa only [score,List.map_append,List.sum_append] using (h.map f).sum_eq

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

-- At each end of a connector, insert a singleton into the corresponding
-- row. This splits a gap without changing the sum of the cell lengths.
def size (n : ℕ) := if n < 16 then 4 else 3
def hole (n z : ℕ) : Fin 4 :=
  ⟨if n < 16 then (if z = 0 then n/4 else n%4) else 3,by split_ifs <;> omega⟩

def old (n z j : ℕ) := j - (if (hole n z).val < j then 1 else 0)
def slot (n z : ℕ) (i : Fin 3) : Fin (size n) :=
  ⟨i.val + if (hole n z).val ≤ i.val then 1 else 0,by
    simp only [hole,size]
    split_ifs <;> omega⟩

variable {z : ℕ} {R : Row p 3}

theorem slot_val (n z : ℕ) (i : Fin 3) :
    (slot n z i).val ≠ (hole n z).val ∧ old n z (slot n z i).val = i.val := by
  simp only [old,slot]
  split_ifs <;> omega

theorem slot_cases (n z : ℕ) (j : Fin (size n)) :
    (∃ i, j = slot n z i) ∨ (n < 16 ∧ j.val = (hole n z).val) := by
  have hj := j.isLt
  unfold size at hj
  by_cases h : j.val = (hole n z).val
  · right
    refine ⟨?_,h⟩
    unfold hole at h
    split_ifs at * <;> simp only at * <;> omega
  left
  have hh := (hole n z).isLt
  refine ⟨⟨old n z j.val,by unfold old; split_ifs at * <;> omega⟩,Fin.ext ?_⟩
  simp only [slot,old]
  split_ifs <;> omega

structure Cut (R : Row p 3) (n z : ℕ) where
  pos : ℕ
  bound : pos ≤ p.length
  free : n < 16 → R.Free (hole n z) pos

namespace Cut
variable (C : Cut R n z)

noncomputable def part (j : Fin (size n)) : Section p :=
  if h : ∃ i, j = slot n z i then R.cell (Classical.choose h)
  else ⟨C.pos,C.pos,le_rfl,C.bound⟩

theorem regular (i : Fin 3) : C.part (slot n z i) = R.cell i := by
  have e : ∃ k, slot n z i = slot n z k := ⟨i,rfl⟩
  rw [part,dif_pos e]
  have h := congrArg (fun j : Fin (size n) => old n z j.val) (Classical.choose_spec e)
  rw [(slot_val ..).2,(slot_val ..).2] at h
  rw [← Fin.ext h]

theorem extra {j : Fin (size n)} (he : j.val = (hole n z).val) :
    C.part j = ⟨C.pos,C.pos,le_rfl,C.bound⟩ := by
  rw [part,dif_neg]
  rintro ⟨i,rfl⟩
  exact (slot_val ..).1 he

noncomputable def row : Row p (size n) where
  cell := C.part
  sep i j lt := by
    rcases slot_cases n z i with ⟨i,rfl⟩|⟨hn,hi⟩ <;>
      rcases slot_cases n z j with ⟨j,rfl⟩|⟨hm,hj⟩
    · rw [C.regular,C.regular]
      apply R.sep
      simp only [Fin.lt_def,slot] at *
      split_ifs at * <;> omega
    · rw [C.regular,C.extra hj]
      apply ((C.free hm).2 i).1
      simp only [Fin.lt_def,slot] at lt
      split_ifs at lt <;> omega
    · rw [C.extra hi,C.regular]
      apply ((C.free hn).2 j).2
      simp only [Fin.lt_def,slot] at lt
      split_ifs at lt <;> omega
    · omega

theorem sum : (∑ i, (C.row.cell i).path.length) = ∑ i, (R.cell i).path.length := by
  have inj : Function.Injective (slot n z) := by
    intro i j h
    apply Fin.ext
    rw [← (slot_val n z i).2,← (slot_val n z j).2,h]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (slot n z)) (Finset.subset_univ _)
    (by
      intro j _ hj
      rcases slot_cases n z j with ⟨i,rfl⟩|⟨_,he⟩
      · exact (hj (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
      change (C.part j).path.length = _
      rw [C.extra he,Section.length,Nat.sub_self]),Finset.sum_image inj.injOn]
  exact Finset.sum_congr rfl (fun i _ => by change (C.part _).path.length = _;rw [C.regular])

theorem plain (C : Cut R 16 z) : C.row = R := by
  have eq : (show Fin 3 → Section p from C.row.cell) = R.cell := by
    funext i
    have : slot 16 z i = i := by
      apply Fin.ext
      simp [slot,hole,show ¬ 3 ≤ i.val by omega]
    have h := C.regular i
    rw [this] at h
    exact h
  cases R
  exact congrArg (fun x : Row p 3 => x) (by cases h : C.row;rw [h] at eq;cases eq;rfl)

end Cut

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {z : ℕ}
def tag (t z i : ℕ) := if z = 0 then 2*i else side t i

def first (t n z j : ℕ) :=
  if j = (hole n z).val then 6+z else tag t z (old n z j)
def last (t n z j : ℕ) :=
  if j = (hole n z).val then 6+z else tag t z (old n z j) ^^^ 1
def start (t n z j : ℕ) := if 0 < j then last t n z (j-1) else 8+z*2
def stop (t n z j : ℕ) := if j < size n then first t n z j else 9+z*2
def num (n z j : ℕ) := 4+z*(size n+1)+j

set_option maxHeartbeats 900000 in
theorem tags (t n z : ℕ) (j : Fin (size n+1)) :
    tip t n (2*num n z j.val) = start t n z j.val ∧
    tip t n (2*num n z j.val+1) = stop t n z j.val := by
  have hj := j.isLt
  let x := z*(size n+1)+j.val
  have hm : x%(size n+1) = j.val := by
    simp [x,Nat.add_mod,Nat.mod_eq_of_lt hj]
  have hd : x/(size n+1) = z := by
    unfold x
    rw [Nat.mul_comm,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt hj,add_zero]
  have hsz : (if n < 16 then 5 else 4) = size n+1 := by unfold size;split <;> rfl
  have he : num n z j.val = 4+x := by simp only [num,x,add_assoc]
  rw [he,tip,tip,if_neg (by omega),if_neg (by omega),boundary,boundary]
  simp only [hsz,show 2*(4+x)-8=2*x by omega,show 2*(4+x)+1-8=2*x+1 by omega,
    show 2*x/2 = x by omega,show (2*x+1)/2=x by omega,
    show 2*x%2=0 by omega,show (2*x+1)%2=1 by omega,hm,hd,beq_iff_eq,decide_eq_true_eq,
    Bool.and_eq_true,if_true,show (1:ℕ) ≠ 0 by decide,if_false]
  let k := if z = 0 then n/4 else n%4
  have hk : n < 16 → k ≤ 3 := by unfold k;split <;> omega
  change (if n < 16 ∧ j.val = k+1 then 6+z else
    if j.val-(if n < 16 ∧ k < j.val then 1 else 0) = 0 then 8+z*2
    else tag t z (j.val-(if n < 16 ∧ k < j.val then 1 else 0)-1) ^^^ 1) = _ ∧
    (if n < 16 ∧ j.val = k then 6+z else
    if j.val-(if n < 16 ∧ k < j.val then 1 else 0) = 3 then 9+z*2
    else tag t z (j.val-(if n < 16 ∧ k < j.val then 1 else 0))) = _
  have hole' : (hole n z).val = if n < 16 then k else 3 := rfl
  clear he hsz hd hm
  by_cases hn : n < 16
  · specialize hk hn
    simp only [start,last,stop,first,old,hole',size,hn,true_and,if_true] at hj ⊢
    constructor
    all_goals repeat' first | rfl | omega | split
  · simp only [start,last,stop,first,old,hole',size,hn,false_and,if_false] at hj ⊢
    constructor
    all_goals repeat' first | rfl | omega | split

theorem tag_slot (t n z : ℕ) (i : Fin 3) :
    first t n z (slot n z i).val = tag t z i.val ∧
    last t n z (slot n z i).val = tag t z i.val ^^^ 1 := by
  simp [first,last,(slot_val n z i).1,(slot_val n z i).2]

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {z : ℕ} {R : Row p 3} {C : Cut R n z} {P : ℕ → V} {B : ℕ → Stick G}

noncomputable def piece (C : Cut R n z) (t : ℕ) (i : Fin (size n+1)) :=
  stickOf (C.row.gap i) (start t n z i.val) (stop t n z i.val)

structure Lane (C : Cut R n z) (t : ℕ) (P : ℕ → V) (B : ℕ → Stick G) : Prop where
  path : p.IsPath
  front : a = P (8+z*2)
  back : b = P (9+z*2)
  enter : ∀ i, p.getVert (C.row.cell i).lo = P (first t n z i.val)
  leave : ∀ i, p.getVert (C.row.cell i).hi = P (last t n z i.val)
  lab : ∀ i : Fin (size n), last t n z i.val/2 = first t n z i.val/2
  inside : ∀ i, ∀ x ∈ (C.row.cell i).path.support,
    ∃ m < size n, x ∈ (B m).path.support
  cover : ∀ m < size n, ∀ x ∈ (B m).path.support, x ∈ p.support →
    ∃ i, x ∈ (C.row.cell i).path.support ∧ first t n z i.val/2 = m

namespace Lane
variable (h : Lane C t P B)
include h

theorem place (j : Fin (size n+1)) : Place P t n (num n z j.val) (piece C t j) := by
  refine ⟨?_,?_,(tags t n z j).1.symm,(tags t n z j).2.symm,(C.row.gap j).simple h.path⟩
  · change p.getVert (C.row.start j) = P (start t n z j.val)
    unfold Row.start start
    split
    · exact h.leave _
    · exact (getVert_zero _).trans h.front
  · change p.getVert (C.row.finish j) = P (stop t n z j.val)
    unfold Row.finish stop
    split
    · exact h.enter _
    · exact (getVert_length _).trans h.back

theorem touches {x : V} {i : Fin (size n)} {j : Fin (size n+1)}
    (hx : x ∈ (C.row.cell i).path.support) (hy : x ∈ (piece C t j).path.support) :
    Touch (piece C t j) (first t n z i.val/2) x := by
  have hp := h.path
  have label := h.lab
  obtain ⟨u,h₁,h₂,rfl⟩ := (C.row.cell i).mem.mp hx
  obtain ⟨v,h₃,h₄,he⟩ := (C.row.gap j).mem.mp hy
  have hv := at_inj hp (h₄.trans (C.row.gap j).bound) (h₂.trans (C.row.cell i).bound) he
  subst v
  change C.row.start j ≤ u at h₃
  change u ≤ C.row.finish j at h₄
  rcases lt_or_ge i.val j.val with h|h
  · have hle := C.row.before i j h
    have hu : u = C.row.start j := by omega
    have hj : i.val+1 = j.val := by
      by_contra heq
      let k : Fin (size n) := ⟨i.val+1,by omega⟩
      have h₅ := C.row.sep i k (by simp only [Fin.lt_def,k];omega)
      have h₆ := C.row.before k j (by dsimp [k];omega)
      have := (C.row.cell k).le
      omega
    left
    refine ⟨?_,congrArg p.getVert hu⟩
    change start t n z j.val/2 = _
    rw [start,if_pos (by omega),show j.val-1=i.val by omega,label i]
  · have hle := C.row.after i j h
    have hu : u = C.row.finish j := by omega
    have hj : j.val = i.val := by
      by_contra heq
      let k : Fin (size n) := ⟨j.val,by omega⟩
      have h₅ := C.row.sep k i (by simp only [Fin.lt_def,k];omega)
      have h₆ := C.row.after k j le_rfl
      have := (C.row.cell k).le
      omega
    right
    left
    refine ⟨?_,congrArg p.getVert hu⟩
    change stop t n z j.val/2 = _
    rw [stop,if_pos (by omega),hj]

theorem contact {m : ℕ} (hm : m < size n) {x : V} {j : Fin (size n+1)}
    (hx : x ∈ (B m).path.support) (hy : x ∈ (piece C t j).path.support) :
    Touch (piece C t j) m x := by
  obtain ⟨i,hi,he⟩ := h.cover m hm x hx ((C.row.gap j).subset hy)
  rw [← he]
  exact h.touches hi hy

theorem overlap {i j : Fin (size n+1)} (ne : i ≠ j) {x : V}
    (hx : x ∈ (piece C t i).path.support) (hy : x ∈ (piece C t j).path.support) :
    ∃ m < size n, x ∈ (B m).path.support := by
  have hp := h.path
  by_cases hex : ∃ i, x ∈ (C.row.cell i).path.support
  · obtain ⟨i,hi⟩ := hex
    exact h.inside i x hi
  obtain ⟨u,h₁,h₂,rfl⟩ := (C.row.gap i).mem.mp hx
  obtain ⟨v,h₃,h₄,he⟩ := (C.row.gap j).mem.mp hy
  have hu := h₂.trans (C.row.gap i).bound
  have hv := at_inj hp (h₄.trans (C.row.gap j).bound) hu he
  subst v
  have no : ¬ C.row.On u := by
    rw [C.row.mem_iff hu hp]
    exact hex
  have eq := (C.row.classify hu no).unique (Row.free_of_gap h₁ h₂ no) (Row.free_of_gap h₃ h₄ no)
  exact (ne eq).elim

end Lane

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {R : Row p 3} {S : Row q 3} {C : Cut R n 0} {E : Cut S n 1}
variable {P : ℕ → V} {B : ℕ → Stick G}

structure Stage (C : Cut R n 0) (E : Cut S n 1) (t : ℕ) (P : ℕ → V) (B : ℕ → Stick G) : Prop where
  one : Lane C t P B
  two : Lane E t P B
  marked : ∀ i < size n, Place P t n i (B i)
  apart : ∀ i < size n, ∀ j < size n, ∀ x ∈ (B i).path.support, x ∈ (B j).path.support → i = j
  common : ∀ x ∈ p.support, x ∈ q.support → ∃ m < size n, x ∈ (B m).path.support

noncomputable def arc (C : Cut R n 0) (E : Cut S n 1) (t : ℕ) (B : ℕ → Stick G)
    (i : ℕ) : Stick G :=
  if h : 4 ≤ i ∧ i < 4+(size n+1) then piece C t ⟨i-4,by omega⟩ else
  if h : 4+(size n+1) ≤ i ∧ i < 4+2*(size n+1) then piece E t ⟨i-(4+(size n+1)),by omega⟩ else
  B i

theorem small_size (n : ℕ) : 3 ≤ size n ∧ size n ≤ 4 := by unfold size; split <;> omega

theorem arc_core (C : Cut R n 0) (E : Cut S n 1) (t : ℕ) (B : ℕ → Stick G)
    (i : ℕ) (hi : i < size n) : arc C E t B i = B i := by
  have := small_size n
  rw [arc,dif_neg (by omega),dif_neg (by omega)]

theorem arc_one (C : Cut R n 0) (E : Cut S n 1) (t : ℕ) (B : ℕ → Stick G)
    (i : Fin (size n+1)) : arc C E t B (num n 0 i.val) = piece C t i := by
  simp [arc,num,i.isLt]

theorem arc_two (C : Cut R n 0) (E : Cut S n 1) (t : ℕ) (B : ℕ → Stick G)
    (i : Fin (size n+1)) : arc C E t B (num n 1 i.val) = piece E t i := by
  simp only [arc,num,one_mul]
  rw [dif_neg (by omega),dif_pos (by omega)]
  exact congrArg (piece E t) (Fin.ext (by dsimp;omega))

theorem id_cases {i : ℕ} (hi : validID n (2*i)) :
    i < size n ∨ (∃ j : Fin (size n+1), i = num n 0 j.val) ∨
    (∃ j : Fin (size n+1), i = num n 1 j.val) := by
  have hb : i < size n ∨ 4 ≤ i ∧ i < 4+2*(size n+1) := by
    unfold validID at hi
    unfold size
    split_ifs at * <;> omega
  rcases hb with h|h
  · exact .inl h
  right
  by_cases hh : i < 4+(size n+1)
  · exact .inl ⟨⟨i-4,by omega⟩,by simp [num];omega⟩
  · exact .inr ⟨⟨i-(4+(size n+1)),by omega⟩,by simp only [num,one_mul];omega⟩

namespace Stage

variable (A : Stage C E t P B)
include A

theorem place {i : ℕ} (hi : validID n (2*i)) : Place P t n i (arc C E t B i) := by
  rcases id_cases hi with h|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [arc_core _ _ _ _ _ h]
    exact A.marked _ h
  · rw [arc_one]
    exact A.one.place j
  · rw [arc_two]
    exact A.two.place j

theorem touch {i m : ℕ} (hi : validID n (2*i)) (hm : m < size n) {x : V}
    (hx : x ∈ (arc C E t B i).path.support) (hy : x ∈ (B m).path.support) :
    Touch (arc C E t B i) m x := by
  rcases id_cases hi with h|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [arc_core _ _ _ _ _ h] at hx ⊢
    have he := A.apart _ h _ hm x hx hy
    have := small_size n
    right; right
    rw [(A.marked i h).left,(A.marked i h).right,tip,tip,if_pos (by omega),if_pos (by omega)]
    omega
  · rw [arc_one] at hx ⊢
    exact A.one.contact hm hy hx
  · rw [arc_two] at hx ⊢
    exact A.two.contact hm hy hx

theorem crossing {i j : ℕ} (hi : validID n (2*i)) (hj : validID n (2*j))
    (ne : i ≠ j) {x : V} (hx : x ∈ (arc C E t B i).path.support)
    (hy : x ∈ (arc C E t B j).path.support) :
    ∃ m < size n, x ∈ (B m).path.support := by
  rcases id_cases hi with h|h|h
  · rw [arc_core _ _ _ _ _ h] at hx
    exact ⟨_,h,hx⟩
  all_goals
    rcases id_cases hj with k|k|k
    · rw [arc_core _ _ _ _ _ k] at hy
      exact ⟨_,k,hy⟩
    all_goals
      obtain ⟨u,rfl⟩ := h
      obtain ⟨v,rfl⟩ := k
      first | rw [arc_one C E t B u] at hx | rw [arc_two C E t B u] at hx
      first | rw [arc_one C E t B v] at hy | rw [arc_two C E t B v] at hy
  · exact A.one.overlap (fun he => ne (by rw [he])) hx hy
  · exact A.common _ ((C.row.gap u).subset hx) ((E.row.gap v).subset hy)
  · exact A.common _ ((C.row.gap v).subset hy) ((E.row.gap u).subset hx)
  · exact A.two.overlap (fun he => ne (by rw [he])) hx hy

noncomputable def board (A : Stage C E t P B) : Board G t n where
  pt := P
  arc := arc C E t B
  mark i hi := A.place hi
  meet i j hi hj ne x hx hy := by
    obtain ⟨m,hm,he⟩ := A.crossing hi hj ne hx hy
    exact ⟨m,hm.trans_le (small_size n).2,A.touch hi hm hx he,A.touch hj hm hy he⟩

end Stage

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {R : Row p 3} {S : Row q 3} {C : Cut R n 0} {E : Cut S n 1}
variable {P : ℕ → V} {B : ℕ → Stick G}

theorem make_lane {z : ℕ} (hz : z < 2) (D : Cut R n z)
    (hp : p.IsPath) (fr : a = P (8+z*2)) (bk : b = P (9+z*2))
    (σ : Equiv.Perm (Fin 3))
    (h : ∀ i, p.getVert (R.cell i).lo = P (tag t z i.val) ∧
      p.getVert (R.cell i).hi = P (tag t z i.val ^^^ 1) ∧
      tag t z i.val / 2 = (σ i).val ∧ (tag t z i.val ^^^ 1) / 2 = (σ i).val ∧
      ∀ x, x ∈ (R.cell i).path.support ↔ x ∈ (B (σ i).val).path.support)
    (hw : n < 16 → p.getVert D.pos = P (6+z) ∧ p.getVert D.pos ∈ (B 3).path.support ∧
      ∀ x ∈ (B 3).path.support, x ∈ p.support → x = p.getVert D.pos) :
    Lane D t P B := by
  have he (i : Fin (size n)) :
      p.getVert (D.part i).lo = P (first t n z i.val) ∧
      p.getVert (D.part i).hi = P (last t n z i.val) ∧
      last t n z i.val/2 = first t n z i.val/2 := by
    rcases slot_cases n z i with ⟨i,rfl⟩|⟨hn,hi⟩
    · rw [D.regular,(tag_slot ..).1,(tag_slot ..).2]
      obtain ⟨l,r,a,b,_⟩ := h i
      exact ⟨l,r,b.trans a.symm⟩
    · rw [D.extra hi,first,last,if_pos hi,if_pos hi]
      exact ⟨(hw hn).1,(hw hn).1,rfl⟩
  have hs := small_size n
  refine ⟨hp,fr,bk,fun i => (he i).1,fun i => (he i).2.1,fun i => (he i).2.2,?_,?_⟩
  · intro i x hx
    change x ∈ (D.part i).path.support at hx
    rcases slot_cases n z i with ⟨i,rfl⟩|⟨hn,hi⟩
    · rw [D.regular] at hx
      exact ⟨_,(σ i).isLt.trans_le hs.1,((h i).2.2.2.2 x).mp hx⟩
    · rw [D.extra hi,Section.mem] at hx
      obtain ⟨k,hk,hl,rfl⟩ := hx
      have hke : k = D.pos := le_antisymm hl hk
      subst k
      exact ⟨3,by simp [size,hn],(hw hn).2.1⟩
  · intro m hm x hx hy
    by_cases hl : m < 3
    · let i := σ.symm ⟨m,hl⟩
      have eq : (σ i).val = m := by simp [i]
      refine ⟨slot n z i,?_,by rw [(tag_slot ..).1,(h i).2.2.1,eq]⟩
      change x ∈ (D.part _).path.support
      rw [D.regular,(h i).2.2.2.2,eq]
      exact hx
    · have hn : n < 16 := by unfold size at hm;split at hm <;> omega
      have eq : m = 3 := by omega
      subst m
      let j : Fin (size n) := ⟨(hole n z).val,by rw [size,if_pos hn];exact (hole n z).isLt⟩
      refine ⟨j,?_,by rw [first,if_pos (show j.val = (hole n z).val from rfl)];omega⟩
      change x ∈ (D.part j).path.support
      rw [D.extra (j := j) rfl,(hw hn).2.2 x hx hy]
      exact start_mem_support _

def cores (R : Row p 3) (r : G.Walk e f) (i : ℕ) : Stick G :=
  if h : i < 3 then stickOf (R.cell ⟨i,h⟩) (2*i) (2*i+1) else ⟨6,7,e,f,r⟩

def point (R : Row p 3) (_q : G.Walk c d) (_r : G.Walk e f) (i : ℕ) :=
  if i < 6 then
    let j : Fin 3 := ⟨i/2%3,by omega⟩
    if i%2 = 0 then p.getVert (R.cell j).lo else p.getVert (R.cell j).hi
  else if i = 6 then e else if i = 7 then f else if i = 8 then a else if i = 9 then b
  else if i = 10 then c else d

theorem cores_eq (R : Row p 3) (r : G.Walk e f) (i : Fin 3) :
    cores R r i.val = stickOf (R.cell i) (2*i.val) (2*i.val+1) := by
  rw [cores,dif_pos i.isLt]

structure Cord (C : Cut R n 0) (E : Cut S n 1) (r : G.Walk e f) : Prop where
  path : r.IsPath
  fst : p.getVert C.pos = e
  snd : q.getVert E.pos = f
  firstOnly : ∀ x ∈ r.support, x ∈ p.support → x = p.getVert C.pos
  lastOnly : ∀ x ∈ r.support, x ∈ q.support → x = q.getVert E.pos

theorem left_lane (hp : p.IsPath) (hw : n < 16 → Cord C E r) :
    Lane C t (point R q r) (cores R r) := by
  refine make_lane (by decide) _ hp rfl rfl (Equiv.refl _) ?_ ?_
  · intro i
    rw [Equiv.refl_apply,cores_eq]
    simp only [tag,if_true]
    fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  · intro hn
    refine ⟨(hw hn).fst,?_,(hw hn).firstOnly⟩
    rw [(hw hn).fst]
    exact start_mem_support r

theorem right_lane (hq : q.IsPath) (hen : Encoding R S t) (hw : n < 16 → Cord C E r) :
    Lane E t (point R q r) (cores R r) := by
  obtain ⟨σ,hσ⟩ := hen
  refine make_lane (by decide) _ hq rfl rfl σ ?_ ?_
  · intro i
    obtain ⟨he,hh⟩ := hσ i
    rw [cores_eq]
    simp only [tag,one_ne_zero,if_false,side,he]
    split at hh
    next h =>
      have hm (x : V) := (hh.mem x).symm
      obtain ⟨hu,hv,_⟩ := hh
      simp only [h,if_true]
      refine ⟨hv.symm.trans ?_,hu.symm.trans ?_,?_,?_,fun x => ?_⟩
      · generalize σ i = j;fin_cases j <;> rfl
      · generalize σ i = j;fin_cases j <;> rfl
      · omega
      · generalize σ i = j;fin_cases j <;> rfl
      · simpa [stickOf] using hm x
    next h =>
      have hm (x : V) := (hh.mem x).symm
      obtain ⟨hu,hv,_⟩ := hh
      simp only [h,Bool.false_eq_true,if_false,add_zero]
      refine ⟨hu.symm.trans ?_,hv.symm.trans ?_,?_,?_,fun x => hm x⟩
      · generalize σ i = j;fin_cases j <;> rfl
      · generalize σ i = j;fin_cases j <;> rfl
      · omega
      · generalize σ i = j;fin_cases j <;> rfl
  · intro hn
    refine ⟨(hw hn).snd,?_,(hw hn).lastOnly⟩
    rw [(hw hn).snd]
    exact end_mem_support r

theorem assemble (hp : p.IsPath) (hq : q.IsPath) (ht : Tracks R q) (hen : Encoding R S t)
    (hw : n < 16 → Cord C E r) : Stage C E t (point R q r) (cores R r) := by
  have sz := small_size n
  have big (i : ℕ) (hi : i < size n) (h : ¬ i < 3) : i = 3 ∧ n < 16 := by
    unfold size at hi
    split at hi <;> omega
  have excl (i : Fin 3) (hn : n < 16) (x : V) (hx : x ∈ (R.cell i).path.support)
      (hy : x ∈ r.support) : False := by
    have he := (hw hn).firstOnly x hy ((R.cell i).subset hx)
    rw [he] at hx
    exact (C.free hn).not_on ((R.mem_iff C.bound hp).mpr ⟨_,hx⟩)
  refine ⟨left_lane hp hw,right_lane hq hen hw,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < 3
    · let j : Fin 3 := ⟨i,h⟩
      change Place _ _ _ j.val (cores _ _ j.val)
      rw [cores_eq]
      refine ⟨?_,?_,?_,?_,(R.cell j).simple hp⟩ <;> simp only [stickOf] <;>
        generalize j = k <;> fin_cases k <;> exact rfl
    · obtain ⟨rfl,hn⟩ := big i hi h
      exact ⟨rfl,rfl,rfl,rfl,(hw hn).path⟩
  · intro i hi j hj x hx hy
    by_cases h : i < 3
    · rw [cores,dif_pos h] at hx
      by_cases k : j < 3
      · rw [cores,dif_pos k] at hy
        let u : Fin 3 := ⟨i,h⟩
        let v : Fin 3 := ⟨j,k⟩
        obtain ⟨l,h₁,h₂,rfl⟩ := (R.cell u).mem.mp hx
        obtain ⟨m,h₃,h₄,he⟩ := (R.cell v).mem.mp hy
        have := at_inj hp (h₄.trans (R.cell v).bound) (h₂.trans (R.cell u).bound) he
        rcases lt_trichotomy u v with hl|he|hl
        · have := R.sep _ _ hl
          omega
        · exact congrArg Fin.val he
        · have := R.sep _ _ hl
          omega
      · rw [cores,dif_neg k] at hy
        exact (excl ⟨i,h⟩ (big j hj k).2 _ hx hy).elim
    · rw [cores,dif_neg h] at hx
      by_cases k : j < 3
      · rw [cores,dif_pos k] at hy
        exact (excl ⟨j,k⟩ (big i hi h).2 _ hy hx).elim
      exact (big i hi h).1.trans (big j hj k).1.symm
  · intro x hx hy
    obtain ⟨i,hi⟩ := ht.cover x hx hy
    exact ⟨i.val,i.isLt.trans_le sz.1,by rw [cores_eq];exact hi⟩

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {R : Row p 3} {S : Row q 3} {C : Cut R n 0} {E : Cut S n 1}
variable {w : ℕ}

theorem plan_sum (n : ℕ) (g : ℕ → ℕ) :
    score (plan n) g = 2 * (∑ i : Fin 3, g i.val) + (if n < 16 then 2*g 3 else 0) +
      (∑ j : Fin (size n+1), g (num n 0 j.val)) + ∑ j : Fin (size n+1), g (num n 1 j.val) := by
  unfold num
  by_cases h : n < 16
  · rw [show size n=4 by simp [size,h]]
    simp [plan,score,h,Fin.sum_univ_succ,List.range_succ]
    omega
  · rw [show size n=3 by simp [size,h]]
    simp [plan,score,h,Fin.sum_univ_succ,List.range_succ]
    omega

theorem equal_sum (h : Encoding R S t) :
    (∑ i, (R.cell i).path.length) = ∑ i, (S.cell i).path.length := by
  obtain ⟨σ,hσ⟩ := h
  rw [← Equiv.sum_comp σ (fun i => (R.cell i).path.length)]
  apply Finset.sum_congr rfl
  intro i _
  have he := (hσ i).2
  split at he
  · obtain ⟨ha,hb,hh⟩ := he
    simpa using congrArg Walk.length hh
  · obtain ⟨ha,hb,hh⟩ := he
    simpa using congrArg Walk.length hh

theorem total (A : Stage C E t (point R q r) (cores R r)) (h : Encoding R S t) :
    score (plan n) A.board.len = p.length+q.length+(if n < 16 then 2*r.length else 0) := by
  have s1 (i : Fin 3) : A.board.len i.val = (R.cell i).path.length := by
    change (arc C E t (cores R r) i.val).path.length = _
    rw [arc_core _ _ _ _ _ (i.isLt.trans_le (small_size n).1),cores_eq]
    rfl
  have s2 (j : Fin (size n+1)) : A.board.len (num n 0 j.val) = (C.row.gap j).path.length := by
    change (arc C E t (cores R r) _).path.length = _
    rw [arc_one C E t _ j]
    rfl
  have s3 (j : Fin (size n+1)) : A.board.len (num n 1 j.val) = (E.row.gap j).path.length := by
    change (arc C E t (cores R r) _).path.length = _
    rw [arc_two C E t _ j]
    rfl
  have extra : (if n < 16 then 2*A.board.len 3 else 0) = if n < 16 then 2*r.length else 0 := by
    split
    next hn =>
      change 2*(arc C E t (cores R r) 3).path.length = _
      rw [arc_core _ _ _ _ _ (by simp [size,hn])]
      rfl
    · rfl
  rw [plan_sum,extra]
  simp only [s1,s2,s3]
  have a := C.row.total
  have b := E.row.total
  rw [C.sum,equal_sum h] at a
  rw [E.sum] at b
  rw [equal_sum h]; omega

theorem reroute (A : Stage C E t (point R q r) (cores R r)) (h : Encoding R S t)
    (hc : cert t n w = true) :
    ∃ a b c d : V, ∃ l : G.Walk a b, ∃ m : G.Walk c d,
      A.board.Follows (seq t n w 0) l ∧
      A.board.Follows (seq t n w (if n < 16 then 5 else 4)) m ∧
      l.length+m.length = p.length+q.length+(if n < 16 then 2*r.length else 0) := by
  obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  obtain ⟨_,_,l,sl⟩ := A.board.run (seq_ne _ _ _ _) hl
  obtain ⟨_,_,m,sm⟩ := A.board.run (seq_ne _ _ _ _) hm
  exact ⟨_,_,_,_,l,m,sl,sm,by rw [sl.len,sm.len,scores hc,total A h]⟩

theorem barred (hp : IsLongestPath p) (hq : IsLongestPath q) (ht : Tracks R q)
    (hen : Encoding R S t) (hn : n < 16) (hw : Cord C E r) (pos : 0 < r.length)
    (hc : cert t n w = true) : False := by
  obtain ⟨_,_,_,_,l,m,hl,hm,he⟩ := reroute (assemble hp.1 hq.1 ht hen (fun _ => hw)) hen hc
  have := hp.2 _ _ _ hl.path
  have := hq.2 _ _ _ hm.path
  rw [if_pos hn] at he
  omega

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {R T : Row p 3} {S : Row q 3} {v : ℕ}

def Located (R T : Row p 3) (v : ℕ) : Prop :=
  ∀ i j : Fin 3, ((T.cell i).hi < (R.cell j).lo ↔ digit v i.val ≤ j.val) ∧
    ((T.cell i).hi < (R.cell j).lo ∨ (R.cell j).hi < (T.cell i).lo)

theorem loc (D : Frame p q r) (hn : ¬ Together p q r) :
    Located D.X.right D.X.left (west D.X.word.val) ∧
    Located D.Y.left D.Y.right (east D.Y.word.val) := by
  exact ⟨fun i j => ⟨(D.X.order i j).1,(D.xR.separate D.xL hn j i).symm⟩,
    fun i j => ⟨(D.Y.order j i).2,D.yR.separate D.yL (rotate hn) i j⟩⟩

def getGap (v : ℕ) (i : Fin 3) : Fin 4 :=
  ⟨digit v i.val,Nat.lt_succ_of_le (Nat.and_le_right ..)⟩

theorem locate (h : Located R T v) (i : Fin 3) {k : ℕ}
    (l : (T.cell i).lo ≤ k) (u : k ≤ (T.cell i).hi) : R.Free (getGap v i) k := by
  refine ⟨u.trans (T.cell i).bound,fun j => ?_⟩
  obtain ⟨eq,sep⟩ := h i j
  exact ⟨fun hj => (sep.resolve_left (mt eq.mp (not_le.mpr hj))).trans_le l,
    fun hj => u.trans_lt (eq.mpr hj)⟩

theorem gap_of_mem (h : Located R T v) (i : Fin 3) (x : V)
    (hx : x ∈ (T.cell i).path.support) :
    ∃ k, R.Free (getGap v i) k ∧ p.getVert k = x := by
  obtain ⟨k,l,u,rfl⟩ := (T.cell i).mem.mp hx
  exact ⟨k,locate h i l u,rfl⟩

theorem next_to : ∀ (a : Fin 9) (x y : Fin 3),
    (contacts a.val).testBit (x.val*3+y.val) = true →
    (index a (.inr x)).val+1 = (index a (.inl y)).val ∨
    (index a (.inl y)).val+1 = (index a (.inr x)).val := by decide +kernel

theorem undo : ∀ (t : Fin 48) (i : Fin 3),
    digit (unperm (t.val/8)) (digit (perm (t.val/8)) i.val) = i.val := by decide +kernel

theorem transfer (h : Encoding R S t) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, digit (perm (t/8)) i.val = (σ i).val ∧
      Alike (R.cell (σ i)).path (S.cell i).path := by
  obtain ⟨σ,hs⟩ := h
  refine ⟨σ,fun i => ⟨(hs i).1,?_⟩⟩
  have hi := (hs i).2
  split at hi
  · exact .inr hi
  · exact .inl hi

theorem gap_interior {n : ℕ} (R : Row p n) (j : Fin (n+1)) {k : ℕ}
    (l : R.start j < k) (u : k < R.finish j) : R.Free j k := by
  refine ⟨u.le.trans (R.finish_le j),fun i => ⟨fun h => (R.before i j h).trans_lt l,
    fun h => u.trans_le (R.after i j h)⟩⟩

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

def Across (D : Frame p q r) (i j : Side) :=
    ∃ x y : V, ∃ w : G.Walk x y, x ∈ (source D.Z i).path.support ∧
      y ∈ (source D.Z j).path.support ∧ w.IsPath ∧ 0 < w.length ∧
      ∀ z ∈ w.support, z ∈ p.support ∨ z ∈ q.support → z = x ∨ z = y

theorem along (D : Frame p q r) (hr : r.IsPath) (i j : Side)
    (hh : (index D.Z.word i).val+1 = (index D.Z.word j).val) : Across D i j := by
  let M := merged D.Z
  let g := (index D.Z.word i).succ
  have ge : g = (index D.Z.word j).castSucc := Fin.ext hh
  have hs : M.start g = (source D.Z i).hi := by
    simp only [M,g,Row.start_succ,merged_cell]
  have he : M.finish g = (source D.Z j).lo := by
    rw [ge,Row.finish_cast]
    exact congrArg Section.lo (merged_cell ..)
  refine ⟨_,_,(M.gap g).path,?_,?_,(M.gap g).simple hr,
    M.positive g (by simp [g]) (by rw [ge];exact (index D.Z.word j).isLt),?_⟩
  · change r.getVert (M.start g) ∈ _
    rw [hs]
    exact end_mem_support _
  · change r.getVert (M.finish g) ∈ _
    rw [he]
    exact start_mem_support _
  intro z hz h
  obtain ⟨k,l,u,rfl⟩ := (M.gap g).mem.mp hz
  rcases l.eq_or_lt with rfl|hl
  · exact .inl rfl
  rcases u.eq_or_lt with h'|hu
  · exact .inr (congrArg r.getVert h')
  have hf := gap_interior M g hl hu
  exfalso
  apply hf.not_on
  rw [M.mem_iff hf.1 hr]
  rcases h with h|h
  · obtain ⟨m,hm⟩ := D.zR.cover _ (r.getVert_mem_support k) h
    exact ⟨index D.Z.word (.inr m),by unfold M;rw [merged_cell];exact hm⟩
  · obtain ⟨m,hm⟩ := D.zL.cover _ (r.getVert_mem_support k) h
    exact ⟨index D.Z.word (.inl m),by unfold M;rw [merged_cell];exact hm⟩

theorem across (D : Frame p q r) (hr : r.IsPath) (i j : Fin 3)
    (hh : (contacts D.Z.word.val).testBit (i.val*3+j.val) = true) : Across D (.inr i) (.inl j) := by
  rcases next_to _ _ _ hh with h|h
  · exact along D hr _ _ h
  obtain ⟨x,y,w,hx,hy,hw,hl,h⟩ := along D hr _ _ h
  refine ⟨_,_,w.reverse,hy,hx,hw.reverse,by simpa using hl,?_⟩
  intro z hz hc
  exact (h z (by simpa using hz) hc).symm

theorem connector (D : Frame p q r) (hr : r.IsPath) (hn : ¬ Together p q r)
    (i j : Fin 3) (hh : (contacts D.Z.word.val).testBit (i.val*3+j.val) = true) :
    let n := position D.X.word.val D.Y.word.val D.u.val D.v.val i.val j.val
    n < 16 ∧ ∃ (C : Cut D.X.right n 0) (E : Cut D.Y.left n 1) (x y : V) (w : G.Walk x y),
      Cord C E w ∧ 0 < w.length := by
  obtain ⟨x,y,w,hx,hy,hw,hl,h⟩ := across D hr i j hh
  obtain ⟨σ,hσ⟩ := transfer D.zx
  obtain ⟨τ,hτ⟩ := transfer D.yz
  let k := σ.symm i
  have hki : σ k = i := σ.apply_symm_apply i
  have he : digit (unperm (D.v.val/8)) i.val = k.val := by
    have eq := (hσ k).1
    rw [hki] at eq
    rw [← eq,undo D.v k]
  have xx : x ∈ (D.X.left.cell k).path.support := by
    apply ((hσ k).2.mem _).mp
    rw [hki]
    exact hx
  have yy : y ∈ (D.Y.right.cell (τ j)).path.support := ((hτ j).2.mem _).mpr hy
  obtain ⟨l,r'⟩ := loc D hn
  obtain ⟨u,hu,hu'⟩ := gap_of_mem l k _ xx
  obtain ⟨v,hv,hv'⟩ := gap_of_mem r' (τ j) _ yy
  let U := getGap (west D.X.word.val) k
  let W := getGap (east D.Y.word.val) (τ j)
  let n := U.val*4+W.val
  have hn' : n < 16 := by unfold n;omega
  have h0 : hole n 0 = U := by
    apply Fin.ext
    simp only [hole,if_pos hn',if_true]
    unfold n; omega
  have h1 : hole n 1 = W := by
    apply Fin.ext
    simp only [hole,if_pos hn',one_ne_zero,if_false]
    unfold n; omega
  dsimp only [position]
  rw [he,(hτ j).1]
  let C : Cut D.X.right n 0 := ⟨u,hu.1,fun _ => by rw [h0];exact hu⟩
  let E : Cut D.Y.left n 1 := ⟨v,hv.1,fun _ => by rw [h1];exact hv⟩
  refine ⟨hn',C,E,x,y,w,⟨hw,hu',hv',?_,?_⟩,hl⟩
  · intro z hz hp
    rcases h z hz (.inl hp) with rfl|rfl
    · exact hu'.symm
    exact (hn ⟨_,hp,D.zL.shared j hy,(D.Z.left.cell j).subset hy⟩).elim
  · intro z hz hq
    rcases h z hz (.inr hq) with rfl|rfl
    · exact (hn ⟨_,D.zR.shared i hx,hq,(D.Z.right.cell i).subset hx⟩).elim
    exact hv'.symm

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem closed : ∀ (t : Fin 48) (n : Fin 16),
    (blocked t.val).testBit n.val = true → reconnect t.val n.val = 0 := by decide +kernel


theorem forbid (D : Frame p q r) (hp : IsLongestPath p) (hq : IsLongestPath q)
    (hr : IsLongestPath r) (hn : ¬ Together p q r)
    (x : ℕ) (hx : x < 3) (y : ℕ) (hy : y < 3)
    (hh : (contacts D.Z.word.val).testBit (x*3+y) = true) :
    let n := position D.X.word.val D.Y.word.val D.u.val D.v.val x y
    pairOK D.t.val n (reconnect D.t.val n) ≠ true := by
  obtain ⟨hs,C,E,_,_,w,hw,hl⟩ := connector D hr.1 hn ⟨x,hx⟩ ⟨y,hy⟩ hh
  let n := position D.X.word.val D.Y.word.val D.u.val D.v.val x y
  have ht := (Bool.and_eq_true_iff.mp (table _ D.t.isLt)).2
  have hc := List.all_eq_true.mp ht n (List.mem_range.mpr hs)
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · change pairOK D.t.val n (reconnect D.t.val n) ≠ true
    have eq : reconnect D.t.val n = 0 := closed D.t ⟨n,hs⟩ h
    rw [eq]
    intro bad
    have no : anyMask (2*5) (fun i => code 0 i /2) ≠ bits (2*5) := by decide +kernel
    simp only [pairOK,if_pos (show n < 16 from hs),Bool.and_eq_true,beq_iff_eq] at bad
    exact no bad.1.1
  · exact (barred hp hq D.xR D.xy hs hw hl h).elim

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {R T : Row p 3} {S : Row q 3} {v : ℕ}

theorem edge_of_section (B : Section p) {i : ℕ} (hi : i < B.path.length) :
    edgeAt B.path i = edgeAt p (B.lo+i) := by
  rw [Section.length] at hi
  unfold edgeAt Section.path
  rw [slice_get B.le hi.le,slice_get B.le hi,add_assoc]

theorem section_edges (B : Section p) : B.path.edges ⊆ p.edges := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_edge.mp he
  apply mem_edge.mpr
  exact ⟨B.lo+i,by rw [Section.length] at hi;have := B.bound; omega,(edge_of_section B hi).symm⟩

def Shared (T : Row p 3) (q : G.Walk c d) : Prop :=
  ∀ i, (T.cell i).path.edges ⊆ q.edges

theorem shared_edges (h : Encoding R S t) : Shared R q ∧ Shared S p := by
  obtain ⟨σ,hs⟩ := transfer h
  have e (i : Fin 3) (x : Sym2 V) :
      x ∈ (R.cell (σ i)).path.edges ↔ x ∈ (S.cell i).path.edges := by
    rcases (hs i).2 with ⟨ha,hb,hh⟩|⟨ha,hb,hh⟩
    · rw [← hh,edges_copy]
    · have eq := congrArg Walk.edges hh
      rw [edges_copy,edges_reverse] at eq
      rw [eq,List.mem_reverse]
  constructor
  · intro i x hx
    obtain ⟨k,rfl⟩ := σ.surjective i
    exact section_edges (S.cell k) ((e k _).mp hx)
  · intro i x hx
    exact section_edges (R.cell (σ i)) ((e i _).mpr hx)

-- Within an ordinary gap, each contact component with the third path
-- ends at a different cell endpoint. This bounds the cost of any splice.
theorem charge (hp : p.IsPath) (ht : Tracks T r) (hs : Shared T r) (loc : Located R T v)
    (j : Fin 4) {k : ℕ} (hk : k ∈ ends (R.gap j).path r) :
    ∃ i : Fin 3, digit v i.val = j.val ∧ (T.cell i).hi = (R.gap j).lo+k := by
  obtain ⟨hl,hno⟩ := Finset.mem_filter.mp hk
  obtain ⟨hb,hx⟩ := hit_iff.mp hl
  let A := R.gap j
  change k ≤ A.path.length at hb
  rw [Section.length] at hb
  change (slice p A.le).getVert k ∈ _ at hx
  rw [slice_get A.le hb] at hx
  obtain ⟨i,hi⟩ := ht.cover _ (p.getVert_mem_support _) hx
  obtain ⟨m,l,u,he⟩ := (T.cell i).mem.mp hi
  have heq := at_inj hp (u.trans (T.cell i).bound)
    (show A.lo+k ≤ p.length by have := A.bound;have := A.le;omega) he
  subst m
  have hf := locate loc i l u
  have hgap : getGap v i = j := (R.classify hf.1 hf.not_on).unique hf
    (Row.free_of_gap (Nat.le_add_right _ _) (by change A.lo+k ≤ A.hi;have := A.le;omega) hf.not_on)
  refine ⟨i,congrArg Fin.val hgap,?_⟩
  apply le_antisymm _ u
  by_contra! hlt
  have hf' := locate loc i (T.cell i).le le_rfl
  rw [hgap] at hf'
  have hub : (T.cell i).hi ≤ A.hi := hf'.belongs.2
  have hk' : k < A.path.length := by rw [Section.length];omega
  apply hno
  refine ⟨hk',hs i ?_⟩
  rw [edge_of_section A hk']
  apply mem_edge.mpr
  have hm : A.lo+k-(T.cell i).lo < (T.cell i).path.length := by rw [Section.length];omega
  exact ⟨_,hm,by rw [edge_of_section _ hm,Nat.add_sub_of_le l]⟩

def tally (v j : ℕ) := ((List.range 3).filter (fun i => digit v i == j)).length

theorem meter (hp : p.IsPath) (ht : Tracks T r) (hs : Shared T r) (loc : Located R T v)
    (j : Fin 4) : width (R.gap j).path r ≤ tally v j.val := by
  rw [← ends_card ((R.gap j).simple hp),tally,← List.toFinset_card_of_nodup
    (List.nodup_range.filter _)]
  choose! g hg hg' using fun k (hk : k ∈ ends (R.gap j).path r) => charge hp ht hs loc j hk
  apply Finset.card_le_card_of_injOn (fun k => (g k).val)
  · intro k hk
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (g k).isLt,
      beq_iff_eq.mpr (hg k hk)⟩)
  · intro k hk l hl he
    have h : g k = g l := Fin.ext he
    have eq := hg' k hk
    rw [h,hg' l hl] at eq
    omega

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {w : ℕ}

def toll (a b i : ℕ) :=
  if i < 4 then 0 else countAt (if i-4 < 4 then a else b) (i-4)

theorem six : ∀ a b : Fin 9, score (plan 16) (toll a.val b.val) = 6 := by decide +kernel

theorem stops : ∀ t : Fin 48, (shifts t.val).all (fun w =>
    (List.range 3).all fun i => decide (finish t.val 16 (8 + code w i) < 8)) = true := by
  decide +kernel

theorem balance_score (t : Fin 48) (hw : w ∈ shifts t.val) (a b : ℕ) :
    score (ids (seq t.val 16 w 0)) (toll a b) = 3 → balancedAt w a b = true := by
  have h := List.all_eq_true.mp (stops t) w hw
  have lo (i : ℕ) (hi : i < 3) :
      toll a b (finish t.val 16 (8+code w i)/2) = 0 := by
    have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    rw [toll,if_pos (by omega)]
  have cost (i : ℕ) : toll a b ((8+code w i)/2) =
      countAt (if code w i/2 < 4 then a else b) (code w i/2) := by
    rw [toll,if_neg (by omega),show (8+code w i)/2-4=code w i/2 by omega]
  intro eq
  apply beq_iff_eq.mpr
  change toll a b ((8+code w 0)/2) + (toll a b (finish t.val 16 (8+code w 0)/2) +
    (toll a b ((8+code w 1)/2) + (toll a b (finish t.val 16 (8+code w 1)/2) +
    (toll a b ((8+code w 2)/2) + (toll a b (finish t.val 16 (8+code w 2)/2) +
    (toll a b ((8+code w 3)/2) + 0)))))) = 3 at eq
  rw [lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),zero_add,zero_add,zero_add,
    cost,cost,cost,cost] at eq
  exact eq

theorem mono (l : List ℕ) (g h : ℕ → ℕ) (hle : ∀ i ∈ l, g i ≤ h i) :
    score l g ≤ score l h := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [score,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hle _ (List.mem_cons_self ..))
      (ih fun j hj => hle j (List.mem_cons_of_mem _ hj))

theorem allowed {i : ℕ} (hi : i ∈ plan 16) : validID 16 (2*i) ∧
    (3 ≤ i → (plan 16).count i ≤ 1) := by
  change i ∈ [0,1,2,0,1,2,4,5,6,7,8,9,10,11] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem avoid (D : Frame p q r) (hn : ¬ Together p q r) (a : V) {i : ℕ}
    (hi : i < size 16) {x : V} (hx : x ∈ (cores D.X.right (nil : G.Walk a a) i).path.support) :
    x ∉ r.support := by
  have hb : i < 3 := hi
  rw [cores,dif_pos hb] at hx
  exact fun hr => hn ⟨x,(D.X.right.cell ⟨i,hb⟩).subset hx,D.xR.shared ⟨i,hb⟩ hx,hr⟩

def empty (R : Row p 3) (z : ℕ) : Cut R 16 z := ⟨0,Nat.zero_le _,fun h => by omega⟩

def idleWalk (_p : G.Walk a b) : G.Walk a a := nil

abbrev Base (D : Frame p q r) :=
  Stage (empty D.X.right 0) (empty D.Y.left 1) D.t.val
    (point D.X.right q (idleWalk p)) (cores D.X.right (idleWalk p))

theorem basic (D : Frame p q r) (hp : p.IsPath) (hq : q.IsPath) : Base D :=
  assemble hp hq D.xR D.xy (fun h => by omega)

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable {D : Frame p q r} {w : ℕ}

theorem upper (A : Base D) (hn : ¬ Together p q r) {i : ℕ} (hi : i ∈ plan 16) :
    A.board.rate r i ≤ toll D.X.word.val D.Y.word.val i := by
  have hor := loc D hn
  rcases id_cases (allowed hi).1 with h|⟨j,rfl⟩|⟨j,rfl⟩
  · have ne : meetV (A.board.arc i).path r = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
      change x ∈ (arc (empty D.X.right 0) (empty D.Y.left 1) D.t.val
        (cores D.X.right (idleWalk p)) i).path.support.toFinset at h1
      rw [arc_core _ _ _ _ _ h] at h1
      exact avoid D hn a h (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    simp [Board.rate,width,ne]
  · have h := meter A.one.path D.xL (shared_edges D.zx).2 hor.1 j
    change width (arc (empty D.X.right 0) (empty D.Y.left 1) D.t.val
      (cores D.X.right (idleWalk p)) (num 16 0 j.val)).path r ≤ _
    rw [arc_one _ _ _ _ j]
    change width ((empty D.X.right 0).row.gap j).path r ≤ _
    rw [Cut.plain]
    refine h.trans_eq ?_
    fin_cases j <;> rfl
  · have h := meter A.two.path D.yR (shared_edges D.yz).1 hor.2 j
    change width (arc (empty D.X.right 0) (empty D.Y.left 1) D.t.val
      (cores D.X.right (idleWalk p)) (num 16 1 j.val)).path r ≤ _
    rw [arc_two _ _ _ _ j]
    change width ((empty D.Y.left 1).row.gap j).path r ≤ _
    rw [Cut.plain]
    refine h.trans_eq ?_
    fin_cases j <;> rfl

theorem separate (A : Base D) (hn : ¬ Together p q r) (hc : cert D.t.val 16 w = true)
    {a' b' c' d' : V} {l : G.Walk a' b'} {m : G.Walk c' d'}
    (hl : A.board.Follows (seq D.t.val 16 w 0) l)
    (hm : A.board.Follows (seq D.t.val 16 w 4) m) : ¬ Together l m r := by
  rintro ⟨x,xl,xm,xr⟩
  obtain ⟨i,hi,xi⟩ := hl.sub _ xl
  obtain ⟨j,hj,xj⟩ := hm.sub _ xm
  have perm : (ids (seq D.t.val 16 w 0) ++ ids (seq D.t.val 16 w 4)).Perm (plan 16) :=
    List.isPerm_iff.mp (Bool.and_eq_true_iff.mp hc).2
  have ui := allowed (perm.mem_iff.mp (List.mem_append_left _ hi))
  have uj := allowed (perm.mem_iff.mp (List.mem_append_right _ hj))
  by_cases ne : i = j
  · subst j
    have hsmall : i < size 16 := by
      have hc := perm.count_eq i
      rw [List.count_append] at hc
      have := List.count_pos_iff.mpr hi
      have := List.count_pos_iff.mpr hj
      change i < 3
      by_contra! h
      have := ui.2 h
      omega
    change x ∈ (arc (empty D.X.right 0) (empty D.Y.left 1) D.t.val
      (cores D.X.right (idleWalk p)) i).path.support at xi
    rw [arc_core _ _ _ _ _ hsmall] at xi
    exact avoid D hn a hsmall xi xr
  obtain ⟨k,hk,hx⟩ := A.crossing ui.1 uj.1 ne xi xj
  exact avoid D hn a hk hx xr

end RankSeven.Segments.Replay

open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace RankSeven.Segments.Replay
open RankSeven.Segments.Net
open Separation
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}
variable {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}

variable {t n : ℕ}

variable [Fintype V]

theorem balance_required (hg : G.Connected) (D : Frame p q r)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hn : ¬ Together p q r) (w : ℕ) (hw : w ∈ shifts D.t.val) :
    balancedAt w D.X.word.val D.Y.word.val = true := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (table _ D.t.isLt)).1 w hw
  let A := basic D hp.1 hq.1
  obtain ⟨_,_,_,_,l,m,hl,hm,he⟩ := reroute A D.xy hc
  have hno := separate A hn hc hl hm
  have h1 := hp.2 _ _ _ hl.path
  have h2 := hq.2 _ _ _ hm.path
  rw [if_neg (lt_irrefl 16)] at he
  have hL : IsLongestPath l :=
    ⟨hl.path,fun _ _ _ h => (hp.2 _ _ _ h).trans (by omega)⟩
  have hM : IsLongestPath m :=
    ⟨hm.path,fun _ _ _ h => (hq.2 _ _ _ h).trans (by omega)⟩
  have minL : 3 ≤ width l r := by
    rw [width_flip,width]
    have := at_least_three hg hr hL hM (rotate (rotate hno))
    omega
  have minM : 3 ≤ width m r := by
    have := at_least_three hg hM hr hL (rotate hno)
    unfold width;omega
  let I := ids (seq D.t.val 16 w 0)
  let J := ids (seq D.t.val 16 w 4)
  let g := toll D.X.word.val D.Y.word.val
  have hs : score I g + score J g = 6 := (scores hc g).trans (six ..)
  have perm : (I ++ J).Perm (plan 16) := List.isPerm_iff.mp (Bool.and_eq_true_iff.mp hc).2
  have hI : 3 ≤ score I g := (minL.trans (hl.price r)).trans
    (mono I _ _ (fun _ hi => upper A hn (perm.mem_iff.mp (List.mem_append_left _ hi))))
  have hJ : 3 ≤ score J g := (minM.trans (hm.price r)).trans
    (mono J _ _ (fun _ hj => upper A hn (perm.mem_iff.mp (List.mem_append_right _ hj))))
  apply balance_score D.t hw
  change score I g = 3
  omega

theorem allExchanges (hg : G.Connected) : Exchanges G := by
  intro a b c d e f p q r hp hq hr hn D
  exact ⟨fun w hw _ => balance_required hg D hp hq hr hn w hw,forbid D hp hq hr hn⟩

theorem complete (hg : G.Connected) (bound : G.edgeSet.ncard + 1 ≤ Fintype.card V + 7)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support :=
  onlyExchanges hg bound (allExchanges hg) hp hq hr

end RankSeven.Segments.Replay

theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3.H1 := by
  intro V _ G hg bound a b c d e f p q r hp hq hr
  exact RankSeven.Segments.Replay.complete hg bound hp hq hr
